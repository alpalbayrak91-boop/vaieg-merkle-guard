#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pure-Python Cross-Language Reference Verifier for VAIEG Tiered JSON-LD Bundles.

Recomputes RFC 8785 JCS metadata hashes, SHA-256 tiered leaf/node/super-root digests,
RFC 9162 inclusion paths & multiproofs, pure-Python RFC 8032 Ed25519 signatures
(including strict S < L and prime-order subgroup [L]A == O checks), and the three
VAIEG properties (Transparency, Validity, Separation).
"""

from __future__ import annotations

import hashlib
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

from vaieg_merkle_guard_py import (
    canonicalize_jcs,
    hash_node_sha256,
    is_valid_hex64,
    rfc9162_multiproof_stats,
    rfc9162_split_point,
)

TIER_CODES: Dict[str, int] = {
    "TIER1_SOURCE_REPO": 0x41,
    "TIER2_BUILD_ARTIFACT": 0x42,
    "TIER3_PUBLISHED_PACKAGE": 0x43,
}

FORGE_TIER_ENV_IDS: Dict[str, Dict[str, int]] = {
    "TIER1_SOURCE_REPO": {"github": 101, "gitlab": 102, "zenodo": 103, "arxiv": 104},
    "TIER2_BUILD_ARTIFACT": {"github": 201, "gitlab": 202, "zenodo": 203, "arxiv": 204},
    "TIER3_PUBLISHED_PACKAGE": {"github": 301, "gitlab": 302, "zenodo": 303, "arxiv": 304},
}

GENESIS_UPSTREAM_HEX = "0" * 64
TIER_ENVELOPE_DOMAIN_PREFIX = b"VAIEG-TIERED-MERKLE-JSONLD-V1\x00"
SUPER_ENVELOPE_DOMAIN_PREFIX = b"VAIEG-SUPER-MERKLE-JSONLD-V1\x00"

# --- Pure-Python RFC 8032 Ed25519 Verification (Zero External Dependencies) ---
_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)

Point4D = Tuple[int, int, int, int]


def _recover_x(y: int, sign: int) -> Optional[int]:
    if y >= _P:
        return None
    x2 = ((y * y - 1) * pow(_D * y * y + 1, _P - 2, _P)) % _P
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = (x * _I) % _P
    if (x * x - x2) % _P != 0:
        return None
    if (x & 1) != sign:
        x = _P - x
    return x


_BY = (4 * pow(5, _P - 2, _P)) % _P
_BX = _recover_x(_BY, 0)
if _BX is None:
    raise RuntimeError("Ed25519 base point x-coordinate recovery failed")
_BASE_POINT: Point4D = (_BX % _P, _BY % _P, 1, (_BX * _BY) % _P)
_IDENTITY_POINT: Point4D = (0, 1, 1, 0)


def _point_add(p: Point4D, q: Point4D) -> Point4D:
    x1, y1, z1, t1 = p
    x2, y2, z2, t2 = q
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (t1 * 2 * _D * t2) % _P
    d = (z1 * 2 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _point_mul(s: int, p: Point4D) -> Point4D:
    acc = _IDENTITY_POINT
    cur = p
    k = s
    while k > 0:
        if k & 1:
            acc = _point_add(acc, cur)
        cur = _point_add(cur, cur)
        k >>= 1
    return acc


def _point_equal(p: Point4D, q: Point4D) -> bool:
    x1, y1, z1, _ = p
    x2, y2, z2, _ = q
    return ((x1 * z2 - x2 * z1) % _P == 0) and ((y1 * z2 - y2 * z1) % _P == 0)


def _point_decompress(buf: bytes) -> Optional[Point4D]:
    if len(buf) != 32:
        return None
    y = int.from_bytes(buf, "little") & ((1 << 255) - 1)
    sign = (buf[31] >> 7) & 1
    x = _recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, (x * y) % _P)


def ed25519_verify_strict_py(pub_bytes: bytes, msg: bytes, sig_bytes: bytes) -> bool:
    """Strict RFC 8032 Ed25519 verification rejecting low-order keys and S >= L."""
    if len(pub_bytes) != 32 or len(sig_bytes) != 64:
        return False
    a_pt = _point_decompress(pub_bytes)
    r_pt = _point_decompress(sig_bytes[:32])
    if a_pt is None or r_pt is None:
        return False
    if _point_equal(_point_mul(8, a_pt), _IDENTITY_POINT):
        return False
    if not _point_equal(_point_mul(_L, a_pt), _IDENTITY_POINT):
        return False
    s = int.from_bytes(sig_bytes[32:], "little")
    if s >= _L:
        return False
    k = int.from_bytes(hashlib.sha512(sig_bytes[:32] + pub_bytes + msg).digest(), "little") % _L
    lhs = _point_mul(s, _BASE_POINT)
    rhs = _point_add(r_pt, _point_mul(k, a_pt))
    return _point_equal(lhs, rhs)


def normalize_tiered_leaf_py(record: Dict[str, Any]) -> Dict[str, Any]:
    tier = str(record.get("tier", ""))
    if tier not in TIER_CODES:
        raise ValueError(f"Invalid tier: {tier}")
    platform = str(record.get("platform", "")).lower()
    if platform not in ("github", "gitlab", "zenodo", "arxiv"):
        raise ValueError(f"Unsupported platform: {platform}")
    artifact_id = str(record.get("artifactId", ""))
    uri = str(record.get("uri", ""))
    prov_uri = str(record.get("provenanceUri", ""))
    if not artifact_id or not uri or not prov_uri:
        raise ValueError("Missing required string identifier or URI")
    b_sha = str(record.get("binarySha256", "")).lower()
    m_sha = str(record.get("metadataSha256", "")).lower()
    p_sha = str(record.get("provenanceSha256", "")).lower()
    u_sha = str(record.get("upstreamLeafHash", GENESIS_UPSTREAM_HEX)).lower()
    if not (is_valid_hex64(b_sha) and is_valid_hex64(m_sha) and is_valid_hex64(p_sha) and is_valid_hex64(u_sha)):
        raise ValueError("Invalid 64-char hex digest")
    if tier == "TIER1_SOURCE_REPO" and u_sha != GENESIS_UPSTREAM_HEX:
        raise ValueError("Tier 1 must have zero upstream hash")
    if tier != "TIER1_SOURCE_REPO" and u_sha == GENESIS_UPSTREAM_HEX:
        raise ValueError("Tier 2/3 must have non-zero upstream hash")
    b_size = record.get("binarySize")
    env_id = record.get("envId")
    if isinstance(b_size, bool) or not isinstance(b_size, int) or b_size < 0:
        raise ValueError("Invalid binarySize")
    if isinstance(env_id, bool) or not isinstance(env_id, int) or env_id <= 0:
        raise ValueError("Invalid envId")
    valid_time = str(record.get("validTime", ""))
    if not valid_time:
        raise ValueError("Missing validTime")
    return {
        "artifactId": artifact_id,
        "binarySha256": b_sha,
        "binarySize": b_size,
        "envId": env_id,
        "metadataSha256": m_sha,
        "platform": platform,
        "provenanceSha256": p_sha,
        "provenanceUri": prov_uri,
        "tier": tier,
        "upstreamLeafHash": u_sha,
        "uri": uri,
        "validTime": valid_time,
    }


def hash_tiered_leaf_py(record: Dict[str, Any]) -> bytes:
    norm = normalize_tiered_leaf_py(record)
    jcs_bytes = canonicalize_jcs(norm).encode("utf-8")
    return hashlib.sha256(bytes([0x00, TIER_CODES[norm["tier"]]]) + jcs_bytes).digest()


def hash_super_node_py(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x02" + left + right).digest()


def compute_tiered_super_root_py(r1_hex: str, r2_hex: str, r3_hex: str) -> str:
    r1 = bytes.fromhex(r1_hex.lower())
    r2 = bytes.fromhex(r2_hex.lower())
    r3 = bytes.fromhex(r3_hex.lower())
    return hash_super_node_py(hash_super_node_py(r1, r2), r3).hex()


def encode_tier_envelope_payload_py(env: Dict[str, Any]) -> bytes:
    obj = {
        "chainId": str(env["chainId"]),
        "epoch": int(env["epoch"]),
        "leafCount": int(env["leafCount"]),
        "merkleRoot": str(env["merkleRoot"]).lower(),
        "nonce": str(env["nonce"]),
        "platformCounts": {
            "arxiv": int(env["platformCounts"]["arxiv"]),
            "github": int(env["platformCounts"]["github"]),
            "gitlab": int(env["platformCounts"]["gitlab"]),
            "zenodo": int(env["platformCounts"]["zenodo"]),
        },
        "signerId": str(env["signerId"]),
        "tier": str(env["tier"]),
        "tierCode": int(TIER_CODES[env["tier"]]),
    }
    return TIER_ENVELOPE_DOMAIN_PREFIX + canonicalize_jcs(obj).encode("utf-8")


def encode_super_envelope_payload_py(env: Dict[str, Any]) -> bytes:
    obj = {
        "chainId": str(env["chainId"]),
        "epoch": int(env["epoch"]),
        "nonce": str(env["nonce"]),
        "signerId": str(env["signerId"]),
        "superRoot": str(env["superRoot"]).lower(),
        "tier1Root": str(env["tier1Root"]).lower(),
        "tier2Root": str(env["tier2Root"]).lower(),
        "tier3Root": str(env["tier3Root"]).lower(),
        "totalLeaves": int(env["totalLeaves"]),
    }
    return SUPER_ENVELOPE_DOMAIN_PREFIX + canonicalize_jcs(obj).encode("utf-8")


def verify_tier_inclusion_path_py(leaf_digest: bytes, steps: Sequence[Dict[str, str]], root_hex: str) -> bool:
    if not is_valid_hex64(root_hex):
        return False
    acc = leaf_digest
    for st in steps:
        hx = st.get("hashHex", "")
        side = st.get("side", "")
        if not is_valid_hex64(hx):
            return False
        sib = bytes.fromhex(hx)
        if side == "left":
            acc = hash_node_sha256(sib, acc)
        elif side == "right":
            acc = hash_node_sha256(acc, sib)
        else:
            return False
    return acc.hex() == root_hex.lower()


def verify_tiered_jsonld_py(doc: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    errors: List[str] = []

    vm = doc.get("verificationMethod", {})
    pub_hex = str(vm.get("publicKeyHex", "")).lower()
    signer_id = str(vm.get("id", ""))
    if not is_valid_hex64(pub_hex) or not signer_id:
        return {"ok": False, "errors": ["INVALID_VERIFICATION_METHOD"]}
    pub_bytes = bytes.fromhex(pub_hex)

    tier_names = ("TIER1_SOURCE_REPO", "TIER2_BUILD_ARTIFACT", "TIER3_PUBLISHED_PACKAGE")
    seen_nonces = set()
    tier_sigs_ok = True
    domain_codes_ok = True

    for t_name in tier_names:
        env = doc["signedTierRoots"][t_name]
        if env.get("tier") != t_name or env.get("tierCode") != TIER_CODES[t_name]:
            domain_codes_ok = False
            errors.append(f"DOMAIN_CODE_MISMATCH:{t_name}")
        nk = f"{env.get('signerId')}::{env.get('nonce')}"
        if nk in seen_nonces:
            errors.append(f"DUPLICATE_NONCE:{t_name}")
        seen_nonces.add(nk)
        sig_ok = ed25519_verify_strict_py(
            pub_bytes,
            encode_tier_envelope_payload_py(env),
            bytes.fromhex(env["signatureHex"]),
        )
        if not sig_ok:
            tier_sigs_ok = False
            errors.append(f"INVALID_ED25519_SIG:{t_name}")

    s_env = doc["signedSuperRoot"]
    s_nk = f"{s_env.get('signerId')}::{s_env.get('nonce')}"
    if s_nk in seen_nonces:
        errors.append("DUPLICATE_SUPER_NONCE")
    seen_nonces.add(s_nk)
    super_sig_ok = ed25519_verify_strict_py(
        pub_bytes,
        encode_super_envelope_payload_py(s_env),
        bytes.fromhex(s_env["signatureHex"]),
    )
    if not super_sig_ok:
        errors.append("INVALID_SUPER_ED25519_SIG")

    by_tier: Dict[str, List[Dict[str, Any]]] = {k: [] for k in tier_names}
    for art in doc["artifacts"]:
        by_tier[art["tier"]].append(art)

    leaf_hex_map: Dict[str, Dict[int, str]] = {k: {} for k in tier_names}
    inc_ok_count = 0
    meta_ok_count = 0
    env_sets: Dict[str, set[int]] = {k: set() for k in tier_names}
    env_policy_ok = True

    for t_name in tier_names:
        t_env = doc["signedTierRoots"][t_name]
        for art in by_tier[t_name]:
            meta_hex = hashlib.sha256(canonicalize_jcs(art["metadata"]).encode("utf-8")).hexdigest()
            if meta_hex == art["metadataSha256"].lower():
                meta_ok_count += 1
            else:
                errors.append(f"META_MISMATCH:{art['artifactId']}")
            lf_bytes = hash_tiered_leaf_py(art)
            lf_hex = lf_bytes.hex()
            leaf_hex_map[t_name][art["leafIndex"]] = lf_hex
            if lf_hex != art["leafHash"].lower():
                errors.append(f"LEAF_HASH_MISMATCH:{art['artifactId']}")
            if verify_tier_inclusion_path_py(lf_bytes, art["proofPath"], t_env["merkleRoot"]):
                inc_ok_count += 1
            else:
                errors.append(f"INCLUSION_FAIL:{art['artifactId']}")
            env_sets[t_name].add(art["envId"])
            if art["envId"] != FORGE_TIER_ENV_IDS[t_name][art["platform"]]:
                env_policy_ok = False

    r1 = doc["signedTierRoots"]["TIER1_SOURCE_REPO"]["merkleRoot"]
    r2 = doc["signedTierRoots"]["TIER2_BUILD_ARTIFACT"]["merkleRoot"]
    r3 = doc["signedTierRoots"]["TIER3_PUBLISHED_PACKAGE"]["merkleRoot"]
    super_recomputed = compute_tiered_super_root_py(r1, r2, r3)
    super_bind_ok = super_recomputed == s_env["superRoot"].lower()
    if not super_bind_ok:
        errors.append("SUPER_ROOT_MISMATCH")

    t1_len = len(by_tier["TIER1_SOURCE_REPO"])
    t2_idx = {a["leafIndex"]: a for a in by_tier["TIER2_BUILD_ARTIFACT"]}
    t3_idx = {a["leafIndex"]: a for a in by_tier["TIER3_PUBLISHED_PACKAGE"]}
    lineage_ok = True
    for i in range(t1_len):
        if t2_idx[i]["upstreamLeafHash"].lower() != leaf_hex_map["TIER1_SOURCE_REPO"][i]:
            lineage_ok = False
        if t3_idx[i]["upstreamLeafHash"].lower() != leaf_hex_map["TIER2_BUILD_ARTIFACT"][i]:
            lineage_ok = False
    if not lineage_ok:
        errors.append("LINEAGE_BROKEN")

    disjoint_envs = (
        env_sets["TIER1_SOURCE_REPO"].isdisjoint(env_sets["TIER2_BUILD_ARTIFACT"])
        and env_sets["TIER1_SOURCE_REPO"].isdisjoint(env_sets["TIER3_PUBLISHED_PACKAGE"])
        and env_sets["TIER2_BUILD_ARTIFACT"].isdisjoint(env_sets["TIER3_PUBLISHED_PACKAGE"])
    )
    total_arts = len(doc["artifacts"])
    transparency_ok = (inc_ok_count == total_arts) and super_bind_ok
    validity_ok = tier_sigs_ok and super_sig_ok and (meta_ok_count == total_arts) and lineage_ok
    separation_ok = domain_codes_ok and env_policy_ok and disjoint_envs and (len(seen_nonces) == 4)

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "errors": errors,
        "latencyMs": round(elapsed_ms, 4),
        "ok": transparency_ok and validity_ok and separation_ok and not errors,
        "vaiegProperties": {
            "separation": separation_ok,
            "transparency": transparency_ok,
            "validity": validity_ok,
        },
    }


def compute_quad_multiproof_weight(n: int) -> int:
    """Total external sibling hashes summed over all n^4 4-forge quadruples in a 4n-leaf RFC 9162 tree."""
    if n < 1:
        raise ValueError("n must be >= 1")
    m = 4 * n
    intervals: List[Tuple[int, int]] = []

    def rec(lo: int, hi: int) -> None:
        if hi - lo <= 1:
            return
        intervals.append((lo, hi))
        k = rfc9162_split_point(hi - lo)
        rec(lo, lo + k)
        rec(lo + k, hi)

    rec(0, m)
    total_internal = 0
    for lo, hi in intervals:
        c0 = max(0, min(hi, n) - max(lo, 0))
        c1 = max(0, min(hi, 2 * n) - max(lo, n))
        c2 = max(0, min(hi, 3 * n) - max(lo, 2 * n))
        c3 = max(0, min(hi, 4 * n) - max(lo, 3 * n))
        miss = (n - c0) * (n - c1) * (n - c2) * (n - c3)
        total_internal += (n ** 4) - miss
    return total_internal - 3 * (n ** 4)


def compute_quad_multiproof_saved(n: int) -> int:
    """Total sibling hashes saved by deduplicated 4-forge multiproofs over all n^4 quadruples in a 4n-leaf RFC 9162 tree."""
    if n < 1:
        raise ValueError("n must be >= 1")
    m = 4 * n
    sums = [
        sum(rfc9162_multiproof_stats(m, [idx])[0] for idx in range(g * n, (g + 1) * n))
        for g in range(4)
    ]
    indep = (n ** 3) * sum(sums)
    return indep - compute_quad_multiproof_weight(n)


def brute_force_quad_multiproof_weight_and_saved(n: int) -> Tuple[int, int]:
    """Brute-force O(n^4) tree-walk reference for W_quad(n) and S_quad(n)."""
    m = 4 * n
    depths = [rfc9162_multiproof_stats(m, [idx])[0] for idx in range(m)]
    tot_w = 0
    tot_s = 0
    for a in range(0, n):
        for b in range(n, 2 * n):
            for c in range(2 * n, 3 * n):
                for d in range(3 * n, 4 * n):
                    sib, comp = rfc9162_multiproof_stats(m, [a, b, c, d])
                    if comp != sib + 3:
                        raise ValueError(f"Quad multiproof invariant violated: comp={comp} != sib+3={sib + 3}")
                    tot_w += sib
                    tot_s += (depths[a] + depths[b] + depths[c] + depths[d]) - sib
    return tot_w, tot_s
