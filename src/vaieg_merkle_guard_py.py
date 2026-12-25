#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""VAIEG-Merkle-Guard Python 3.12 Reference Verifier & RFC 9162 Tri-Domain Multiproof Engine."""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Sequence, Tuple

DOMAIN_CODES: Dict[str, int] = {
    "SBOM": 0x11,
    "MODEL": 0x22,
    "TOOL": 0x33,
}


def _utf16_sort_key(s: str) -> bytes:
    return s.encode("utf-16-be")


def canonicalize_jcs(value: Any) -> str:
    """RFC 8785 JCS serializer matching `canonicalizeJcs` in `vaieg_merkle_guard.mjs`."""
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError("RFC 8785 JCS forbids NaN/Infinity")
        if value == 0.0:
            return "0"
        return json.dumps(value, allow_nan=False)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, (list, tuple)):
        return "[" + ",".join(canonicalize_jcs(v) for v in value) + "]"
    if isinstance(value, dict):
        items = []
        for k in sorted(value.keys(), key=_utf16_sort_key):
            if value[k] is not None or k in value:
                items.append(json.dumps(k, ensure_ascii=False) + ":" + canonicalize_jcs(value[k]))
        return "{" + ",".join(items) + "}"
    raise TypeError(f"Unsupported JCS type: {type(value)!r}")


def is_valid_hex64(s: str) -> bool:
    if not isinstance(s, str) or len(s) != 64:
        return False
    for ch in s:
        if ch not in "0123456789abcdefABCDEF":
            return False
    return True


def normalize_leaf_record(leaf: Dict[str, Any]) -> Dict[str, Any]:
    domain = str(leaf.get("domain", ""))
    if domain not in DOMAIN_CODES:
        raise ValueError(f"Invalid domain: {domain}")
    leaf_id = str(leaf.get("id", ""))
    if not leaf_id:
        raise ValueError("Leaf id must be non-empty")
    sha256_hex = str(leaf.get("sha256Hex", "")).lower()
    if not is_valid_hex64(sha256_hex):
        raise ValueError("Leaf sha256Hex must be 64 hex chars")
    env_id = leaf.get("envId")
    if isinstance(env_id, bool) or not isinstance(env_id, int) or env_id < 0:
        raise ValueError("Leaf envId must be non-negative int")
    return {
        "domain": domain,
        "envId": env_id,
        "id": leaf_id,
        "sha256Hex": sha256_hex,
        "version": str(leaf.get("version", "1.0.0")),
    }


def hash_leaf_sha256(leaf: Dict[str, Any]) -> bytes:
    norm = normalize_leaf_record(leaf)
    jcs_bytes = canonicalize_jcs(norm).encode("utf-8")
    return hashlib.sha256(bytes([0x00, DOMAIN_CODES[norm["domain"]]]) + jcs_bytes).digest()


def hash_node_sha256(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def rfc9162_split_point(m: int) -> int:
    if m <= 1:
        return 0
    k = 1
    while (k << 1) < m:
        k <<= 1
    return k


def compute_unified_merkle_root_hex(artifacts: Sequence[Dict[str, Any]]) -> str:
    if not artifacts:
        raise ValueError("At least 1 artifact required")
    leaf_hashes = [hash_leaf_sha256(a) for a in artifacts]

    def build(lo: int, hi: int) -> bytes:
        length = hi - lo
        if length == 1:
            return leaf_hashes[lo]
        k = rfc9162_split_point(length)
        mid = lo + k
        return hash_node_sha256(build(lo, mid), build(mid, hi))

    return build(0, len(leaf_hashes)).hex()


def verify_inclusion_py(leaf: Dict[str, Any], proof_steps: Sequence[Dict[str, str]], expected_root_hex: str) -> bool:
    if not is_valid_hex64(expected_root_hex):
        return False
    try:
        acc = hash_leaf_sha256(leaf)
    except ValueError:
        return False
    for step in proof_steps:
        hx = step.get("hashHex", "")
        side = step.get("side", "")
        if not is_valid_hex64(hx):
            return False
        sib = bytes.fromhex(hx)
        if side == "left":
            acc = hash_node_sha256(sib, acc)
        elif side == "right":
            acc = hash_node_sha256(acc, sib)
        else:
            return False
    return acc.hex() == expected_root_hex.lower()


def rfc9162_multiproof_stats(m: int, query_indices: Sequence[int]) -> Tuple[int, int]:
    qs = sorted(set(query_indices))
    if not qs:
        return (0, 0)
    if any(x < 0 or x >= m for x in qs):
        raise ValueError("Query index out of range")

    def rec(lo: int, hi: int, sub_q: List[int]) -> Tuple[int, int]:
        if not sub_q:
            return (1, 0)
        if hi - lo == 1:
            return (0, 0)
        k = rfc9162_split_point(hi - lo)
        mid = lo + k
        sl, cl = rec(lo, mid, [x for x in sub_q if x < mid])
        sr, cr = rec(mid, hi, [x for x in sub_q if x >= mid])
        return (sl + sr, cl + cr + 1)

    return rec(0, m, qs)


def tri_anchor_saved_dichotomy(n: int) -> int:
    if n < 1:
        raise ValueError("n must be >= 1")
    p = 1 << (n.bit_length() - 1)
    return 5 if 3 * n <= 4 * p else 7


def _rfc9162_internal_intervals(m: int) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []

    def rec(lo: int, hi: int) -> None:
        if hi - lo <= 1:
            return
        out.append((lo, hi))
        k = rfc9162_split_point(hi - lo)
        rec(lo, lo + k)
        rec(lo + k, hi)

    rec(0, m)
    return out


def compute_tri_multiproof_weight(n: int) -> int:
    if n < 1:
        raise ValueError("n must be >= 1")
    m = 3 * n
    total_internal = 0
    for lo, hi in _rfc9162_internal_intervals(m):
        c0 = max(0, min(hi, n) - max(lo, 0))
        c1 = max(0, min(hi, 2 * n) - max(lo, n))
        c2 = max(0, min(hi, 3 * n) - max(lo, 2 * n))
        miss = (n - c0) * (n - c1) * (n - c2)
        total_internal += (n ** 3) - miss
    return total_internal - 2 * (n ** 3)


def compute_tri_multiproof_saved(n: int) -> int:
    if n < 1:
        raise ValueError("n must be >= 1")
    m = 3 * n
    single_sum_d0 = sum(rfc9162_multiproof_stats(m, [i])[0] for i in range(0, n))
    single_sum_d1 = sum(rfc9162_multiproof_stats(m, [j])[0] for j in range(n, 2 * n))
    single_sum_d2 = sum(rfc9162_multiproof_stats(m, [k])[0] for k in range(2 * n, 3 * n))
    total_indep = (n * n) * (single_sum_d0 + single_sum_d1 + single_sum_d2)
    return total_indep - compute_tri_multiproof_weight(n)


def brute_force_tri_multiproof_weight_and_saved(n: int) -> Tuple[int, int]:
    m = 3 * n
    depths = [rfc9162_multiproof_stats(m, [idx])[0] for idx in range(m)]
    tot_w = 0
    tot_s = 0
    for i in range(0, n):
        for j in range(n, 2 * n):
            for k in range(2 * n, 3 * n):
                sib, comp = rfc9162_multiproof_stats(m, [i, j, k])
                if comp != sib + 2:
                    raise ValueError(f"Tri multiproof invariant violated: comp={comp} != sib+2={sib + 2}")
                tot_w += sib
                tot_s += (depths[i] + depths[j] + depths[k]) - sib
    return tot_w, tot_s
