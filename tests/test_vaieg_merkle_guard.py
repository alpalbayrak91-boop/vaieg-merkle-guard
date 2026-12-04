#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and cross-language integration test suite for vaieg-merkle-guard."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from vaieg_merkle_guard_py import (  # noqa: E402
    brute_force_tri_multiproof_weight_and_saved,
    canonicalize_jcs,
    compute_tri_multiproof_saved,
    compute_tri_multiproof_weight,
    compute_unified_merkle_root_hex,
    rfc9162_multiproof_stats,
    tri_anchor_saved_dichotomy,
    verify_inclusion_py,
)


class TestVaiegMerkleGuard(unittest.TestCase):
    def test_01_rfc8785_jcs_canonicalization(self) -> None:
        obj = {"z": 1, "a": "hello", "m": [True, False, None, 0]}
        self.assertEqual(canonicalize_jcs(obj), '{"a":"hello","m":[true,false,null,0],"z":1}')
        with self.assertRaises(ValueError):
            canonicalize_jcs(float("nan"))
        with self.assertRaises(ValueError):
            canonicalize_jcs(float("inf"))

    def test_02_cross_language_node_webcrypto_vs_python_parity(self) -> None:
        script = (
            "import { buildUnifiedMerkleTree, proveInclusion, proveMulti, verifyMulti, "
            "generateEd25519ActorKey, signRootEnvelope, VaiegEdgeGuard } from './src/vaieg_merkle_guard.mjs';"
            "const leaves = ["
            "{domain:'SBOM', envId:7, id:'cdx-openssl', sha256Hex:'11'.repeat(32), version:'3.2.0'},"
            "{domain:'SBOM', envId:7, id:'cdx-libc', sha256Hex:'22'.repeat(32), version:'2.39'},"
            "{domain:'MODEL', envId:7, id:'llama-adapter', sha256Hex:'33'.repeat(32), version:'1.1.0'},"
            "{domain:'MODEL', envId:7, id:'tokenizer-v2', sha256Hex:'44'.repeat(32), version:'2.0.0'},"
            "{domain:'TOOL', envId:7, id:'mcp-sql-read', sha256Hex:'55'.repeat(32), version:'1.0.4'},"
            "{domain:'TOOL', envId:7, id:'mcp-lean-box', sha256Hex:'66'.repeat(32), version:'4.36.0'}"
            "];"
            "const tree = await buildUnifiedMerkleTree(leaves);"
            "const p2 = proveInclusion(tree, 2);"
            "const mp = proveMulti(tree, [0, 2, 4]);"
            "const okMulti = await verifyMulti([leaves[0], leaves[2], leaves[4]], mp, tree.rootHex);"
            "const kp = await generateEd25519ActorKey();"
            "const env = await signRootEnvelope(kp.privateKey, {chainId:'c1', counts:tree.counts, epoch:1, merkleRoot:tree.rootHex, nonce:'n1', signerId:'s1'});"
            "const g = new VaiegEdgeGuard({trustedSigners:[['s1', kp.publicKey]]});"
            "const admit = await g.verifyExecGuard({envelope:env, leaf:leaves[2], proof:p2, reqDomain:'MODEL', reqEnvId:7});"
            "const replay = await g.verifyExecGuard({envelope:env, leaf:leaves[2], proof:p2, reqDomain:'MODEL', reqEnvId:7});"
            "process.stdout.write(JSON.stringify({leaves, rootHex:tree.rootHex, p2, okMulti, admit, replay}));"
        )
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", script],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
            timeout=20,
        )
        data = json.loads(proc.stdout)
        py_root = compute_unified_merkle_root_hex(data["leaves"])
        self.assertEqual(data["rootHex"], py_root)
        self.assertTrue(verify_inclusion_py(data["leaves"][2], data["p2"], py_root))
        self.assertTrue(data["okMulti"])
        self.assertTrue(data["admit"]["ok"])
        self.assertFalse(data["replay"]["ok"])
        self.assertEqual(data["replay"]["reason"], "REPLAY_NONCE_DETECTED")

    def test_03_domain_confusion_and_env_escape_rejected_in_webcrypto(self) -> None:
        script = (
            "import { buildUnifiedMerkleTree, proveInclusion, generateEd25519ActorKey, "
            "signRootEnvelope, VaiegEdgeGuard } from './src/vaieg_merkle_guard.mjs';"
            "const leaves = ["
            "{domain:'SBOM', envId:3, id:'sbom-a', sha256Hex:'aa'.repeat(32), version:'1.0.0'},"
            "{domain:'MODEL', envId:3, id:'model-a', sha256Hex:'bb'.repeat(32), version:'1.0.0'},"
            "{domain:'TOOL', envId:3, id:'tool-a', sha256Hex:'cc'.repeat(32), version:'1.0.0'}"
            "];"
            "const tree = await buildUnifiedMerkleTree(leaves);"
            "const kp = await generateEd25519ActorKey();"
            "const env = await signRootEnvelope(kp.privateKey, {chainId:'c1', counts:tree.counts, epoch:5, merkleRoot:tree.rootHex, nonce:'n5', signerId:'s1'});"
            "const g = new VaiegEdgeGuard({trustedSigners:[['s1', kp.publicKey]]});"
            "const domFail = await g.verifyExecGuard({consumeNonce:false, envelope:env, leaf:leaves[0], proof:proveInclusion(tree,0), reqDomain:'TOOL', reqEnvId:3});"
            "const envFail = await g.verifyExecGuard({consumeNonce:false, envelope:env, leaf:leaves[2], proof:proveInclusion(tree,2), reqDomain:'TOOL', reqEnvId:99});"
            "g.revokeSigner('s1');"
            "const revFail = await g.verifyExecGuard({consumeNonce:false, envelope:env, leaf:leaves[2], proof:proveInclusion(tree,2), reqDomain:'TOOL', reqEnvId:3});"
            "process.stdout.write(JSON.stringify({domFail, envFail, revFail}));"
        )
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", script],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
            timeout=20,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["domFail"]["reason"], "DOMAIN_TAG_CONFUSION")
        self.assertEqual(out["envFail"]["reason"], "HERMETIC_ENV_SEPARATION_VIOLATION")
        self.assertEqual(out["revFail"]["reason"], "UNTRUSTED_OR_REVOKED_SIGNER")

    def test_04_tri_anchor_saved_dichotomy_5_or_7_exact(self) -> None:
        for n in range(1, 300):
            m = 3 * n
            sib_multi, comp_multi = rfc9162_multiproof_stats(m, [0, n, 2 * n])
            self.assertEqual(comp_multi, sib_multi + 2)
            s0, _ = rfc9162_multiproof_stats(m, [0])
            s1, _ = rfc9162_multiproof_stats(m, [n])
            s2, _ = rfc9162_multiproof_stats(m, [2 * n])
            saved = (s0 + s1 + s2) - sib_multi
            self.assertIn(saved, (5, 7))
            self.assertEqual(saved, tri_anchor_saved_dichotomy(n))

    def test_05_tri_multiproof_weight_and_saved_dual_algorithm_parity(self) -> None:
        expected_w_prefix = [0, 24, 120, 384, 810, 1608, 2800, 4608, 6723, 9480, 13838, 18048]
        expected_s_prefix = [5, 40, 177, 320, 665, 1416, 2002, 2560, 3888, 5320, 9515, 11328]
        for n in range(1, 13):
            w_fast = compute_tri_multiproof_weight(n)
            s_fast = compute_tri_multiproof_saved(n)
            w_brute, s_brute = brute_force_tri_multiproof_weight_and_saved(n)
            self.assertEqual(w_fast, w_brute)
            self.assertEqual(s_fast, s_brute)
            self.assertEqual(w_fast, expected_w_prefix[n - 1])
            self.assertEqual(s_fast, expected_s_prefix[n - 1])

    def test_06_10k_supply_chain_benchmark_report_precision_and_recall(self) -> None:
        report_path = REPO_ROOT / "reports" / "vaieg_10k_benchmark_report.json"
        self.assertTrue(report_path.is_file(), "Benchmark report JSON must exist")
        rep = json.loads(report_path.read_text(encoding="utf-8"))
        self.assertEqual(rep["totalGraphNodes"], 10000)
        self.assertEqual(rep["totalEvaluatedInvocations"], 10000)
        self.assertGreaterEqual(rep["metrics"]["precision"], 0.99)
        self.assertGreaterEqual(rep["metrics"]["recall"], 0.99)
        self.assertEqual(rep["confusionMatrix"]["falseAcceptRate"], 0.0)
        self.assertEqual(rep["confusionMatrix"]["fpBenignRejected"], 0)
        self.assertEqual(rep["confusionMatrix"]["tpViolationsBlocked"], 2500)
        self.assertEqual(rep["confusionMatrix"]["tnBenignAdmitted"], 7500)

    def test_07_zero_chr36_zero_forbidden_patterns_across_repo(self) -> None:
        forbidden_host = "/" + "home" + "/" + "alp"
        forbidden_lean = "sor" + "ry"
        checked_count = 0
        for path in REPO_ROOT.rglob("*"):
            rel_parts = path.relative_to(REPO_ROOT).parts
            if not path.is_file() or any(p.startswith(".") or p == "__pycache__" for p in rel_parts):
                continue
            if path.suffix in (".olean", ".gz", ".tgz", ".zip"):
                continue
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden chr(36) found in {path}")
            self.assertNotIn(forbidden_host, text, f"Host path leak found in {path}")
            if path.suffix == ".lean":
                self.assertNotIn(forbidden_lean, text.lower(), f"Forbidden token in {path}")
            checked_count += 1
        self.assertGreaterEqual(checked_count, 8)


if __name__ == "__main__":
    unittest.main()
