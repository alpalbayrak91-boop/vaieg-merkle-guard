#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and cross-language verification tests for VAIEG v0.2.0 Tiered Multi-Forge JSON-LD Guard."""

from __future__ import annotations

import copy
import json
import pathlib
import shutil
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from vaieg_tiered_verifier_py import (  # noqa: E402
    brute_force_quad_multiproof_weight_and_saved,
    compute_quad_multiproof_saved,
    compute_quad_multiproof_weight,
    verify_tiered_jsonld_py,
)


class TestVaiegTieredJsonLd(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.jsonld_path = REPO_ROOT / "reports" / "vaieg_multi_forge_provenance.jsonld"
        cls.quant_path = REPO_ROOT / "reports" / "vaieg_quantitative_assessment.json"
        cls.doc = json.loads(cls.jsonld_path.read_text(encoding="utf-8"))
        cls.quant = json.loads(cls.quant_path.read_text(encoding="utf-8"))

    def test_01_published_jsonld_60_leaves_and_4_forges_structure(self) -> None:
        self.assertEqual(len(self.doc["artifacts"]), 60)
        for tier in ("TIER1_SOURCE_REPO", "TIER2_BUILD_ARTIFACT", "TIER3_PUBLISHED_PACKAGE"):
            t_arts = [a for a in self.doc["artifacts"] if a["tier"] == tier]
            self.assertEqual(len(t_arts), 20)
            for forge in ("github", "gitlab", "zenodo", "arxiv"):
                f_arts = [a for a in t_arts if a["platform"] == forge]
                self.assertEqual(len(f_arts), 5)

    def test_02_python_strict_rfc8032_and_vaieg_properties_parity(self) -> None:
        res = verify_tiered_jsonld_py(self.doc)
        self.assertTrue(res["ok"], msg=f"Python verifier errors: {res['errors']}")
        self.assertEqual(res["errors"], [])
        self.assertTrue(res["vaiegProperties"]["transparency"])
        self.assertTrue(res["vaiegProperties"]["validity"])
        self.assertTrue(res["vaiegProperties"]["separation"])

    def test_03_node_webcrypto_companion_verifier_and_8_tamper_vectors(self) -> None:
        script = (
            "import fs from 'node:fs';"
            "import { verifyTieredJsonLdDocument, runAdversarialTamperSuite } from './src/vaieg_tiered_verifier.mjs';"
            "const doc = JSON.parse(fs.readFileSync('./reports/vaieg_multi_forge_provenance.jsonld', 'utf8'));"
            "const ver = await verifyTieredJsonLdDocument(doc);"
            "const tam = await runAdversarialTamperSuite(doc);"
            "process.stdout.write(JSON.stringify({ver, tam}));"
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
        self.assertTrue(out["ver"]["ok"])
        self.assertEqual(out["ver"]["proofStats"]["validInclusionProofs"], 60)
        self.assertEqual(out["ver"]["proofStats"]["multiproofsVerified"], 3)
        self.assertTrue(out["ver"]["vaiegProperties"]["transparency"]["ok"])
        self.assertTrue(out["ver"]["vaiegProperties"]["validity"]["ok"])
        self.assertTrue(out["ver"]["vaiegProperties"]["separation"]["ok"])
        self.assertTrue(out["tam"]["allAttacksBlocked"])
        self.assertEqual(out["tam"]["blockedCount"], 8)

    def test_04_python_verifier_rejects_tampered_lineage_and_forged_sig(self) -> None:
        bad_lineage = copy.deepcopy(self.doc)
        for art in bad_lineage["artifacts"]:
            if art["tier"] == "TIER3_PUBLISHED_PACKAGE" and art["leafIndex"] == 0:
                art["upstreamLeafHash"] = "ff" * 32
                break
        res_lin = verify_tiered_jsonld_py(bad_lineage)
        self.assertFalse(res_lin["ok"])
        self.assertFalse(res_lin["vaiegProperties"]["validity"])

        bad_sig = copy.deepcopy(self.doc)
        orig_sig = bad_sig["signedSuperRoot"]["signatureHex"]
        flipped = f"{int(orig_sig[:2], 16) ^ 0xFF:02x}" + orig_sig[2:]
        bad_sig["signedSuperRoot"]["signatureHex"] = flipped
        res_sig = verify_tiered_jsonld_py(bad_sig)
        self.assertFalse(res_sig["ok"])
        self.assertFalse(res_sig["vaiegProperties"]["validity"])

    def test_05_quantitative_assessment_metrics_logged_and_complete(self) -> None:
        self.assertEqual(self.quant["verificationSuccessSummary"]["benignArtifactPassRate"], 1.0)
        self.assertEqual(self.quant["verificationSuccessSummary"]["adversarialRejectionRate"], 1.0)
        self.assertEqual(self.quant["verificationSuccessSummary"]["signedRootsVerifiedCount"], 4)
        self.assertTrue(self.quant["verificationSuccessSummary"]["vaiegPropertiesAllPassed"])
        self.assertEqual(self.quant["harvestTelemetry"]["githubUpstreamDigestCrossChecks"], 10)
        self.assertEqual(self.quant["harvestTelemetry"]["gitlabChecksumTxtCrossChecks"], 10)
        self.assertEqual(self.quant["harvestTelemetry"]["zenodoMd5CrossChecks"], 5)
        self.assertGreater(self.quant["jsonLdDocumentBytes"], 50000)
        self.assertEqual(self.quant["ed25519WebCryptoMicrobench200"]["iterations"], 200)

    def test_06_quad_forge_multiproof_combinatorics_dual_algorithm_parity(self) -> None:
        expected_w = [0, 64, 459, 2048, 5325, 12528]
        expected_s = [8, 128, 729, 2048, 6175, 11664]
        for n in range(1, 7):
            wf = compute_quad_multiproof_weight(n)
            sf = compute_quad_multiproof_saved(n)
            wb, sb = brute_force_quad_multiproof_weight_and_saved(n)
            self.assertEqual(wf, wb)
            self.assertEqual(sf, sb)
            self.assertEqual(wf, expected_w[n - 1])
            self.assertEqual(sf, expected_s[n - 1])

    def test_07_lean4_trust0_zero_axiom_formal_verification_if_installed(self) -> None:
        lean_bin = shutil.which("lean")
        if not lean_bin:
            candidate = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if candidate.is_file():
                lean_bin = str(candidate)
        if not lean_bin:
            self.skipTest("Lean 4 binary not installed in current test runner")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(REPO_ROOT / "lean" / "VaiegTieredJsonLdGuard.lean")],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
        self.assertEqual(len(lines), 12)
        for ln in lines:
            self.assertIn("does not depend on any axioms", ln)


if __name__ == "__main__":
    unittest.main()
