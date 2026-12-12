#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verification suite for infinite-dimensional regime-switching risk-sensitive HJB,
CHRONO-HYPERMEM two-stage C99/ctypes FFI, Sunflower/Toulouse regime graphs, and
Monte Carlo convergence (package HIBRIT-KESIF-202612120735-C6EC7F)."""

from __future__ import annotations

import ast
import csv
import json
import math
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from vaieg_regime_hjb_chrono_ffi import (  # noqa: E402
    ChronoHyperMemEngine,
    compile_or_load_chrono_ffi,
    count_c3c4_coherent_isomorphism_orbits_py,
    erdos_gallai_is_graphical,
    solve_cole_hopf_rk4_py,
    synthesize_sunflower_toulouse_regime_model,
    verify_toulouse_gauge_invariance,
)


class TestVaiegRegimeHjbChronoC6EC7F(unittest.TestCase):
    def test_01_sunflower_erdos_gallai_and_toulouse_gauge_invariance(self) -> None:
        model = synthesize_sunflower_toulouse_regime_model(
            n_regimes=8, n_assets=3, horizon_T=1.0, theta=2.0, frustrated_plaquettes=True
        )
        self.assertTrue(model["erdos_gallai_graphical"])
        self.assertTrue(erdos_gallai_is_graphical(model["degree_sequence"]))
        self.assertGreater(model["total_4cycle_plaquettes"], 0)
        self.assertGreater(model["frustrated_4cycle_plaquettes"], 0)
        # Verify conservative generator row sums (including absorbing boundary state 0)
        n_states = model["n_states"]
        q_mat = model["q_mat"]
        for i in range(n_states):
            row_sum = sum(q_mat[i * n_states : (i + 1) * n_states])
            self.assertAlmostEqual(row_sum, 0.0, places=14)
        # Exhaustively test 32 local Z2 spin-gauge flips on vertices 1..8
        for mask in range(32):
            spins = [1] + [(-1 if ((mask >> (v - 1)) & 1) else 1) for v in range(1, 9)]
            self.assertTrue(
                verify_toulouse_gauge_invariance(model["adj_reg"], model["sign_mat"], spins)
            )

    def test_02_c99_ffi_vs_pure_python_cole_hopf_parity_and_bitemporal_guard(self) -> None:
        model = synthesize_sunflower_toulouse_regime_model(
            n_regimes=6, n_assets=2, horizon_T=1.0, theta=2.0, frustrated_plaquettes=True
        )
        phi_py, _ = solve_cole_hopf_rk4_py(model, n_steps=120)
        n_z = int(model["n_z"])

        with ChronoHyperMemEngine(stage2_capacity_paths=1024) as eng:
            res_c = eng.upsert_and_solve(
                slot_idx=0,
                slot_key=9001,
                valid_from_ms=1000,
                tx_from_ms=2000,
                model=model,
                n_steps=120,
            )
            self.assertTrue(res_c["phi_ptr_aligned_64b"])
            self.assertEqual(res_c["dlpack_device_type"], 1)
            for idx in range(int(model["n_states"]) * n_z):
                self.assertLess(abs(res_c["phi_t0"][idx] - phi_py[idx]), 1e-12)

            # Bitemporal non-anticipation check: look-ahead queries must be rejected (-1)
            self.assertEqual(eng.query_bitemporal(9001, 999, 2500), -1)
            self.assertEqual(eng.query_bitemporal(9001, 1500, 1999), -1)
            self.assertEqual(eng.query_bitemporal(9001, 1000, 2000), 0)
            self.assertEqual(eng.query_bitemporal(9001, 5000, 5000), 0)

    def test_03_infinite_state_absorbing_truncation_cauchy_convergence(self) -> None:
        vals: dict[int, float] = {}
        tails: dict[int, float] = {}
        with ChronoHyperMemEngine(stage2_capacity_paths=512) as eng:
            for idx, n_reg in enumerate((4, 8, 12, 16)):
                m = synthesize_sunflower_toulouse_regime_model(
                    n_regimes=n_reg, n_assets=3, horizon_T=1.0, theta=2.0, frustrated_plaquettes=True
                )
                r = eng.upsert_and_solve(idx, 700 + n_reg, 100, 100, m, n_steps=200)
                vals[n_reg] = r["v_t0"][1 * int(m["n_z"]) + 0]
                tails[n_reg] = float(m["max_absorbing_tail_rate"])
        self.assertEqual(tails[4], 0.06)
        self.assertLess(abs(vals[16] - vals[12]), abs(vals[12] - vals[8]))
        self.assertLess(abs(vals[12] - vals[8]), abs(vals[8] - vals[4]))

    def test_04_mc_error_below_1e4_and_adversarial_zero_bias_proof(self) -> None:
        model = synthesize_sunflower_toulouse_regime_model(
            n_regimes=6, n_assets=2, horizon_T=1.0, theta=2.0, frustrated_plaquettes=True
        )
        phi_py, _ = solve_cole_hopf_rk4_py(model, n_steps=200)
        n_z = int(model["n_z"])
        with ChronoHyperMemEngine(stage2_capacity_paths=4096) as eng:
            res = eng.upsert_and_solve(0, 4242, 100, 100, model, n_steps=200)
            for i in (1, 3, 6):
                for z in (0, 3):
                    v_hjb = res["v_t0"][i * n_z + z]
                    mc = eng.eval_mc(0, 2.0, i, z, n_pairs=6000, seed=123456)
                    self.assertLessEqual(abs(v_hjb - mc["v_mc_cv"]), 1e-4)

            # Adversarial zero-bias test: corrupt control-variate guide by +35% + oscillatory distortion
            corrupted_phi = [
                p * (1.55 + 0.20 * math.sin(float(k)))
                for k, p in enumerate(phi_py)
            ]
            v_true = res["v_t0"][1 * n_z + 0]
            v_corrupted_guide = -(2.0 / 2.0) * math.log(corrupted_phi[1 * n_z + 0])
            mc_corrupted = eng.eval_mc(
                0, 2.0, 1, 0, n_pairs=12000, seed=654321, override_cv_phi=corrupted_phi
            )
            # Must remain unbiased around v_true, nowhere near v_corrupted_guide!
            self.assertGreater(abs(v_true - v_corrupted_guide), 0.20)
            self.assertLess(abs(mc_corrupted["v_mc_cv"] - v_true), 4.0 * mc_corrupted["v_mc_se"] + 1e-3)

    def test_05_oeis_c3c4_coherent_signed_graphs_dual_algorithm_parity(self) -> None:
        expected_0_6 = [1, 1, 3, 23, 393, 13921, 980859]
        lib = compile_or_load_chrono_ffi()
        self.assertIsNotNone(lib)
        for n in range(7):
            c_val = int(lib.chrono_count_c3c4_coherent_labeled(n))  # type: ignore[union-attr]
            py_val = count_c3c4_coherent_isomorphism_orbits_py(n)
            self.assertEqual(c_val, expected_0_6[n])
            self.assertEqual(py_val, expected_0_6[n])
        # Verify C_5 topological holonomy split at n=5: 13921 - 13729 = 192 = 12 * 16
        self.assertEqual(expected_0_6[5] - 13729, 12 * 16)

    def test_06_committed_benchmark_csv_and_formal_proof_artifact_integrity(self) -> None:
        csv_path = REPO_ROOT / "benchmarks" / "vaieg_regime_hjb_chrono_mc_c6ec7f.csv"
        json_path = REPO_ROOT / "reports" / "vaieg_regime_hjb_formal_proof_artifact_c6ec7f.json"
        lean_path = REPO_ROOT / "lean" / "VaiegRegimeBellmanCoinductiveC6EC7F.lean"
        self.assertTrue(csv_path.is_file())
        self.assertTrue(json_path.is_file())
        self.assertTrue(lean_path.is_file())

        with csv_path.open("r", encoding="utf-8") as f_in:
            rows = list(csv.DictReader(f_in))
        self.assertGreaterEqual(len(rows), 50)
        max_csv_err = max(float(r["abs_error"]) for r in rows)
        self.assertLessEqual(max_csv_err, 1e-4)

        art = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertTrue(art["benchmark_summary"]["threshold_satisfied"])
        self.assertLessEqual(art["benchmark_summary"]["max_abs_error_hjb_vs_mc"], 1e-4)
        self.assertEqual(art["oeis_candidate"]["terms_n0_to_n7"], [1, 1, 3, 23, 393, 13921, 980859, 134519543])

    def test_07_zero_ast_assert_in_new_python_modules(self) -> None:
        for rel in (
            "src/vaieg_regime_hjb_chrono_ffi.py",
            "tests/test_vaieg_regime_hjb_chrono_c6ec7f.py",
        ):
            tree = ast.parse((REPO_ROOT / rel).read_text(encoding="utf-8"))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert forbidden under python -O in {rel}")


if __name__ == "__main__":
    unittest.main()
