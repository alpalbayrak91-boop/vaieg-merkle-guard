# vaieg-merkle-guard

SPDX-License-Identifier: MIT

Zero-dependency **WebCrypto SHA-256 Tri-Domain Merkle Tree (`SBOM`, `MODEL`, `TOOL`)** and **Ed25519 Edge Execution Guard**, paired with a **Pure-Init Lean 4.36.0 (`--trust=0`)** formal proof module (`lean/VaiegMerkleGuard.lean`) and a **Python 3.12 cross-language reference verifier** (`src/vaieg_merkle_guard_py.py`).

Grounded in Okafor, Schorlemmer, Torres-Arias, and Davis, *"SoK: Analysis of Software Supply Chain Security by Establishing Secure Design Properties"* ([arXiv:2406.10109v1](https://arxiv.org/abs/2406.10109v1), ACM SCORED 2022), IETF RFC 8785 (JCS), IETF RFC 6962 / RFC 9162 (Certificate Transparency Merkle Trees), and IETF RFC 8032 (Ed25519).

## Architecture

1. **Tri-Domain Canonical Leaf Isolation (`0x00 || domain_byte || JCS(record)`)**:
   - `SBOM` (`0x11`): CycloneDX 1.5 component digests
   - `MODEL` (`0x22`): model weight shard, adapter, and tokenizer digests
   - `TOOL` (`0x33`): MCP tool capability schema and sandbox digests
   - Internal nodes hash `0x01 || left_32B || right_32B` under RFC 9162 left-complete binary splits, binding all three domains into one unified 32-byte Merkle root while preventing second-preimage and cross-domain confusion attacks.
2. **Ed25519 Edge Execution Envelope (`VAIEG-MERKLE-GUARD-V1\x00`)**:
   - Signs canonical JCS metadata `(chainId, counts: {MODEL, SBOM, TOOL}, epoch, merkleRoot, nonce, signerId)` with WebCrypto Ed25519.
   - Enforces tri-domain non-emptiness (`SBOM >= 1`, `MODEL >= 1`, `TOOL >= 1`), signer revocation, anti-replay nonces, inclusion/multiproof verification, exact domain tag matching, and hermetic `envId` isolation before admitting any agent artifact execution.
3. **Deduplicated Tri-Domain RFC 9162 Multiproofs (`proveMulti` / `verifyMulti`)**:
   - Simultaneously verifies `(SBOM_i, MODEL_j, TOOL_k)` in a single pruned Merkle traversal, saving `5` or `7` sibling hashes on anchor triples (`{0, n, 2n}` in `3n`-leaf trees) according to whether `3n <= 4 * 2^(floor(log2 n))`.

## Pure-Init Lean 4.36.0 Formalization (`lean/VaiegMerkleGuard.lean`)

Compiled under `lean --trust=0 -DwarningAsError=true` with zero external imports and zero axioms (`#print axioms` outputs `does not depend on any axioms` for all 18 theorems):

| # | Theorem | Security / Mathematical Property |
|---|---|---|
| 1 | `exec_requires_valid_inclusion_and_sig` | Primary gate: `execGuard = true` implies valid Merkle inclusion proof and valid Ed25519 signature |
| 2 | `exec_guard_iff_all_gates` | Complete bidirectional (`Iff`) characterization across all 6 pre-execution gates |
| 3 | `exec_rejects_invalid_inclusion` | Tampered payload or broken Merkle path forces `execGuard = false` |
| 4 | `exec_rejects_invalid_sig` | Forged signature or revoked/untrusted signer forces `execGuard = false` |
| 5 | `exec_rejects_replay_nonce` | Replayed nonce in `replayLog` forces `execGuard = false` |
| 6 | `exec_rejects_missing_tri_domain` | Missing `SBOM`, `MODEL`, or `TOOL` domain forces `execGuard = false` |
| 7 | `exec_rejects_domain_confusion` | Presenting an `SBOM` leaf for a `TOOL`/`MODEL` slot forces `execGuard = false` |
| 8 | `exec_rejects_env_escape` | Cross-sandbox execution (`leaf.envId != reqEnvId`) forces `execGuard = false` |
| 9 | `merkle_path_collision_free_unique` | Collision-free leaf/node hashes uniquely pin `ArtifactLeaf` along any Merkle path |
| 10 | `omega_lean_tri_root_binding_injective` | Unified `triRoot` injectively binds `(sbomRoot, modelRoot, toolRoot)` |
| 11 | `omega_lean_transparency_soundness` | Admitted chains satisfy Okafor et al. Section 3.2 `SoKTransparent` |
| 12 | `omega_lean_transparency_unlogged_rejected` | Shadow/unlogged artifacts fail `execGuard` against every logged root |
| 13 | `omega_lean_validity_soundness` | Admitted links satisfy Okafor et al. Section 3.2 `SoKValidLink` |
| 14 | `omega_lean_separation_hermetic_isolation` | Disjoint scheduler `reqEnvId` assignments enforce `SoKSeparated` |
| 15 | `omega_lean_separation_no_cross_env_leak` | Artifact admitted in `idA` is rejected in every `idB != idA` |
| 16 | `omega_lean_dag_propagation_containment` | Multi-hop DAG upstream failure blocks downstream execution (`evalDagChain = false`) |
| 17 | `omega_lean_bitemporal_log_monotonicity` | Append-only log extension `log ++ ext` preserves `SoKTransparent` |
| 18 | `omega_lean_binary_tree_leaf_internal_law` | Pruned multiproof binary tree satisfies `multiLeaves t = multiInternal t + 1` |

## 10,000-Node Supply-Chain DAG Benchmark

Reproduce locally (0.00 USD runtime cost, zero external packages):

```bash
node ./benchmarks/bench_10k_supply_graph.mjs ./reports/vaieg_10k_benchmark_report.json
python3 -m unittest discover -s tests -v
```

Deterministic results (`seed = 20261204`, `10,000` nodes = `3,400 SBOM + 3,300 MODEL + 3,300 TOOL`, unified root `ab14faaafab9c3c606f540f4deae4722369a8f4d131664d7c1c757718f671210`):
- **Precision**: `1.000000` (`TP = 2500/2500` across 8 violation classes, `FP = 0/7500`)
- **Recall**: `1.000000` (`FN = 0/2500`, `falseAcceptRate = 0.000000`, `falseRejectRate = 0.000000`)
- **Tri-Domain Multiproof Bandwidth Reduction**: `7.0` sibling hashes saved per tri-domain call (`7000` vs `8400` over 200 calls, `16.67%` reduction)

## Novel Combinatorial Sequences (RFC 9162 Tri-Domain Multiproofs)

For a `3n`-leaf RFC 9162 Merkle tree partitioned into `[0, n)`, `[n, 2n)`, `[2n, 3n)`:
- `W_tri(n)` (total external sibling hashes summed over all `n^3` tri-domain triples, `n = 1..18`):
  `0, 24, 120, 384, 810, 1608, 2800, 4608, 6723, 9480, 13838, 18048, 23270, 30632, 39000, 49152, 60656, 71280`
- `S_tri(n)` (total sibling hashes saved by deduplicated multiproofs vs 3 independent proofs over all `n^3` triples, `n = 1..18`):
  `5, 40, 177, 320, 665, 1416, 2002, 2560, 3888, 5320, 9515, 11328, 13741, 16016, 18375, 20480, 25755, 31104`
