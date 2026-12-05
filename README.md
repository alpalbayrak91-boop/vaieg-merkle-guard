# vaieg-merkle-guard (v0.2.0)

SPDX-License-Identifier: MIT

Zero-dependency **WebCrypto SHA-256 Tri-Domain & Multi-Forge Tiered Merkle Tree**, **Ed25519 Edge Execution Guard**, **W3C JSON-LD 1.1 Provenance Publisher & Companion Verifier**, paired with **30 Pure-Init Lean 4.36.0 (`--trust=0`)** formal theorems (`lean/VaiegMerkleGuard.lean`, `lean/VaiegTieredJsonLdGuard.lean`) and **Python 3.11+ cross-language reference verifiers** (`src/vaieg_merkle_guard_py.py`, `src/vaieg_tiered_verifier_py.py`).

Grounded in Okafor, Schorlemmer, Torres-Arias, and Davis, *"SoK: Analysis of Software Supply Chain Security by Establishing Secure Design Properties"* ([arXiv:2406.10109v1](https://arxiv.org/abs/2406.10109v1), ACM SCORED 2022), IETF RFC 8785 (JCS), IETF RFC 6962 / RFC 9162 (Certificate Transparency Merkle Trees), IETF RFC 8032 (Ed25519), and W3C JSON-LD 1.1 / PROV-O.

## v0.2.0 Multi-Forge Tiered Merkle Provenance & JSON-LD Companion Verifier

1. **Live 4-Forge Artifact & Provenance Harvester (`scripts/harvest_and_publish_multi_forge_jsonld.mjs`)**:
   - Fetches the latest 5 artifacts and associated provenance records from each of **GitHub** (`sigstore/cosign`), **GitLab** (`gitlab-org/cli`), **Zenodo** (open-access software DOIs + DataCite records), and **arXiv** (`cs.CR` e-prints + Atom/OAI-PMH records): **20 supply-chain lineages = 60 byte-verified Merkle leaves** (`317,725,099` raw binary bytes hashed via WebCrypto SHA-256).
   - Cross-verifies `10/10` GitHub release digests (`asset.digest`), `10/10` GitLab `checksums.txt` entries, and `5/5` Zenodo file checksums.
2. **3-Tier Domain-Separated RFC 9162 Merkle Forest (`src/vaieg_tiered_jsonld.mjs`)**:
   - **Tier 1 (`0x41`, `TIER1_SOURCE_REPO`)**: Source repository tarballs & TeX e-print source archives (`efb953e926f8a181303c0f61c640e73834ce3851ffb48972aa1a0f14618b6728`).
   - **Tier 2 (`0x42`, `TIER2_BUILD_ARTIFACT`)**: Compiled binaries, release bundles, and rendered PDFs cryptographically bound to Tier-1 leaf hashes via `upstreamLeafHash` (`538fbe8cfd5e559c0d16ccf890cb5f3f0cb58a7494d700440585ed95803dc13e`).
   - **Tier 3 (`0x43`, `TIER3_PUBLISHED_PACKAGE`)**: Published packages, DOI-minted JSON-LD archival records, and OAI-PMH descriptors cryptographically bound to Tier-2 leaf hashes (`3d798f7c6e55c21cabb9edbf35f8fe01e8db279c2e885ca0b8014f4990261148`).
   - **Unified Super-Root (`0x02` fold)**: `b6e33bed7a1ee92285156a6e2c0ba43e26316d1b6b1e7fa2fa6bd55af883ff56`.
3. **WebCrypto Ed25519 Edge Guard Root Signing & W3C JSON-LD 1.1 Bundle**:
   - Signs all 3 tier roots plus the unified super-root via `crypto.subtle.sign({ name: "Ed25519" }, ...)` and publishes signed envelopes, JWK/raw public key material, and all 60 RFC 9162 proof paths + 4-forge multiproofs to `reports/vaieg_multi_forge_provenance.jsonld` (`131,080 B`).
4. **Companion Verifier & Quantitative Assessment (`src/vaieg_tiered_verifier.mjs`, `src/vaieg_tiered_verifier_py.py`)**:
   - Recomputes RFC 8785 JCS metadata SHA-256 digests, canonical leaf hashes, 60 RFC 9162 inclusion proof paths (`4.6` steps / `151.80 B` raw binary / `431.40 B` serialized JSON-LD per leaf), 3 multiproofs, and the super-root.
   - Validates all 4 Ed25519 signatures in both WebCrypto (`162.69 ms` full-bundle verify; 200-iter warm microbench: sign `p50 = 0.1741 ms`, verify `p50 = 0.3337 ms`) and pure-Python strict RFC 8032 (`[L]A == O`, `S < L`, `214.46 ms`).
   - Verifies the **three VAIEG properties**: **Transparency** (`60/60` logged inclusion paths, zero shadow leaves), **Validity** (`4/4` Ed25519 root signatures + `20/20` unbroken `Tier 1 -> Tier 2 -> Tier 3` lineage triples), and **Separation** (`0x41/0x42/0x43` domain byte isolation + disjoint hermetic `envId` sets `{101..104}`, `{201..204}`, `{301..304}`), blocking `8/8` (`100%`) adversarial tamper classes.

## Pure-Init Lean 4.36.0 Formalizations (`30` Zero-Axiom Theorems)

Compiled under `lean --trust=0 -DwarningAsError=true` with zero external imports, zero `decide` tactics, and zero axioms (`#print axioms` outputs `does not depend on any axioms` for all 30 theorems across `lean/VaiegMerkleGuard.lean` [18 theorems] and `lean/VaiegTieredJsonLdGuard.lean` [12 theorems]):

| # | Module & Theorem | Security / Mathematical Property |
|---|---|---|
| 1 | `VaiegTieredJsonLdGuard.tierCode_injective` | Tier domain codes (`0x41`, `0x42`, `0x43`) are strictly injective |
| 2 | `VaiegTieredJsonLdGuard.tieredSuperRoot_injective` | Collision-free `0x02` super-node fold uniquely pins `(tier1Root, tier2Root, tier3Root)` |
| 3 | `VaiegTieredJsonLdGuard.companion_verifier_implies_transparency` | Verifier acceptance implies `VaiegProperty1Transparent` across all 3 tiers and super-root |
| 4 | `VaiegTieredJsonLdGuard.companion_verifier_implies_validity` | Verifier acceptance implies `VaiegProperty2Valid` (Ed25519 root auth + `T1 -> T2 -> T3` lineage) |
| 5 | `VaiegTieredJsonLdGuard.companion_verifier_implies_separation` | Verifier acceptance implies `VaiegProperty3Separated` (domain isolation + pairwise disjoint `envId`) |
| 6 | `VaiegTieredJsonLdGuard.companion_verifier_sound_all_three_vaieg_properties` | Unified soundness theorem establishing all three VAIEG SoK properties simultaneously |
| 7 | `VaiegTieredJsonLdGuard.verifier_rejects_broken_t1_t2_lineage` | Tampered `Tier 1 -> Tier 2` upstream digest forces `verifyTieredChainBundle = false` |
| 8 | `VaiegTieredJsonLdGuard.verifier_rejects_broken_t2_t3_lineage` | Tampered `Tier 2 -> Tier 3` upstream digest forces `verifyTieredChainBundle = false` |
| 9 | `VaiegTieredJsonLdGuard.verifier_rejects_cross_tier_confusion` | Cross-tier leaf substitution forces `verifyTieredChainBundle = false` |
| 10 | `VaiegTieredJsonLdGuard.verifier_rejects_env_overlap` | Hermetic `envId` overlap across tiers forces `verifyTieredChainBundle = false` |
| 11 | `VaiegTieredJsonLdGuard.verifier_rejects_invalid_super_sig` | Invalid or forged super-root Ed25519 signature forces `verifyTieredChainBundle = false` |
| 12 | `VaiegTieredJsonLdGuard.transitive_supply_chain_pinning` | Collision-free leaf hashes uniquely pin both upstream build and source leaves from any verified Tier-3 package |

## Novel Combinatorial Sequences (RFC 9162 Multi-Domain Multiproofs)

For a `4n`-leaf RFC 9162 tier tree partitioned into 4 equal `n`-leaf forge blocks (`[0, n)`, `[n, 2n)`, `[2n, 3n)`, `[3n, 4n)`):
- `W_quad(n)` (total external sibling hashes summed over all `n^4` 4-forge quadruples, `n = 1..16`):
  `0, 64, 459, 2048, 5325, 12528, 25186, 49152, 78651, 125200, 193479, 283392, 404248, 556640, 767700, 1048576`
- `S_quad(n)` (total sibling hashes saved by deduplicated 4-forge multiproofs vs 4 independent proofs over all `n^4` quadruples, `n = 1..16`):
  `8, 128, 729, 2048, 6175, 11664, 21462, 32768, 70065, 98800, 136609, 186624, 263640, 343392, 433800, 524288`

For a `3n`-leaf RFC 9162 tri-domain tree (`SBOM`, `MODEL`, `TOOL`, `n = 1..18`):
- `W_tri(n)`: `0, 24, 120, 384, 810, 1608, 2800, 4608, 6723, 9480, 13838, 18048, 23270, 30632, 39000, 49152, 60656, 71280`
- `S_tri(n)`: `5, 40, 177, 320, 665, 1416, 2002, 2560, 3888, 5320, 9515, 11328, 13741, 16016, 18375, 20480, 25755, 31104`

## Local Reproduction (`0.00 USD` runtime cost, zero external packages)

```bash
node ./scripts/harvest_and_publish_multi_forge_jsonld.mjs ./reports
node ./benchmarks/bench_10k_supply_graph.mjs ./reports/vaieg_10k_benchmark_report.json
python3 -m unittest discover -s tests -v
```
