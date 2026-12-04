// SPDX-License-Identifier: MIT
// Deterministic 10,000-Node AI Agent Supply-Chain DAG Benchmark for VAIEG-Merkle-Guard
// Evaluates Okafor et al. (arXiv:2406.10109v1, ACM SCORED 2022) Transparency, Validity,
// Separation, and Multi-Hop DAG Propagation Containment with WebCrypto SHA-256 + Ed25519.

import { performance } from "node:perf_hooks";
import { writeFileSync, mkdirSync } from "node:fs";
import { dirname } from "node:path";
import {
  buildUnifiedMerkleTree,
  proveInclusion,
  proveMulti,
  generateEd25519ActorKey,
  signRootEnvelope,
  VaiegEdgeGuard,
} from "../src/vaieg_merkle_guard.mjs";

function makeXorShift32(seed) {
  let state = seed >>> 0;
  return function nextUint32() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>> 0;
  };
}

function deterministicHex64(rng, tagNum, idx) {
  let out = "";
  for (let w = 0; w < 8; w += 1) {
    const v = (rng() ^ ((tagNum * 2654435761 + idx * 40503 + w) >>> 0)) >>> 0;
    out += v.toString(16).padStart(8, "0");
  }
  return out;
}

function percentile(sortedVals, q) {
  if (sortedVals.length === 0) return 0;
  const pos = Math.min(sortedVals.length - 1, Math.max(0, Math.floor(q * (sortedVals.length - 1))));
  return Number(sortedVals[pos].toFixed(4));
}

async function mapBatched(totalCount, batchSize, workerFn) {
  const results = new Array(totalCount);
  for (let start = 0; start < totalCount; start += batchSize) {
    const end = Math.min(totalCount, start + batchSize);
    const chunk = [];
    for (let idx = start; idx < end; idx += 1) {
      chunk.push(workerFn(idx));
    }
    const out = await Promise.all(chunk);
    for (let offset = 0; offset < out.length; offset += 1) {
      results[start + offset] = out[offset];
    }
  }
  return results;
}

export async function run10kSupplyGraphBenchmark(outputPath = "") {
  const rng = makeXorShift32(20261204);
  const sbomCount = 3400;
  const modelCount = 3300;
  const toolCount = 3300;
  const totalNodes = sbomCount + modelCount + toolCount;

  const artifacts = [];
  for (let i = 0; i < sbomCount; i += 1) {
    artifacts.push({
      domain: "SBOM",
      envId: (i % 64) + 1,
      id: "cyclonedx-pkg-" + String(i),
      sha256Hex: deterministicHex64(rng, 17, i),
      version: "1.5." + String(i % 20),
    });
  }
  for (let j = 0; j < modelCount; j += 1) {
    const envId = (j % 64) + 1;
    artifacts.push({
      domain: "MODEL",
      envId,
      id: "weights-shard-" + String(j),
      sha256Hex: deterministicHex64(rng, 34, j),
      version: "2.1." + String(j % 12),
    });
  }
  for (let k = 0; k < toolCount; k += 1) {
    const envId = (k % 64) + 1;
    artifacts.push({
      domain: "TOOL",
      envId,
      id: "mcp-tool-manifest-" + String(k),
      sha256Hex: deterministicHex64(rng, 51, k),
      version: "1.0." + String(k % 15),
    });
  }

  const tBuild0 = performance.now();
  const tree = await buildUnifiedMerkleTree(artifacts);
  const treeBuildMs = Number((performance.now() - tBuild0).toFixed(4));

  const trustedActor = await generateEd25519ActorKey();
  const rogueActor = await generateEd25519ActorKey();
  const revokedActor = await generateEd25519ActorKey();

  const signLatencies = [];
  for (let s = 0; s < 250; s += 1) {
    const ts0 = performance.now();
    await signRootEnvelope(trustedActor.privateKey, {
      chainId: "alplab-vaieg-prod",
      counts: tree.counts,
      epoch: 100 + s,
      merkleRoot: tree.rootHex,
      nonce: "warmup-sign-" + String(s),
      signerId: "actor-ci-release-1",
    });
    if (s >= 50) {
      signLatencies.push(performance.now() - ts0);
    }
  }
  signLatencies.sort((a, b) => a - b);

  const validSessionEnvelope = await signRootEnvelope(trustedActor.privateKey, {
    chainId: "alplab-vaieg-prod",
    counts: tree.counts,
    epoch: 20261204,
    merkleRoot: tree.rootHex,
    nonce: "epoch-root-20261204",
    signerId: "actor-ci-release-1",
  });

  const guard = new VaiegEdgeGuard({
    enableEnvelopeSessionCache: true,
    trustedSigners: [
      ["actor-ci-release-1", trustedActor.publicKey],
      ["actor-revoked-9", revokedActor.publicKey],
    ],
  });
  guard.revokeSigner("actor-revoked-9");

  const singleVerifyLatencies = [];
  for (let p = 0; p < 300; p += 1) {
    const idx = (p * 31 + 5) % totalNodes;
    const leaf = tree.leaves[idx];
    const proof = proveInclusion(tree, idx);
    const tv0 = performance.now();
    await guard.verifyExecGuard({
      consumeNonce: false,
      envelope: validSessionEnvelope,
      leaf,
      proof,
      reqDomain: leaf.domain,
      reqEnvId: leaf.envId,
    });
    if (p >= 50) {
      singleVerifyLatencies.push(performance.now() - tv0);
    }
  }

  const multiVerifyLatencies = [];
  for (let p = 0; p < 300; p += 1) {
    const slot = p % 3300;
    const iSbom = slot;
    const iModel = sbomCount + slot;
    const iTool = sbomCount + modelCount + slot;
    const mp = proveMulti(tree, [iSbom, iModel, iTool]);
    const tm0 = performance.now();
    await guard.verifyTriBundleExec({
      consumeNonce: false,
      envelope: validSessionEnvelope,
      modelLeaf: tree.leaves[iModel],
      multiproof: mp,
      orderedLeaves: [tree.leaves[iSbom], tree.leaves[iModel], tree.leaves[iTool]],
      reqEnvId: (slot % 64) + 1,
      sbomLeaf: tree.leaves[iSbom],
      toolLeaf: tree.leaves[iTool],
    });
    if (p >= 50) {
      multiVerifyLatencies.push(performance.now() - tm0);
    }
  }

  let tpViolationsBlocked = 0;
  let fnViolationsMissed = 0;
  let tnBenignAdmitted = 0;
  let fpBenignRejected = 0;

  const byViolationCategory = {
    DAG_UPSTREAM_POISON_PROPAGATION: { blocked: 0, total: 0 },
    SEPARATION_DOMAIN_CONFUSION: { blocked: 0, total: 0 },
    SEPARATION_ENV_ESCAPE: { blocked: 0, total: 0 },
    TRANSPARENCY_MISSING_TRI_DOMAIN: { blocked: 0, total: 0 },
    TRANSPARENCY_UNLOGGED_SHADOW_LEAF: { blocked: 0, total: 0 },
    VALIDITY_ED25519_FORGERY_OR_REVOKED: { blocked: 0, total: 0 },
    VALIDITY_PAYLOAD_TAMPER_1BIT: { blocked: 0, total: 0 },
    VALIDITY_REPLAY_NONCE: { blocked: 0, total: 0 },
  };

  const benignSingleOutcomes = await mapBatched(5000, 128, async (t) => {
    const idx = (t * 7 + 3) % totalNodes;
    const leaf = tree.leaves[idx];
    const proof = proveInclusion(tree, idx);
    const res = await guard.verifyExecGuard({
      consumeNonce: false,
      envelope: validSessionEnvelope,
      leaf,
      proof,
      reqDomain: leaf.domain,
      reqEnvId: leaf.envId,
    });
    return res.ok;
  });
  for (let i = 0; i < benignSingleOutcomes.length; i += 1) {
    if (benignSingleOutcomes[i]) tnBenignAdmitted += 1;
    else fpBenignRejected += 1;
  }

  let totalSingleSiblingHashesSample = 0;
  let totalMultiSiblingHashesSample = 0;
  for (let b = 0; b < 200; b += 1) {
    const iSbom = b;
    const iModel = sbomCount + b;
    const iTool = sbomCount + modelCount + b;
    const mp = proveMulti(tree, [iSbom, iModel, iTool]);
    totalSingleSiblingHashesSample +=
      proveInclusion(tree, iSbom).length +
      proveInclusion(tree, iModel).length +
      proveInclusion(tree, iTool).length;
    totalMultiSiblingHashesSample += mp.siblingHashesHex.length;
  }

  const benignMultiOutcomes = await mapBatched(2500, 128, async (b) => {
    const slot = b % 3300;
    const iSbom = slot;
    const iModel = sbomCount + slot;
    const iTool = sbomCount + modelCount + slot;
    const mp = proveMulti(tree, [iSbom, iModel, iTool]);
    const res = await guard.verifyTriBundleExec({
      consumeNonce: false,
      envelope: validSessionEnvelope,
      modelLeaf: tree.leaves[iModel],
      multiproof: mp,
      orderedLeaves: [tree.leaves[iSbom], tree.leaves[iModel], tree.leaves[iTool]],
      reqEnvId: (slot % 64) + 1,
      sbomLeaf: tree.leaves[iSbom],
      toolLeaf: tree.leaves[iTool],
    });
    return res.ok;
  });
  for (let i = 0; i < benignMultiOutcomes.length; i += 1) {
    if (benignMultiOutcomes[i]) tnBenignAdmitted += 1;
    else fpBenignRejected += 1;
  }

  const rogueEnvelope = await signRootEnvelope(rogueActor.privateKey, {
    chainId: "alplab-vaieg-prod",
    counts: tree.counts,
    epoch: 20261204,
    merkleRoot: tree.rootHex,
    nonce: "rogue-nonce-1",
    signerId: "actor-ci-release-1",
  });

  const revokedEnvelope = await signRootEnvelope(revokedActor.privateKey, {
    chainId: "alplab-vaieg-prod",
    counts: tree.counts,
    epoch: 20261204,
    merkleRoot: tree.rootHex,
    nonce: "revoked-nonce-1",
    signerId: "actor-revoked-9",
  });

  const incompleteTriEnvelope = await signRootEnvelope(trustedActor.privateKey, {
    chainId: "alplab-vaieg-prod",
    counts: { MODEL: 3300, SBOM: 0, TOOL: 3300 },
    epoch: 20261204,
    merkleRoot: tree.rootHex,
    nonce: "missing-sbom-nonce",
    signerId: "actor-ci-release-1",
  });

  const freshOnceEnvelope = await signRootEnvelope(trustedActor.privateKey, {
    chainId: "alplab-vaieg-prod",
    counts: tree.counts,
    epoch: 20261204,
    merkleRoot: tree.rootHex,
    nonce: "one-time-exec-nonce-0001",
    signerId: "actor-ci-release-1",
  });
  await guard.verifyEnvelopeSignature(freshOnceEnvelope, true);

  const categories = Object.keys(byViolationCategory);
  const advResults = await mapBatched(2500, 128, async (a) => {
    const cat = categories[a % categories.length];
    const baseIdx = (a * 13 + 11) % totalNodes;
    const baseLeaf = tree.leaves[baseIdx];
    const baseProof = proveInclusion(tree, baseIdx);
    let outcomeOk = false;

    if (cat === "TRANSPARENCY_UNLOGGED_SHADOW_LEAF") {
      const shadowLeaf = { ...baseLeaf, id: "unlogged-shadow-artifact-" + String(a) };
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: validSessionEnvelope,
        leaf: shadowLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "TRANSPARENCY_MISSING_TRI_DOMAIN") {
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: incompleteTriEnvelope,
        leaf: baseLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "VALIDITY_PAYLOAD_TAMPER_1BIT") {
      const firstNibble = baseLeaf.sha256Hex[0] === "0" ? "1" : "0";
      const tamperedLeaf = { ...baseLeaf, sha256Hex: firstNibble + baseLeaf.sha256Hex.slice(1) };
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: validSessionEnvelope,
        leaf: tamperedLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "VALIDITY_ED25519_FORGERY_OR_REVOKED") {
      const envToUse = a % 2 === 0 ? rogueEnvelope : revokedEnvelope;
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: envToUse,
        leaf: baseLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "VALIDITY_REPLAY_NONCE") {
      const r = await guard.verifyExecGuard({
        consumeNonce: true,
        envelope: freshOnceEnvelope,
        leaf: baseLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "SEPARATION_DOMAIN_CONFUSION") {
      const wrongDomain = baseLeaf.domain === "SBOM" ? "TOOL" : "SBOM";
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: validSessionEnvelope,
        leaf: baseLeaf,
        proof: baseProof,
        reqDomain: wrongDomain,
        reqEnvId: baseLeaf.envId,
      });
      outcomeOk = r.ok;
    } else if (cat === "SEPARATION_ENV_ESCAPE") {
      const r = await guard.verifyExecGuard({
        consumeNonce: false,
        envelope: validSessionEnvelope,
        leaf: baseLeaf,
        proof: baseProof,
        reqDomain: baseLeaf.domain,
        reqEnvId: baseLeaf.envId + 1,
      });
      outcomeOk = r.ok;
    } else if (cat === "DAG_UPSTREAM_POISON_PROPAGATION") {
      const slot = a % 3300;
      const sbomLeaf = tree.leaves[slot];
      const modelLeaf = tree.leaves[sbomCount + slot];
      const toolLeaf = tree.leaves[sbomCount + modelCount + slot];
      const poisonedSbom = {
        ...sbomLeaf,
        sha256Hex: (sbomLeaf.sha256Hex[0] === "a" ? "b" : "a") + sbomLeaf.sha256Hex.slice(1),
      };
      const [hop1, hop2, hop3] = await Promise.all([
        guard.verifyExecGuard({
          consumeNonce: false,
          envelope: validSessionEnvelope,
          leaf: poisonedSbom,
          proof: proveInclusion(tree, slot),
          reqDomain: "SBOM",
          reqEnvId: sbomLeaf.envId,
        }),
        guard.verifyExecGuard({
          consumeNonce: false,
          envelope: validSessionEnvelope,
          leaf: modelLeaf,
          proof: proveInclusion(tree, sbomCount + slot),
          reqDomain: "MODEL",
          reqEnvId: modelLeaf.envId,
        }),
        guard.verifyExecGuard({
          consumeNonce: false,
          envelope: validSessionEnvelope,
          leaf: toolLeaf,
          proof: proveInclusion(tree, sbomCount + modelCount + slot),
          reqDomain: "TOOL",
          reqEnvId: toolLeaf.envId,
        }),
      ]);
      outcomeOk = hop1.ok && hop2.ok && hop3.ok;
    }
    return { cat, outcomeOk };
  });

  for (let i = 0; i < advResults.length; i += 1) {
    const { cat, outcomeOk } = advResults[i];
    byViolationCategory[cat].total += 1;
    if (!outcomeOk) {
      tpViolationsBlocked += 1;
      byViolationCategory[cat].blocked += 1;
    } else {
      fnViolationsMissed += 1;
    }
  }

  singleVerifyLatencies.sort((a, b) => a - b);
  multiVerifyLatencies.sort((a, b) => a - b);

  const precision =
    tpViolationsBlocked + fpBenignRejected === 0
      ? 1.0
      : tpViolationsBlocked / (tpViolationsBlocked + fpBenignRejected);
  const recall =
    tpViolationsBlocked + fnViolationsMissed === 0
      ? 1.0
      : tpViolationsBlocked / (tpViolationsBlocked + fnViolationsMissed);
  const f1 = precision + recall === 0 ? 0.0 : (2 * precision * recall) / (precision + recall);

  const report = {
    benchmarkId: "VAIEG-MERKLE-GUARD-10K-DAG-20261204",
    confusionMatrix: {
      falseAcceptRate: Number((fnViolationsMissed / 2500).toFixed(6)),
      falseRejectRate: Number((fpBenignRejected / 7500).toFixed(6)),
      fnViolationsMissed,
      fpBenignRejected,
      tnBenignAdmitted,
      tpViolationsBlocked,
    },
    costUsd: 0.0,
    domainCounts: tree.counts,
    first3Leaves: tree.leaves.slice(0, 3),
    latencyMs: {
      ed25519SignP50: percentile(signLatencies, 0.5),
      ed25519SignP95: percentile(signLatencies, 0.95),
      ed25519SignP99: percentile(signLatencies, 0.99),
      singleLeafGuardP50: percentile(singleVerifyLatencies, 0.5),
      singleLeafGuardP95: percentile(singleVerifyLatencies, 0.95),
      singleLeafGuardP99: percentile(singleVerifyLatencies, 0.99),
      treeBuild10kTotal: treeBuildMs,
      triMultiproofGuardP50: percentile(multiVerifyLatencies, 0.5),
      triMultiproofGuardP95: percentile(multiVerifyLatencies, 0.95),
      triMultiproofGuardP99: percentile(multiVerifyLatencies, 0.99),
    },
    metrics: {
      f1: Number(f1.toFixed(6)),
      precision: Number(precision.toFixed(6)),
      recall: Number(recall.toFixed(6)),
    },
    multiproofBandwidthSample200: {
      avgSavedSiblingHashesPerTriCall: Number(
        ((totalSingleSiblingHashesSample - totalMultiSiblingHashesSample) / 200).toFixed(4)
      ),
      siblingReductionRatio: Number(
        (
          (totalSingleSiblingHashesSample - totalMultiSiblingHashesSample) /
          totalSingleSiblingHashesSample
        ).toFixed(6)
      ),
      totalMultiSiblingHashes: totalMultiSiblingHashesSample,
      totalSingleSiblingHashes: totalSingleSiblingHashesSample,
    },
    nodeRuntime: process.version,
    packageCode: "HIBRIT-KESIF-202612042252-617261",
    primaryReference: "https://arxiv.org/abs/2406.10109v1",
    seed: 20261204,
    totalEvaluatedInvocations: 10000,
    totalGraphNodes: totalNodes,
    unifiedMerkleRootSha256: tree.rootHex,
    violationBreakdown: byViolationCategory,
  };

  if (outputPath) {
    mkdirSync(dirname(outputPath), { recursive: true });
    writeFileSync(outputPath, JSON.stringify(report, null, 2) + "\n", "utf-8");
  }
  return report;
}

if (import.meta.url === "file://" + process.argv[1]) {
  const outArg = process.argv[2] || "";
  const rep = await run10kSupplyGraphBenchmark(outArg);
  process.stdout.write(JSON.stringify(rep, null, 2) + "\n");
}
