// SPDX-License-Identifier: MIT
// VAIEG Companion Verifier for Tiered Multi-Forge JSON-LD Provenance Bundles
// Recomputes SHA-256 hashes, validates WebCrypto Ed25519 signatures, checks the
// three VAIEG properties (Transparency, Validity, Separation; arXiv:2406.10109),
// and logs latency, proof sizes, and verification success metrics.

import {
  bytesToHex,
  hashNodeWebCrypto,
  hexToBytesChecked,
  isValidHex64,
  rfc9162SplitPoint,
} from "./vaieg_merkle_guard.mjs";
import {
  GENESIS_UPSTREAM_HEX,
  SUPPORTED_PLATFORMS,
  TIER_CODES,
  computeTieredSuperRootWebCrypto,
  encodeSuperRootEnvelopePayload,
  encodeTierRootEnvelopePayload,
  hashCanonicalJsonHexWebCrypto,
  hashTieredLeafWebCrypto,
  resolveHermeticEnvId,
} from "./vaieg_tiered_jsonld.mjs";

const subtle =
  globalThis.crypto && globalThis.crypto.subtle
    ? globalThis.crypto.subtle
    : (await import("node:crypto")).webcrypto.subtle;
const textEncoder = new TextEncoder();

// Ed25519 prime subgroup order L = 2^252 + 27742317777372353535851937790883648493
const ED25519_ORDER_L =
  (1n << 252n) + 27742317777372353535851937790883648493n;

// Known small-order / identity point encodings on Ed25519 (RFC 8032 / ZIP-215)
const LOW_ORDER_PUBKEY_HEX = new Set([
  "0000000000000000000000000000000000000000000000000000000000000000",
  "0100000000000000000000000000000000000000000000000000000000000000",
  "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  "0000000000000000000000000000000000000000000000000000000000000080",
  "0100000000000000000000000000000000000000000000000000000000000080",
  "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
]);

function nowMs() {
  if (globalThis.performance && typeof globalThis.performance.now === "function") {
    return globalThis.performance.now();
  }
  return Date.now();
}

function constantTimeHexEq(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  }
  return diff === 0;
}

function bytesToBase64UrlClean(bytes) {
  let binary = "";
  for (let i = 0; i < bytes.length; i += 1) {
    binary += String.fromCharCode(bytes[i]);
  }
  const b64 =
    typeof globalThis.btoa === "function"
      ? globalThis.btoa(binary)
      : Buffer.from(bytes).toString("base64");
  let url = b64.split("+").join("-").split("/").join("_");
  while (url.endsWith("=")) {
    url = url.slice(0, -1);
  }
  return url;
}

export function isCanonicalEd25519SignatureBytes(sigBytes) {
  if (!(sigBytes instanceof Uint8Array) || sigBytes.length !== 64) {
    return false;
  }
  let s = 0n;
  for (let i = 31; i >= 0; i -= 1) {
    s = (s << 8n) | BigInt(sigBytes[32 + i]);
  }
  return s < ED25519_ORDER_L;
}

export async function verifyTierInclusionPath(leafHashBytes, proofSteps, expectedRootHex) {
  if (!isValidHex64(expectedRootHex) || !Array.isArray(proofSteps)) {
    return false;
  }
  let acc = leafHashBytes;
  for (let i = 0; i < proofSteps.length; i += 1) {
    const step = proofSteps[i];
    if (!step || !isValidHex64(step.hashHex)) {
      return false;
    }
    const sib = hexToBytesChecked(step.hashHex);
    if (step.side === "left") {
      acc = await hashNodeWebCrypto(sib, acc);
    } else if (step.side === "right") {
      acc = await hashNodeWebCrypto(acc, sib);
    } else {
      return false;
    }
  }
  return constantTimeHexEq(bytesToHex(acc), expectedRootHex.toLowerCase());
}

export async function verifyTierMultiproofDigests(leafDigestsInOrder, multiproof, expectedRootHex) {
  if (
    !multiproof ||
    !Array.isArray(multiproof.indices) ||
    !Array.isArray(leafDigestsInOrder) ||
    leafDigestsInOrder.length === 0 ||
    leafDigestsInOrder.length !== multiproof.indices.length ||
    !Number.isInteger(multiproof.leafCount) ||
    multiproof.leafCount <= 0 ||
    !Array.isArray(multiproof.siblingHashesHex) ||
    !isValidHex64(expectedRootHex)
  ) {
    return false;
  }
  const digestByIdx = new Map();
  for (let i = 0; i < multiproof.indices.length; i += 1) {
    const idx = multiproof.indices[i];
    if (!Number.isInteger(idx) || idx < 0 || idx >= multiproof.leafCount) {
      return false;
    }
    if (i > 0 && idx <= multiproof.indices[i - 1]) {
      return false;
    }
    digestByIdx.set(idx, leafDigestsInOrder[i]);
  }
  let cursor = 0;
  async function reconstruct(lo, hi, qs) {
    if (qs.length === 0) {
      if (cursor >= multiproof.siblingHashesHex.length) {
        throw new Error("Multiproof sibling underflow");
      }
      const hx = multiproof.siblingHashesHex[cursor];
      cursor += 1;
      if (!isValidHex64(hx)) {
        throw new Error("Invalid sibling hex");
      }
      return hexToBytesChecked(hx);
    }
    if (hi - lo === 1) {
      return digestByIdx.get(lo);
    }
    const k = rfc9162SplitPoint(hi - lo);
    const mid = lo + k;
    const leftQ = [];
    const rightQ = [];
    for (let i = 0; i < qs.length; i += 1) {
      if (qs[i] < mid) leftQ.push(qs[i]);
      else rightQ.push(qs[i]);
    }
    const leftBytes = await reconstruct(lo, mid, leftQ);
    const rightBytes = await reconstruct(mid, hi, rightQ);
    return hashNodeWebCrypto(leftBytes, rightBytes);
  }
  try {
    const rootBytes = await reconstruct(0, multiproof.leafCount, multiproof.indices);
    if (cursor !== multiproof.siblingHashesHex.length) {
      return false;
    }
    return constantTimeHexEq(bytesToHex(rootBytes), expectedRootHex.toLowerCase());
  } catch {
    return false;
  }
}

export async function verifyTieredJsonLdDocument(doc, options = {}) {
  const tStart = nowMs();
  const errors = [];
  const revokedSigners = new Set(options.revokedSigners || []);

  if (!doc || typeof doc !== "object") {
    return {
      errors: ["DOCUMENT_NOT_OBJECT"],
      ok: false,
      vaiegProperties: {
        separation: { ok: false, checks: {} },
        transparency: { ok: false, checks: {} },
        validity: { ok: false, checks: {} },
      },
    };
  }

  const ctxOk =
    Boolean(doc["@context"]) &&
    doc["@context"].vaieg === "https://alplab.dev/ns/vaieg-tiered-merkle/v1#" &&
    Array.isArray(doc.artifacts) &&
    doc.artifacts.length > 0 &&
    Boolean(doc.signedTierRoots) &&
    Boolean(doc.signedSuperRoot) &&
    Boolean(doc.verificationMethod);
  if (!ctxOk) {
    errors.push("INVALID_JSONLD_CONTEXT_OR_STRUCTURE");
  }

  const tSigStart = nowMs();
  let pubKey = null;
  let pubKeyValid = false;
  const vm = doc.verificationMethod || {};
  const pubHex = String(vm.publicKeyHex || "").toLowerCase();
  const expectedSignerId = String(vm.id || "");

  if (
    isValidHex64(pubHex) &&
    !LOW_ORDER_PUBKEY_HEX.has(pubHex) &&
    expectedSignerId.length > 0 &&
    !revokedSigners.has(expectedSignerId)
  ) {
    try {
      const rawPubBytes = hexToBytesChecked(pubHex);
      const jwkX = vm.publicKeyJwk ? String(vm.publicKeyJwk.x || "") : "";
      const expectedX = bytesToBase64UrlClean(rawPubBytes);
      if (!jwkX || jwkX === expectedX) {
        pubKey = await subtle.importKey(
          "raw",
          rawPubBytes,
          { name: "Ed25519" },
          false,
          ["verify"]
        );
        pubKeyValid = true;
      } else {
        errors.push("JWK_RAW_PUBLIC_KEY_MISMATCH");
      }
    } catch {
      errors.push("WEBCRYPTO_ED25519_PUBKEY_IMPORT_FAILED");
    }
  } else {
    errors.push("INVALID_TORSION_OR_REVOKED_PUBLIC_KEY");
  }

  const tierNames = [
    "TIER1_SOURCE_REPO",
    "TIER2_BUILD_ARTIFACT",
    "TIER3_PUBLISHED_PACKAGE",
  ];
  const tierSigResults = {};
  const seenNonces = new Set();
  let nonceUniquenessOk = true;
  let tierDomainCodesOk = true;

  for (let i = 0; i < tierNames.length; i += 1) {
    const tName = tierNames[i];
    const env = doc.signedTierRoots ? doc.signedTierRoots[tName] : null;
    if (!env || typeof env !== "object") {
      tierSigResults[tName] = false;
      errors.push("MISSING_TIER_ROOT_ENVELOPE:" + tName);
      continue;
    }
    if (env.tier !== tName || env.tierCode !== TIER_CODES[tName]) {
      tierDomainCodesOk = false;
      errors.push("TIER_DOMAIN_CODE_MISMATCH:" + tName);
    }
    if (env.signerId !== expectedSignerId || env.chainId !== doc.chainId) {
      tierSigResults[tName] = false;
      errors.push("ENVELOPE_SIGNER_OR_CHAIN_MISMATCH:" + tName);
      continue;
    }
    const nonceKey = String(env.signerId) + "::" + String(env.nonce || "");
    if (!env.nonce || seenNonces.has(nonceKey)) {
      nonceUniquenessOk = false;
      errors.push("DUPLICATE_OR_EMPTY_NONCE:" + tName);
    }
    seenNonces.add(nonceKey);

    let sigOk = false;
    if (pubKeyValid && typeof env.signatureHex === "string" && env.signatureHex.length === 128) {
      try {
        const sigBytes = hexToBytesChecked(env.signatureHex);
        if (isCanonicalEd25519SignatureBytes(sigBytes)) {
          const msgBytes = encodeTierRootEnvelopePayload(env);
          sigOk = await subtle.verify({ name: "Ed25519" }, pubKey, sigBytes, msgBytes);
        }
      } catch {
        sigOk = false;
      }
    }
    tierSigResults[tName] = sigOk;
    if (!sigOk) {
      errors.push("INVALID_TIER_ED25519_SIGNATURE:" + tName);
    }
  }

  let superSigOk = false;
  const sEnv = doc.signedSuperRoot;
  if (sEnv && typeof sEnv === "object") {
    const sNonceKey = String(sEnv.signerId) + "::" + String(sEnv.nonce || "");
    if (!sEnv.nonce || seenNonces.has(sNonceKey)) {
      nonceUniquenessOk = false;
      errors.push("DUPLICATE_OR_EMPTY_SUPER_NONCE");
    }
    seenNonces.add(sNonceKey);
    if (
      pubKeyValid &&
      sEnv.signerId === expectedSignerId &&
      sEnv.chainId === doc.chainId &&
      typeof sEnv.signatureHex === "string" &&
      sEnv.signatureHex.length === 128
    ) {
      try {
        const sigBytes = hexToBytesChecked(sEnv.signatureHex);
        if (isCanonicalEd25519SignatureBytes(sigBytes)) {
          const msgBytes = encodeSuperRootEnvelopePayload(sEnv);
          superSigOk = await subtle.verify({ name: "Ed25519" }, pubKey, sigBytes, msgBytes);
        }
      } catch {
        superSigOk = false;
      }
    }
  }
  if (!superSigOk) {
    errors.push("INVALID_SUPER_ROOT_ED25519_SIGNATURE");
  }
  const ed25519VerifyMs = nowMs() - tSigStart;

  const tHashStart = nowMs();
  const byTier = {
    TIER1_SOURCE_REPO: [],
    TIER2_BUILD_ARTIFACT: [],
    TIER3_PUBLISHED_PACKAGE: [],
  };
  let unknownTierArtifactCount = 0;

  const artifacts = Array.isArray(doc.artifacts) ? doc.artifacts : [];
  for (let i = 0; i < artifacts.length; i += 1) {
    const art = artifacts[i];
    if (art && Object.prototype.hasOwnProperty.call(byTier, art.tier)) {
      byTier[art.tier].push(art);
    } else {
      unknownTierArtifactCount += 1;
      errors.push("UNKNOWN_ARTIFACT_TIER_AT_INDEX:" + String(i));
    }
  }

  let recomputedMetadataMatches = 0;
  let recomputedLeafMatches = 0;
  let validDigestFormatCount = 0;
  const recomputedLeafBytesByTierIndex = {
    TIER1_SOURCE_REPO: new Map(),
    TIER2_BUILD_ARTIFACT: new Map(),
    TIER3_PUBLISHED_PACKAGE: new Map(),
  };
  const recomputedLeafHexByTierIndex = {
    TIER1_SOURCE_REPO: new Map(),
    TIER2_BUILD_ARTIFACT: new Map(),
    TIER3_PUBLISHED_PACKAGE: new Map(),
  };

  for (let tIdx = 0; tIdx < tierNames.length; tIdx += 1) {
    const tName = tierNames[tIdx];
    const list = byTier[tName];
    for (let j = 0; j < list.length; j += 1) {
      const art = list[j];
      try {
        if (
          isValidHex64(art.binarySha256) &&
          isValidHex64(art.metadataSha256) &&
          isValidHex64(art.provenanceSha256) &&
          isValidHex64(art.upstreamLeafHash)
        ) {
          validDigestFormatCount += 1;
        } else {
          errors.push("INVALID_DIGEST_HEX:" + String(art.artifactId));
        }
        const metaHex = await hashCanonicalJsonHexWebCrypto(art.metadata);
        if (constantTimeHexEq(metaHex, String(art.metadataSha256 || "").toLowerCase())) {
          recomputedMetadataMatches += 1;
        } else {
          errors.push("METADATA_HASH_MISMATCH:" + String(art.artifactId));
        }
        const lfBytes = await hashTieredLeafWebCrypto(art);
        const lfHex = bytesToHex(lfBytes);
        recomputedLeafBytesByTierIndex[tName].set(art.leafIndex, lfBytes);
        recomputedLeafHexByTierIndex[tName].set(art.leafIndex, lfHex);
        if (constantTimeHexEq(lfHex, String(art.leafHash || "").toLowerCase())) {
          recomputedLeafMatches += 1;
        } else {
          errors.push("LEAF_HASH_MISMATCH:" + String(art.artifactId));
        }
      } catch (err) {
        errors.push("LEAF_NORMALIZATION_FAILED:" + String(art && art.artifactId) + ":" + err.message);
      }
    }
  }
  const hashRecomputeMs = nowMs() - tHashStart;

  const tMerkleStart = nowMs();
  let validInclusionProofs = 0;
  let totalSerializedProofBytes = 0;
  let totalProofSteps = 0;
  let multiproofsVerified = 0;
  let indexCompletenessOk = unknownTierArtifactCount === 0;
  let platformCountsMatchOk = true;

  for (let tIdx = 0; tIdx < tierNames.length; tIdx += 1) {
    const tName = tierNames[tIdx];
    const env = doc.signedTierRoots ? doc.signedTierRoots[tName] : null;
    const list = byTier[tName];
    if (!env || list.length !== env.leafCount) {
      indexCompletenessOk = false;
      errors.push("TIER_LEAF_COUNT_MISMATCH:" + tName);
      continue;
    }
    const seenIdx = new Set();
    const observedPlatforms = { arxiv: 0, github: 0, gitlab: 0, zenodo: 0 };
    for (let j = 0; j < list.length; j += 1) {
      const art = list[j];
      if (
        !Number.isInteger(art.leafIndex) ||
        art.leafIndex < 0 ||
        art.leafIndex >= env.leafCount ||
        seenIdx.has(art.leafIndex)
      ) {
        indexCompletenessOk = false;
        errors.push("DUPLICATE_OR_OUT_OF_RANGE_LEAF_INDEX:" + String(art.artifactId));
      }
      seenIdx.add(art.leafIndex);
      if (SUPPORTED_PLATFORMS.includes(art.platform)) {
        observedPlatforms[art.platform] += 1;
      }
      const lfBytes = recomputedLeafBytesByTierIndex[tName].get(art.leafIndex);
      const steps = Array.isArray(art.proofPath) ? art.proofPath : [];
      totalProofSteps += steps.length;
      totalSerializedProofBytes += textEncoder.encode(JSON.stringify(steps)).length;
      if (lfBytes) {
        const incOk = await verifyTierInclusionPath(lfBytes, steps, env.merkleRoot);
        if (incOk) {
          validInclusionProofs += 1;
        } else {
          errors.push("INVALID_MERKLE_INCLUSION_PATH:" + String(art.artifactId));
        }
      }
    }
    for (let pIdx = 0; pIdx < SUPPORTED_PLATFORMS.length; pIdx += 1) {
      const p = SUPPORTED_PLATFORMS[pIdx];
      if (!env.platformCounts || observedPlatforms[p] !== env.platformCounts[p]) {
        platformCountsMatchOk = false;
        errors.push("PLATFORM_COUNT_MISMATCH:" + tName + ":" + p);
      }
    }

    const mp = doc.multiproofs ? doc.multiproofs[tName] : null;
    if (mp) {
      const orderedDigests = (mp.indices || []).map((idx) =>
        recomputedLeafBytesByTierIndex[tName].get(idx)
      );
      if (orderedDigests.every(Boolean)) {
        const mpOk = await verifyTierMultiproofDigests(orderedDigests, mp, env.merkleRoot);
        if (mpOk) {
          multiproofsVerified += 1;
        } else {
          errors.push("INVALID_TIER_MULTIPROOF:" + tName);
        }
      } else {
        errors.push("MULTIPROOF_MISSING_LEAF_DIGEST:" + tName);
      }
    } else {
      errors.push("MISSING_TIER_MULTIPROOF:" + tName);
    }
  }

  let superRootRecomputeOk = false;
  if (
    sEnv &&
    doc.signedTierRoots &&
    doc.signedTierRoots.TIER1_SOURCE_REPO &&
    doc.signedTierRoots.TIER2_BUILD_ARTIFACT &&
    doc.signedTierRoots.TIER3_PUBLISHED_PACKAGE
  ) {
    const r1 = doc.signedTierRoots.TIER1_SOURCE_REPO.merkleRoot;
    const r2 = doc.signedTierRoots.TIER2_BUILD_ARTIFACT.merkleRoot;
    const r3 = doc.signedTierRoots.TIER3_PUBLISHED_PACKAGE.merkleRoot;
    try {
      const recomputedSuper = await computeTieredSuperRootWebCrypto(r1, r2, r3);
      const totalExpected =
        doc.signedTierRoots.TIER1_SOURCE_REPO.leafCount +
        doc.signedTierRoots.TIER2_BUILD_ARTIFACT.leafCount +
        doc.signedTierRoots.TIER3_PUBLISHED_PACKAGE.leafCount;
      superRootRecomputeOk =
        constantTimeHexEq(recomputedSuper, String(sEnv.superRoot || "").toLowerCase()) &&
        constantTimeHexEq(r1, String(sEnv.tier1Root || "").toLowerCase()) &&
        constantTimeHexEq(r2, String(sEnv.tier2Root || "").toLowerCase()) &&
        constantTimeHexEq(r3, String(sEnv.tier3Root || "").toLowerCase()) &&
        sEnv.totalLeaves === totalExpected &&
        artifacts.length === totalExpected;
    } catch {
      superRootRecomputeOk = false;
    }
  }
  if (!superRootRecomputeOk) {
    errors.push("SUPER_ROOT_BINDING_MISMATCH");
  }
  const merkleVerifyMs = nowMs() - tMerkleStart;

  const tPropStart = nowMs();

  let lineageLinksVerified = 0;
  let lineageOk = true;
  const t1Count = byTier.TIER1_SOURCE_REPO.length;
  const t2ByIdx = new Map(byTier.TIER2_BUILD_ARTIFACT.map((a) => [a.leafIndex, a]));
  const t3ByIdx = new Map(byTier.TIER3_PUBLISHED_PACKAGE.map((a) => [a.leafIndex, a]));
  const t1ByIdx = new Map(byTier.TIER1_SOURCE_REPO.map((a) => [a.leafIndex, a]));

  for (let idx = 0; idx < t1Count; idx += 1) {
    const a1 = t1ByIdx.get(idx);
    const a2 = t2ByIdx.get(idx);
    const a3 = t3ByIdx.get(idx);
    const h1 = recomputedLeafHexByTierIndex.TIER1_SOURCE_REPO.get(idx);
    const h2 = recomputedLeafHexByTierIndex.TIER2_BUILD_ARTIFACT.get(idx);
    if (!a1 || !a2 || !a3 || !h1 || !h2) {
      lineageOk = false;
      errors.push("MISSING_LINEAGE_TRIPLE_AT_INDEX:" + String(idx));
      continue;
    }
    const g1Ok = a1.upstreamLeafHash === GENESIS_UPSTREAM_HEX;
    const g2Ok =
      constantTimeHexEq(a2.upstreamLeafHash, h1) && a2.platform === a1.platform;
    const g3Ok =
      constantTimeHexEq(a3.upstreamLeafHash, h2) && a3.platform === a2.platform;
    if (g1Ok && g2Ok && g3Ok) {
      lineageLinksVerified += 1;
    } else {
      lineageOk = false;
      errors.push("BROKEN_CROSS_TIER_LINEAGE_AT_INDEX:" + String(idx));
    }
  }

  const envSets = {
    TIER1_SOURCE_REPO: new Set(),
    TIER2_BUILD_ARTIFACT: new Set(),
    TIER3_PUBLISHED_PACKAGE: new Set(),
  };
  let hermeticEnvExactMatchOk = true;
  for (let tIdx = 0; tIdx < tierNames.length; tIdx += 1) {
    const tName = tierNames[tIdx];
    const list = byTier[tName];
    for (let j = 0; j < list.length; j += 1) {
      const art = list[j];
      envSets[tName].add(art.envId);
      try {
        const expectedEnv = resolveHermeticEnvId(tName, art.platform);
        if (art.envId !== expectedEnv) {
          hermeticEnvExactMatchOk = false;
          errors.push("HERMETIC_ENVID_POLICY_MISMATCH:" + String(art.artifactId));
        }
      } catch {
        hermeticEnvExactMatchOk = false;
      }
    }
  }

  let disjointTierEnvsOk = true;
  for (const e1 of envSets.TIER1_SOURCE_REPO) {
    if (envSets.TIER2_BUILD_ARTIFACT.has(e1) || envSets.TIER3_PUBLISHED_PACKAGE.has(e1)) {
      disjointTierEnvsOk = false;
      errors.push("CROSS_TIER_ENVID_COLLISION:" + String(e1));
    }
  }
  for (const e2 of envSets.TIER2_BUILD_ARTIFACT) {
    if (envSets.TIER3_PUBLISHED_PACKAGE.has(e2)) {
      disjointTierEnvsOk = false;
      errors.push("CROSS_TIER_ENVID_COLLISION:" + String(e2));
    }
  }

  const allTierSigsOk =
    Boolean(tierSigResults.TIER1_SOURCE_REPO) &&
    Boolean(tierSigResults.TIER2_BUILD_ARTIFACT) &&
    Boolean(tierSigResults.TIER3_PUBLISHED_PACKAGE) &&
    superSigOk;

  const transparencyOk =
    ctxOk &&
    indexCompletenessOk &&
    validInclusionProofs === artifacts.length &&
    multiproofsVerified === 3 &&
    superRootRecomputeOk;

  const validityOk =
    pubKeyValid &&
    allTierSigsOk &&
    validDigestFormatCount === artifacts.length &&
    recomputedMetadataMatches === artifacts.length &&
    recomputedLeafMatches === artifacts.length &&
    platformCountsMatchOk &&
    lineageOk &&
    lineageLinksVerified === t1Count;

  const separationOk =
    tierDomainCodesOk &&
    hermeticEnvExactMatchOk &&
    disjointTierEnvsOk &&
    nonceUniquenessOk &&
    seenNonces.size === 4;

  const vaiegPropertyCheckMs = nowMs() - tPropStart;
  const totalVerifyMs = nowMs() - tStart;
  const overallOk = transparencyOk && validityOk && separationOk && errors.length === 0;

  return {
    errors,
    latencyMs: {
      ed25519VerifyMs: Number(ed25519VerifyMs.toFixed(4)),
      hashRecomputeMs: Number(hashRecomputeMs.toFixed(4)),
      merkleVerifyMs: Number(merkleVerifyMs.toFixed(4)),
      totalVerifyMs: Number(totalVerifyMs.toFixed(4)),
      vaiegPropertyCheckMs: Number(vaiegPropertyCheckMs.toFixed(4)),
    },
    ok: overallOk,
    proofStats: {
      avgInclusionProofSerializedBytes:
        artifacts.length > 0
          ? Number((totalSerializedProofBytes / artifacts.length).toFixed(2))
          : 0,
      avgRawBinaryProofBytes:
        artifacts.length > 0 ? Number(((totalProofSteps * 33) / artifacts.length).toFixed(2)) : 0,
      jsonLdBytes: textEncoder.encode(JSON.stringify(doc)).length,
      multiproofsVerified,
      totalArtifactsChecked: artifacts.length,
      totalProofSteps,
      totalRawProofBytes: totalProofSteps * 33,
      totalSerializedProofBytes,
      validInclusionProofs,
    },
    signatures: {
      superRoot: superSigOk,
      tier1SourceRepo: Boolean(tierSigResults.TIER1_SOURCE_REPO),
      tier2BuildArtifact: Boolean(tierSigResults.TIER2_BUILD_ARTIFACT),
      tier3PublishedPackage: Boolean(tierSigResults.TIER3_PUBLISHED_PACKAGE),
    },
    vaiegProperties: {
      separation: {
        checks: {
          antiReplayDistinctNonces: nonceUniquenessOk && seenNonces.size === 4,
          disjointCrossTierEnvSets: disjointTierEnvsOk,
          hermeticEnvPolicyMatch: hermeticEnvExactMatchOk,
          tierDomainByteIsolation: tierDomainCodesOk,
        },
        ok: separationOk,
      },
      transparency: {
        checks: {
          completeIndexCoverageNoShadow: indexCompletenessOk,
          jsonLdContextValid: ctxOk,
          multiproofsVerifiedAllTiers: multiproofsVerified === 3,
          rfc9162InclusionAllLeaves: validInclusionProofs === artifacts.length,
          superRootBindsAllThreeTiers: superRootRecomputeOk,
        },
        ok: transparencyOk,
      },
      validity: {
        checks: {
          canonicalMetadataHashesMatch: recomputedMetadataMatches === artifacts.length,
          canonicalTierLeafHashesMatch: recomputedLeafMatches === artifacts.length,
          crossTierLineageIntact: lineageOk && lineageLinksVerified === t1Count,
          ed25519SignaturesValidAllRoots: allTierSigsOk,
          nonTorsionTrustedKey: pubKeyValid,
          platformCountsConsistent: platformCountsMatchOk,
        },
        ok: validityOk,
      },
    },
  };
}

function flipHexFirstByte(hexStr) {
  const b0 = parseInt(hexStr.slice(0, 2), 16) ^ 0xff;
  return b0.toString(16).padStart(2, "0") + hexStr.slice(2);
}

export async function runAdversarialTamperSuite(validDoc) {
  const cases = [
    {
      attackId: "ATK-01-BINARY-SHA256-TAMPER",
      expectedViolatedProperty: "validity",
      mutate(clone) {
        clone.artifacts[0].binarySha256 = flipHexFirstByte(clone.artifacts[0].binarySha256);
      },
    },
    {
      attackId: "ATK-02-METADATA-DRIFT",
      expectedViolatedProperty: "validity",
      mutate(clone) {
        clone.artifacts[5].metadata = { ...clone.artifacts[5].metadata, tamperedField: "evil" };
      },
    },
    {
      attackId: "ATK-03-FORGED-ED25519-TIER2-SIG",
      expectedViolatedProperty: "validity",
      mutate(clone) {
        clone.signedTierRoots.TIER2_BUILD_ARTIFACT.signatureHex = flipHexFirstByte(
          clone.signedTierRoots.TIER2_BUILD_ARTIFACT.signatureHex
        );
      },
    },
    {
      attackId: "ATK-04-MERKLE-PROOF-CORRUPTION",
      expectedViolatedProperty: "transparency",
      mutate(clone) {
        clone.artifacts[12].proofPath[0].hashHex = flipHexFirstByte(
          clone.artifacts[12].proofPath[0].hashHex
        );
      },
    },
    {
      attackId: "ATK-05-UNLOGGED-SHADOW-ARTIFACT",
      expectedViolatedProperty: "transparency",
      mutate(clone) {
        const extra = JSON.parse(JSON.stringify(clone.artifacts[0]));
        extra.leafIndex = 999;
        extra.artifactId = "shadow-injected";
        clone.artifacts.push(extra);
      },
    },
    {
      attackId: "ATK-06-BROKEN-T1-T2-LINEAGE",
      expectedViolatedProperty: "validity",
      mutate(clone) {
        const t2First = clone.artifacts.find((a) => a.tier === "TIER2_BUILD_ARTIFACT");
        t2First.upstreamLeafHash = "aa".repeat(32);
      },
    },
    {
      attackId: "ATK-07-CROSS-TIER-DOMAIN-CODE-CONFUSION",
      expectedViolatedProperty: "separation",
      mutate(clone) {
        clone.signedTierRoots.TIER1_SOURCE_REPO.tierCode = 0x43;
      },
    },
    {
      attackId: "ATK-08-HERMETIC-ENVID-ESCAPE",
      expectedViolatedProperty: "separation",
      mutate(clone) {
        clone.artifacts[0].envId = 201;
      },
    },
  ];

  const results = [];
  let blockedCount = 0;
  for (let i = 0; i < cases.length; i += 1) {
    const c = cases[i];
    const mutated = JSON.parse(JSON.stringify(validDoc));
    c.mutate(mutated);
    const res = await verifyTieredJsonLdDocument(mutated);
    const propFailed = !res.vaiegProperties[c.expectedViolatedProperty].ok;
    const rejected = res.ok === false && propFailed;
    if (rejected) {
      blockedCount += 1;
    }
    results.push({
      attackId: c.attackId,
      errors: res.errors.slice(0, 3),
      expectedViolatedProperty: c.expectedViolatedProperty,
      propertyFlaggedFalse: propFailed,
      rejected,
      verifyMs: res.latencyMs.totalVerifyMs,
    });
  }

  return {
    allAttacksBlocked: blockedCount === cases.length,
    blockedCount,
    results,
    totalAttacks: cases.length,
  };
}
