// SPDX-License-Identifier: MIT
// VAIEG Tiered Multi-Forge Merkle Tree, WebCrypto Ed25519 Root Signer & JSON-LD 1.1 Publisher
// Package: HIBRIT-KESIF-202612051636-0CC075 | Topic: KONU-4-ONCU-ARGE-VITRIN
// Zero external dependencies; universal W3C / Node WebCrypto API (crypto.subtle)

import {
  bytesToHex,
  canonicalizeJcs,
  hashNodeWebCrypto,
  hexToBytesChecked,
  isValidHex64,
  rfc9162SplitPoint,
} from "./vaieg_merkle_guard.mjs";

const subtle =
  globalThis.crypto && globalThis.crypto.subtle
    ? globalThis.crypto.subtle
    : (await import("node:crypto")).webcrypto.subtle;
const textEncoder = new TextEncoder();

export const TIER_CODES = Object.freeze({
  TIER1_SOURCE_REPO: 0x41,
  TIER2_BUILD_ARTIFACT: 0x42,
  TIER3_PUBLISHED_PACKAGE: 0x43,
});

export const SUPPORTED_PLATFORMS = Object.freeze([
  "github",
  "gitlab",
  "zenodo",
  "arxiv",
]);

export const FORGE_TIER_ENV_IDS = Object.freeze({
  TIER1_SOURCE_REPO: Object.freeze({ github: 101, gitlab: 102, zenodo: 103, arxiv: 104 }),
  TIER2_BUILD_ARTIFACT: Object.freeze({ github: 201, gitlab: 202, zenodo: 203, arxiv: 204 }),
  TIER3_PUBLISHED_PACKAGE: Object.freeze({ github: 301, gitlab: 302, zenodo: 303, arxiv: 304 }),
});

export const GENESIS_UPSTREAM_HEX = "0".repeat(64);
export const TIER_ENVELOPE_DOMAIN_PREFIX = "VAIEG-TIERED-MERKLE-JSONLD-V1\x00";
export const SUPER_ENVELOPE_DOMAIN_PREFIX = "VAIEG-SUPER-MERKLE-JSONLD-V1\x00";

export const VAIEG_JSONLD_CONTEXT = Object.freeze({
  "@version": 1.1,
  prov: "http://www.w3.org/ns/prov#",
  sec: "https://w3id.org/security/data-integrity/v2#",
  spdx: "https://spdx.org/rdf/3.0.1/terms/Core/",
  slsa: "https://slsa.dev/provenance/v1#",
  xsd: "http://www.w3.org/2001/XMLSchema#",
  vaieg: "https://alplab.dev/ns/vaieg-tiered-merkle/v1#",
  chainId: "vaieg:chainId",
  createdAt: { "@id": "prov:generatedAtTime", "@type": "xsd:dateTime" },
  verificationMethod: "sec:verificationMethod",
  publicKeyHex: "vaieg:publicKeyHex",
  publicKeyJwk: "sec:publicKeyJwk",
  signedTierRoots: "vaieg:signedTierRoots",
  signedSuperRoot: "vaieg:signedSuperRoot",
  artifacts: "vaieg:artifacts",
  multiproofs: "vaieg:multiproofs",
  quantitativeAssessment: "vaieg:quantitativeAssessment",
  artifactId: "vaieg:artifactId",
  tier: "vaieg:tier",
  platform: "vaieg:platform",
  uri: { "@id": "prov:atLocation", "@type": "@id" },
  provenanceUri: { "@id": "slsa:provenanceUri", "@type": "@id" },
  binarySha256: "spdx:sha256",
  binarySize: "vaieg:binarySize",
  metadata: "vaieg:metadata",
  metadataSha256: "vaieg:metadataSha256",
  provenanceSha256: "vaieg:provenanceSha256",
  upstreamLeafHash: "vaieg:upstreamLeafHash",
  envId: "vaieg:envId",
  validTime: "vaieg:validTime",
  leafIndex: "vaieg:leafIndex",
  leafHash: "vaieg:leafHash",
  proofPath: "vaieg:proofPath",
});

function nowMs() {
  if (globalThis.performance && typeof globalThis.performance.now === "function") {
    return globalThis.performance.now();
  }
  return Date.now();
}

export async function sha256BytesWebCrypto(bytes) {
  const input = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const digest = await subtle.digest("SHA-256", input);
  return new Uint8Array(digest);
}

export async function sha256HexWebCrypto(bytes) {
  const d = await sha256BytesWebCrypto(bytes);
  return bytesToHex(d);
}

export async function hashCanonicalJsonHexWebCrypto(value) {
  const jcs = canonicalizeJcs(value);
  return sha256HexWebCrypto(textEncoder.encode(jcs));
}

export function resolveHermeticEnvId(tier, platform) {
  if (!Object.prototype.hasOwnProperty.call(FORGE_TIER_ENV_IDS, tier)) {
    throw new Error("Unknown tier for envId: " + String(tier));
  }
  const table = FORGE_TIER_ENV_IDS[tier];
  const p = String(platform || "").toLowerCase();
  if (!Object.prototype.hasOwnProperty.call(table, p)) {
    throw new Error("Unsupported platform for envId: " + p);
  }
  return table[p];
}

export function normalizeTieredArtifactLeaf(record) {
  if (!record || typeof record !== "object") {
    throw new Error("Tiered artifact leaf must be an object");
  }
  const tier = String(record.tier || "");
  if (!Object.prototype.hasOwnProperty.call(TIER_CODES, tier)) {
    throw new Error("Invalid supply-chain tier: " + tier);
  }
  const platform = String(record.platform || "").toLowerCase();
  if (!SUPPORTED_PLATFORMS.includes(platform)) {
    throw new Error("Unsupported artifact platform: " + platform);
  }
  const artifactId = String(record.artifactId || "");
  if (!artifactId) {
    throw new Error("Tiered artifact leaf requires non-empty artifactId");
  }
  const uri = String(record.uri || "");
  const provenanceUri = String(record.provenanceUri || "");
  if (!uri || !provenanceUri) {
    throw new Error("Tiered artifact leaf requires non-empty uri and provenanceUri");
  }
  const binarySha256 = String(record.binarySha256 || "").toLowerCase();
  const metadataSha256 = String(record.metadataSha256 || "").toLowerCase();
  const provenanceSha256 = String(record.provenanceSha256 || "").toLowerCase();
  const upstreamLeafHash = String(
    record.upstreamLeafHash === undefined ? GENESIS_UPSTREAM_HEX : record.upstreamLeafHash
  ).toLowerCase();

  if (
    !isValidHex64(binarySha256) ||
    !isValidHex64(metadataSha256) ||
    !isValidHex64(provenanceSha256) ||
    !isValidHex64(upstreamLeafHash)
  ) {
    throw new Error("All digest fields in tiered artifact leaf must be 64-char hex SHA-256");
  }
  if (tier === "TIER1_SOURCE_REPO" && upstreamLeafHash !== GENESIS_UPSTREAM_HEX) {
    throw new Error("TIER1_SOURCE_REPO leaf must carry genesis zero upstreamLeafHash");
  }
  if (tier !== "TIER1_SOURCE_REPO" && upstreamLeafHash === GENESIS_UPSTREAM_HEX) {
    throw new Error(tier + " leaf requires non-zero upstreamLeafHash");
  }
  if (!Number.isInteger(record.binarySize) || record.binarySize < 0) {
    throw new Error("binarySize must be a non-negative integer");
  }
  if (!Number.isInteger(record.envId) || record.envId <= 0) {
    throw new Error("envId must be a positive integer");
  }
  const validTime = String(record.validTime || "");
  if (!validTime) {
    throw new Error("validTime ISO timestamp is required");
  }
  return {
    artifactId,
    binarySha256,
    binarySize: record.binarySize,
    envId: record.envId,
    metadataSha256,
    platform,
    provenanceSha256,
    provenanceUri,
    tier,
    upstreamLeafHash,
    uri,
    validTime,
  };
}

export async function hashTieredLeafWebCrypto(record) {
  const norm = normalizeTieredArtifactLeaf(record);
  const jcsBytes = textEncoder.encode(canonicalizeJcs(norm));
  const buf = new Uint8Array(2 + jcsBytes.length);
  buf[0] = 0x00;
  buf[1] = TIER_CODES[norm.tier];
  buf.set(jcsBytes, 2);
  const digest = await subtle.digest("SHA-256", buf);
  return new Uint8Array(digest);
}

export async function hashSuperNodeWebCrypto(leftBytes, rightBytes) {
  const buf = new Uint8Array(65);
  buf[0] = 0x02;
  buf.set(leftBytes, 1);
  buf.set(rightBytes, 33);
  const digest = await subtle.digest("SHA-256", buf);
  return new Uint8Array(digest);
}

export async function computeTieredSuperRootWebCrypto(tier1RootHex, tier2RootHex, tier3RootHex) {
  if (!isValidHex64(tier1RootHex) || !isValidHex64(tier2RootHex) || !isValidHex64(tier3RootHex)) {
    throw new Error("computeTieredSuperRootWebCrypto requires three 64-char hex tier roots");
  }
  const r1 = hexToBytesChecked(tier1RootHex.toLowerCase());
  const r2 = hexToBytesChecked(tier2RootHex.toLowerCase());
  const r3 = hexToBytesChecked(tier3RootHex.toLowerCase());
  const inner = await hashSuperNodeWebCrypto(r1, r2);
  const superBytes = await hashSuperNodeWebCrypto(inner, r3);
  return bytesToHex(superBytes);
}

export async function buildSingleTierMerkleTree(tierName, rawRecords) {
  if (!Object.prototype.hasOwnProperty.call(TIER_CODES, tierName)) {
    throw new Error("Unknown tierName: " + String(tierName));
  }
  if (!Array.isArray(rawRecords) || rawRecords.length === 0) {
    throw new Error("Tier " + tierName + " requires at least 1 artifact record");
  }
  const normalized = rawRecords.map((r) => {
    if (r.tier !== tierName) {
      throw new Error("Record tier mismatch inside " + tierName + ": got " + String(r.tier));
    }
    return normalizeTieredArtifactLeaf(r);
  });

  const platformCounts = { arxiv: 0, github: 0, gitlab: 0, zenodo: 0 };
  for (let i = 0; i < normalized.length; i += 1) {
    platformCounts[normalized[i].platform] += 1;
  }

  const leafHashes = await Promise.all(normalized.map((lf) => hashTieredLeafWebCrypto(lf)));
  const leafHashesHex = leafHashes.map((b) => bytesToHex(b));
  const nodeCache = new Map();

  async function buildRange(lo, hi) {
    const key = String(lo) + ":" + String(hi);
    if (nodeCache.has(key)) {
      return nodeCache.get(key);
    }
    const len = hi - lo;
    let digest;
    if (len === 1) {
      digest = leafHashes[lo];
    } else {
      const k = rfc9162SplitPoint(len);
      const mid = lo + k;
      const [leftHash, rightHash] = await Promise.all([
        buildRange(lo, mid),
        buildRange(mid, hi),
      ]);
      digest = await hashNodeWebCrypto(leftHash, rightHash);
    }
    nodeCache.set(key, digest);
    return digest;
  }

  const rootBytes = await buildRange(0, normalized.length);
  return {
    leafCount: normalized.length,
    leafHashes,
    leafHashesHex,
    leaves: normalized,
    nodeCache,
    platformCounts,
    rootBytes,
    rootHex: bytesToHex(rootBytes),
    tier: tierName,
  };
}

export function proveTierInclusion(tree, leafIndex) {
  if (!Number.isInteger(leafIndex) || leafIndex < 0 || leafIndex >= tree.leafCount) {
    throw new Error("leafIndex out of range: " + String(leafIndex));
  }
  const stepsTopDown = [];
  let lo = 0;
  let hi = tree.leafCount;
  while (hi - lo > 1) {
    const k = rfc9162SplitPoint(hi - lo);
    const mid = lo + k;
    if (leafIndex < mid) {
      const sib = tree.nodeCache.get(String(mid) + ":" + String(hi));
      stepsTopDown.push({ side: "right", hashHex: bytesToHex(sib) });
      hi = mid;
    } else {
      const sib = tree.nodeCache.get(String(lo) + ":" + String(mid));
      stepsTopDown.push({ side: "left", hashHex: bytesToHex(sib) });
      lo = mid;
    }
  }
  return stepsTopDown.reverse();
}

export function proveTierMultiproof(tree, indices) {
  const sortedUnique = Array.from(new Set(indices)).sort((a, b) => a - b);
  if (sortedUnique.length === 0) {
    throw new Error("proveTierMultiproof requires at least 1 leaf index");
  }
  for (let i = 0; i < sortedUnique.length; i += 1) {
    if (!Number.isInteger(sortedUnique[i]) || sortedUnique[i] < 0 || sortedUnique[i] >= tree.leafCount) {
      throw new Error("Multiproof index out of range");
    }
  }
  const siblingHashesHex = [];
  function collect(lo, hi, qs) {
    if (qs.length === 0) {
      const h = tree.nodeCache.get(String(lo) + ":" + String(hi));
      siblingHashesHex.push(bytesToHex(h));
      return;
    }
    if (hi - lo === 1) {
      return;
    }
    const k = rfc9162SplitPoint(hi - lo);
    const mid = lo + k;
    const leftQ = [];
    const rightQ = [];
    for (let i = 0; i < qs.length; i += 1) {
      if (qs[i] < mid) leftQ.push(qs[i]);
      else rightQ.push(qs[i]);
    }
    collect(lo, mid, leftQ);
    collect(mid, hi, rightQ);
  }
  collect(0, tree.leafCount, sortedUnique);
  return {
    indices: sortedUnique,
    leafCount: tree.leafCount,
    siblingHashesHex,
    tier: tree.tier,
  };
}

export async function generateEdgeGuardKeyPair() {
  return subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
}

export async function exportEdgeGuardPublicMaterial(publicKey, keyId) {
  const [rawBuf, jwk] = await Promise.all([
    subtle.exportKey("raw", publicKey),
    subtle.exportKey("jwk", publicKey),
  ]);
  return {
    id: String(keyId),
    type: "Ed25519VerificationKey2020",
    publicKeyHex: bytesToHex(new Uint8Array(rawBuf)),
    publicKeyJwk: {
      crv: jwk.crv,
      kty: jwk.kty,
      x: jwk.x,
    },
  };
}

export function encodeTierRootEnvelopePayload(fields) {
  const canonical = canonicalizeJcs({
    chainId: String(fields.chainId),
    epoch: Number(fields.epoch),
    leafCount: Number(fields.leafCount),
    merkleRoot: String(fields.merkleRoot).toLowerCase(),
    nonce: String(fields.nonce),
    platformCounts: {
      arxiv: Number(fields.platformCounts.arxiv),
      github: Number(fields.platformCounts.github),
      gitlab: Number(fields.platformCounts.gitlab),
      zenodo: Number(fields.platformCounts.zenodo),
    },
    signerId: String(fields.signerId),
    tier: String(fields.tier),
    tierCode: Number(TIER_CODES[fields.tier]),
  });
  return textEncoder.encode(TIER_ENVELOPE_DOMAIN_PREFIX + canonical);
}

export function encodeSuperRootEnvelopePayload(fields) {
  const canonical = canonicalizeJcs({
    chainId: String(fields.chainId),
    epoch: Number(fields.epoch),
    nonce: String(fields.nonce),
    signerId: String(fields.signerId),
    superRoot: String(fields.superRoot).toLowerCase(),
    tier1Root: String(fields.tier1Root).toLowerCase(),
    tier2Root: String(fields.tier2Root).toLowerCase(),
    tier3Root: String(fields.tier3Root).toLowerCase(),
    totalLeaves: Number(fields.totalLeaves),
  });
  return textEncoder.encode(SUPER_ENVELOPE_DOMAIN_PREFIX + canonical);
}

export async function signTierRootWebCrypto(privateKey, fields) {
  const t0 = nowMs();
  const payloadBytes = encodeTierRootEnvelopePayload(fields);
  const sigBuf = await subtle.sign({ name: "Ed25519" }, privateKey, payloadBytes);
  const signLatencyMs = nowMs() - t0;
  return {
    envelope: {
      "@type": "vaieg:SignedTierRootEnvelope",
      chainId: String(fields.chainId),
      epoch: Number(fields.epoch),
      leafCount: Number(fields.leafCount),
      merkleRoot: String(fields.merkleRoot).toLowerCase(),
      nonce: String(fields.nonce),
      platformCounts: {
        arxiv: Number(fields.platformCounts.arxiv),
        github: Number(fields.platformCounts.github),
        gitlab: Number(fields.platformCounts.gitlab),
        zenodo: Number(fields.platformCounts.zenodo),
      },
      signatureHex: bytesToHex(new Uint8Array(sigBuf)),
      signerId: String(fields.signerId),
      tier: String(fields.tier),
      tierCode: Number(TIER_CODES[fields.tier]),
    },
    signLatencyMs,
  };
}

export async function signSuperRootWebCrypto(privateKey, fields) {
  const t0 = nowMs();
  const payloadBytes = encodeSuperRootEnvelopePayload(fields);
  const sigBuf = await subtle.sign({ name: "Ed25519" }, privateKey, payloadBytes);
  const signLatencyMs = nowMs() - t0;
  return {
    envelope: {
      "@type": "vaieg:SignedSuperRootEnvelope",
      chainId: String(fields.chainId),
      epoch: Number(fields.epoch),
      nonce: String(fields.nonce),
      signatureHex: bytesToHex(new Uint8Array(sigBuf)),
      signerId: String(fields.signerId),
      superRoot: String(fields.superRoot).toLowerCase(),
      tier1Root: String(fields.tier1Root).toLowerCase(),
      tier2Root: String(fields.tier2Root).toLowerCase(),
      tier3Root: String(fields.tier3Root).toLowerCase(),
      totalLeaves: Number(fields.totalLeaves),
    },
    signLatencyMs,
  };
}

function pickRepresentativeForgeIndices(leaves) {
  const seen = new Set();
  const indices = [];
  for (let i = 0; i < leaves.length; i += 1) {
    const p = leaves[i].platform;
    if (!seen.has(p)) {
      seen.add(p);
      indices.push(i);
    }
  }
  return indices.sort((a, b) => a - b);
}

export async function buildAndPublishTieredJsonLd({
  chainId,
  createdAtIso,
  epoch,
  harvestTelemetry = null,
  keyPair = null,
  signerId = "did:web:alplab.dev#vaieg-edge-guard-ed25519-v2",
  tier1SourceEntries,
  tier2BuildEntries,
  tier3PackageEntries,
}) {
  if (
    !Array.isArray(tier1SourceEntries) ||
    !Array.isArray(tier2BuildEntries) ||
    !Array.isArray(tier3PackageEntries) ||
    tier1SourceEntries.length === 0 ||
    tier1SourceEntries.length !== tier2BuildEntries.length ||
    tier2BuildEntries.length !== tier3PackageEntries.length
  ) {
    throw new Error("Tier 1, Tier 2, and Tier 3 entry arrays must be non-empty and equal length");
  }

  const activeKeyPair = keyPair || (await generateEdgeGuardKeyPair());
  const verificationMethod = await exportEdgeGuardPublicMaterial(activeKeyPair.publicKey, signerId);

  const tBuildStart = nowMs();

  // Step 1: Normalize & build Tier 1 (source repos)
  const t1Prepared = [];
  for (let i = 0; i < tier1SourceEntries.length; i += 1) {
    const item = tier1SourceEntries[i];
    const metadataSha256 = await hashCanonicalJsonHexWebCrypto(item.metadata);
    t1Prepared.push({
      ...item,
      envId: item.envId || resolveHermeticEnvId("TIER1_SOURCE_REPO", item.platform),
      metadataSha256,
      tier: "TIER1_SOURCE_REPO",
      upstreamLeafHash: GENESIS_UPSTREAM_HEX,
    });
  }
  const tree1 = await buildSingleTierMerkleTree("TIER1_SOURCE_REPO", t1Prepared);

  // Step 2: Bind Tier 2 (build artifacts) to Tier 1 leaf hashes
  const t2Prepared = [];
  for (let i = 0; i < tier2BuildEntries.length; i += 1) {
    const item = tier2BuildEntries[i];
    const metadataSha256 = await hashCanonicalJsonHexWebCrypto(item.metadata);
    t2Prepared.push({
      ...item,
      envId: item.envId || resolveHermeticEnvId("TIER2_BUILD_ARTIFACT", item.platform),
      metadataSha256,
      tier: "TIER2_BUILD_ARTIFACT",
      upstreamLeafHash: tree1.leafHashesHex[i],
    });
  }
  const tree2 = await buildSingleTierMerkleTree("TIER2_BUILD_ARTIFACT", t2Prepared);

  // Step 3: Bind Tier 3 (published packages) to Tier 2 leaf hashes
  const t3Prepared = [];
  for (let i = 0; i < tier3PackageEntries.length; i += 1) {
    const item = tier3PackageEntries[i];
    const metadataSha256 = await hashCanonicalJsonHexWebCrypto(item.metadata);
    t3Prepared.push({
      ...item,
      envId: item.envId || resolveHermeticEnvId("TIER3_PUBLISHED_PACKAGE", item.platform),
      metadataSha256,
      tier: "TIER3_PUBLISHED_PACKAGE",
      upstreamLeafHash: tree2.leafHashesHex[i],
    });
  }
  const tree3 = await buildSingleTierMerkleTree("TIER3_PUBLISHED_PACKAGE", t3Prepared);

  const superRootHex = await computeTieredSuperRootWebCrypto(
    tree1.rootHex,
    tree2.rootHex,
    tree3.rootHex
  );
  const merkleBuildMs = nowMs() - tBuildStart;

  // Step 4: Sign all 3 tier roots + super-root with Ed25519 Edge Guard via WebCrypto
  const sig1 = await signTierRootWebCrypto(activeKeyPair.privateKey, {
    chainId,
    epoch,
    leafCount: tree1.leafCount,
    merkleRoot: tree1.rootHex,
    nonce: String(chainId) + ":tier1:e" + String(epoch),
    platformCounts: tree1.platformCounts,
    signerId,
    tier: "TIER1_SOURCE_REPO",
  });
  const sig2 = await signTierRootWebCrypto(activeKeyPair.privateKey, {
    chainId,
    epoch,
    leafCount: tree2.leafCount,
    merkleRoot: tree2.rootHex,
    nonce: String(chainId) + ":tier2:e" + String(epoch),
    platformCounts: tree2.platformCounts,
    signerId,
    tier: "TIER2_BUILD_ARTIFACT",
  });
  const sig3 = await signTierRootWebCrypto(activeKeyPair.privateKey, {
    chainId,
    epoch,
    leafCount: tree3.leafCount,
    merkleRoot: tree3.rootHex,
    nonce: String(chainId) + ":tier3:e" + String(epoch),
    platformCounts: tree3.platformCounts,
    signerId,
    tier: "TIER3_PUBLISHED_PACKAGE",
  });
  const sigSuper = await signSuperRootWebCrypto(activeKeyPair.privateKey, {
    chainId,
    epoch,
    nonce: String(chainId) + ":super:e" + String(epoch),
    signerId,
    superRoot: superRootHex,
    tier1Root: tree1.rootHex,
    tier2Root: tree2.rootHex,
    tier3Root: tree3.rootHex,
    totalLeaves: tree1.leafCount + tree2.leafCount + tree3.leafCount,
  });

  // Step 5: Assemble JSON-LD artifact entries + inclusion proof paths + 4-forge multiproofs
  const artifactsJsonLd = [];
  let totalProofSteps = 0;
  let totalSerializedProofBytes = 0;

  const tiersWithMeta = [
    { raw: t1Prepared, tree: tree1 },
    { raw: t2Prepared, tree: tree2 },
    { raw: t3Prepared, tree: tree3 },
  ];

  const multiproofsJsonLd = {};
  for (let tIdx = 0; tIdx < tiersWithMeta.length; tIdx += 1) {
    const { raw, tree } = tiersWithMeta[tIdx];
    const repIndices = pickRepresentativeForgeIndices(tree.leaves);
    const mp = proveTierMultiproof(tree, repIndices);
    const singleSum = repIndices.reduce(
      (acc, li) => acc + proveTierInclusion(tree, li).length,
      0
    );
    multiproofsJsonLd[tree.tier] = {
      "@type": "vaieg:TierMultiproof",
      independentSiblingCount: singleSum,
      indices: mp.indices,
      leafCount: mp.leafCount,
      multiproofSiblingCount: mp.siblingHashesHex.length,
      savedSiblingHashes: singleSum - mp.siblingHashesHex.length,
      siblingHashesHex: mp.siblingHashesHex,
      tier: tree.tier,
    };

    for (let i = 0; i < tree.leafCount; i += 1) {
      const proofPath = proveTierInclusion(tree, i);
      totalProofSteps += proofPath.length;
      totalSerializedProofBytes += textEncoder.encode(JSON.stringify(proofPath)).length;
      const lf = tree.leaves[i];
      artifactsJsonLd.push({
        "@id": "urn:vaieg:artifact:" + lf.tier.toLowerCase() + ":" + lf.artifactId,
        "@type": ["prov:Entity", "vaieg:TieredSupplyChainArtifact"],
        artifactId: lf.artifactId,
        binarySha256: lf.binarySha256,
        binarySize: lf.binarySize,
        envId: lf.envId,
        leafHash: tree.leafHashesHex[i],
        leafIndex: i,
        metadata: raw[i].metadata,
        metadataSha256: lf.metadataSha256,
        platform: lf.platform,
        proofPath,
        provenanceSha256: lf.provenanceSha256,
        provenanceUri: lf.provenanceUri,
        tier: lf.tier,
        upstreamLeafHash: lf.upstreamLeafHash,
        uri: lf.uri,
        validTime: lf.validTime,
      });
    }
  }

  const totalLeaves = artifactsJsonLd.length;
  const signTotalMs =
    sig1.signLatencyMs + sig2.signLatencyMs + sig3.signLatencyMs + sigSuper.signLatencyMs;

  const jsonLdDocument = {
    "@context": VAIEG_JSONLD_CONTEXT,
    "@id": "urn:vaieg:bundle:" + String(chainId) + ":epoch-" + String(epoch),
    "@type": ["prov:Bundle", "vaieg:TieredMerkleAttestationBundle"],
    chainId: String(chainId),
    createdAt: createdAtIso || new Date().toISOString(),
    verificationMethod,
    signedTierRoots: {
      TIER1_SOURCE_REPO: sig1.envelope,
      TIER2_BUILD_ARTIFACT: sig2.envelope,
      TIER3_PUBLISHED_PACKAGE: sig3.envelope,
    },
    signedSuperRoot: sigSuper.envelope,
    multiproofs: multiproofsJsonLd,
    artifacts: artifactsJsonLd,
    quantitativeAssessment: {
      avgInclusionProofSerializedBytes: Number((totalSerializedProofBytes / totalLeaves).toFixed(2)),
      avgInclusionProofSteps: Number((totalProofSteps / totalLeaves).toFixed(4)),
      avgRawBinaryProofBytes: Number(((totalProofSteps * 33) / totalLeaves).toFixed(2)),
      ed25519SigningLatencyMs: {
        superRootMs: Number(sigSuper.signLatencyMs.toFixed(4)),
        tier1Ms: Number(sig1.signLatencyMs.toFixed(4)),
        tier2Ms: Number(sig2.signLatencyMs.toFixed(4)),
        tier3Ms: Number(sig3.signLatencyMs.toFixed(4)),
        totalMs: Number(signTotalMs.toFixed(4)),
      },
      harvestTelemetry: harvestTelemetry || null,
      merkleForestBuildLatencyMs: Number(merkleBuildMs.toFixed(4)),
      totalArtifactsPerPlatform: {
        arxiv: tree1.platformCounts.arxiv,
        github: tree1.platformCounts.github,
        gitlab: tree1.platformCounts.gitlab,
        zenodo: tree1.platformCounts.zenodo,
      },
      totalMerkleLeaves: totalLeaves,
      totalProofSteps,
      totalRawProofBytes: totalProofSteps * 33,
      totalSerializedProofBytes,
    },
  };

  const serializedBytes = textEncoder.encode(JSON.stringify(jsonLdDocument, null, 2)).length;
  jsonLdDocument.quantitativeAssessment.jsonLdDocumentBytes = serializedBytes;

  return {
    buildMetrics: jsonLdDocument.quantitativeAssessment,
    jsonLdDocument,
    keyPair: activeKeyPair,
  };
}
