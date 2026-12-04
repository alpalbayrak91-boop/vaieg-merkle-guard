// SPDX-License-Identifier: MIT
// VAIEG-Merkle-Guard: WebCrypto SHA-256 Tri-Domain Merkle Tree & Ed25519 Edge Guard
// Package: HIBRIT-KESIF-202612042252-617261 | Topic: KONU-4-ONCU-ARGE-VITRIN
// Zero external dependencies; universal WebCrypto API (Browser/Edge Worker + Node 18/20/26)

const subtle =
  globalThis.crypto && globalThis.crypto.subtle
    ? globalThis.crypto.subtle
    : (await import("node:crypto")).webcrypto.subtle;
const textEncoder = new TextEncoder();

export const DOMAIN_CODES = Object.freeze({
  SBOM: 0x11,
  MODEL: 0x22,
  TOOL: 0x33,
});

export const ENVELOPE_DOMAIN_PREFIX = "VAIEG-MERKLE-GUARD-V1\x00";

function utf16CodeUnitsCompare(a, b) {
  const len = Math.min(a.length, b.length);
  for (let i = 0; i < len; i += 1) {
    const ca = a.charCodeAt(i);
    const cb = b.charCodeAt(i);
    if (ca !== cb) {
      return ca - cb;
    }
  }
  return a.length - b.length;
}

export function canonicalizeJcs(value) {
  if (value === null || typeof value === "boolean") {
    return JSON.stringify(value);
  }
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      throw new TypeError("RFC 8785 JCS forbids non-finite numbers");
    }
    if (Object.is(value, -0)) {
      return "0";
    }
    return JSON.stringify(value);
  }
  if (typeof value === "string") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    const items = [];
    for (let i = 0; i < value.length; i += 1) {
      if (value[i] === undefined || typeof value[i] === "function" || typeof value[i] === "symbol") {
        items.push("null");
      } else {
        items.push(canonicalizeJcs(value[i]));
      }
    }
    return "[" + items.join(",") + "]";
  }
  if (typeof value === "object") {
    const keys = Object.keys(value)
      .filter((k) => value[k] !== undefined && typeof value[k] !== "function" && typeof value[k] !== "symbol")
      .sort(utf16CodeUnitsCompare);
    const props = [];
    for (let i = 0; i < keys.length; i += 1) {
      const k = keys[i];
      props.push(JSON.stringify(k) + ":" + canonicalizeJcs(value[k]));
    }
    return "{" + props.join(",") + "}";
  }
  throw new TypeError("Unsupported JCS value type: " + typeof value);
}

export function bytesToHex(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i += 1) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

export function isValidHex64(s) {
  if (typeof s !== "string" || s.length !== 64) {
    return false;
  }
  for (let i = 0; i < 64; i += 1) {
    const c = s.charCodeAt(i);
    const isDigit = c >= 48 && c <= 57;
    const isLower = c >= 97 && c <= 102;
    const isUpper = c >= 65 && c <= 70;
    if (!isDigit && !isLower && !isUpper) {
      return false;
    }
  }
  return true;
}

function parseHexNibble(code) {
  if (code >= 48 && code <= 57) return code - 48;
  if (code >= 97 && code <= 102) return code - 87;
  if (code >= 65 && code <= 70) return code - 55;
  throw new Error("Invalid hex character code: " + String(code));
}

export function hexToBytesChecked(hex) {
  if (typeof hex !== "string" || hex.length === 0 || hex.length % 2 !== 0) {
    throw new Error("Invalid even-length hex string");
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < hex.length; i += 2) {
    const hi = parseHexNibble(hex.charCodeAt(i));
    const lo = parseHexNibble(hex.charCodeAt(i + 1));
    out[i / 2] = (hi << 4) | lo;
  }
  return out;
}

export function hexToBytes(hex) {
  return hexToBytesChecked(hex);
}

function constantTimeHexEqual(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  }
  return diff === 0;
}

export function normalizeLeafRecord(leaf) {
  if (!leaf || typeof leaf !== "object") {
    throw new Error("Artifact leaf must be an object");
  }
  const domain = String(leaf.domain || "");
  if (!Object.prototype.hasOwnProperty.call(DOMAIN_CODES, domain)) {
    throw new Error("Invalid artifact domain: " + domain);
  }
  const id = String(leaf.id || "");
  if (!id) {
    throw new Error("Artifact leaf requires non-empty id");
  }
  const sha256Hex = String(leaf.sha256Hex || "").toLowerCase();
  if (!isValidHex64(sha256Hex)) {
    throw new Error("Artifact leaf requires 64-char hex sha256Hex");
  }
  if (!Number.isInteger(leaf.envId) || leaf.envId < 0) {
    throw new Error("Artifact leaf requires non-negative integer envId");
  }
  return {
    domain,
    envId: leaf.envId,
    id,
    sha256Hex,
    version: String(leaf.version || "1.0.0"),
  };
}

export async function hashLeafWebCrypto(leaf) {
  const norm = normalizeLeafRecord(leaf);
  const canonicalBytes = textEncoder.encode(canonicalizeJcs(norm));
  const buf = new Uint8Array(2 + canonicalBytes.length);
  buf[0] = 0x00;
  buf[1] = DOMAIN_CODES[norm.domain];
  buf.set(canonicalBytes, 2);
  const digest = await subtle.digest("SHA-256", buf);
  return new Uint8Array(digest);
}

export async function hashNodeWebCrypto(leftBytes, rightBytes) {
  const buf = new Uint8Array(65);
  buf[0] = 0x01;
  buf.set(leftBytes, 1);
  buf.set(rightBytes, 33);
  const digest = await subtle.digest("SHA-256", buf);
  return new Uint8Array(digest);
}

export function rfc9162SplitPoint(m) {
  if (m <= 1) {
    return 0;
  }
  let k = 1;
  while (k * 2 < m) {
    k *= 2;
  }
  return k;
}

export async function buildUnifiedMerkleTree(artifacts) {
  if (!Array.isArray(artifacts) || artifacts.length === 0) {
    throw new Error("Unified Merkle tree requires at least 1 artifact");
  }
  const normalized = artifacts.map(normalizeLeafRecord);
  const counts = { SBOM: 0, MODEL: 0, TOOL: 0 };
  for (let i = 0; i < normalized.length; i += 1) {
    counts[normalized[i].domain] += 1;
  }

  const leafHashes = await Promise.all(normalized.map((item) => hashLeafWebCrypto(item)));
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
    counts,
    leafCount: normalized.length,
    leafHashes,
    leaves: normalized,
    nodeCache,
    rootBytes,
    rootHex: bytesToHex(rootBytes),
  };
}

export function proveInclusion(tree, leafIndex) {
  if (!Number.isInteger(leafIndex) || leafIndex < 0 || leafIndex >= tree.leafCount) {
    throw new Error("leafIndex out of range");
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

export async function verifyInclusion(leaf, proofSteps, expectedRootHex) {
  if (!isValidHex64(expectedRootHex) || !Array.isArray(proofSteps)) {
    return false;
  }
  let acc;
  try {
    acc = await hashLeafWebCrypto(leaf);
  } catch {
    return false;
  }
  for (let i = 0; i < proofSteps.length; i += 1) {
    const step = proofSteps[i];
    if (!step || !isValidHex64(step.hashHex)) {
      return false;
    }
    const sibBytes = hexToBytesChecked(step.hashHex);
    if (step.side === "left") {
      acc = await hashNodeWebCrypto(sibBytes, acc);
    } else if (step.side === "right") {
      acc = await hashNodeWebCrypto(acc, sibBytes);
    } else {
      return false;
    }
  }
  return constantTimeHexEqual(bytesToHex(acc), expectedRootHex.toLowerCase());
}

export function proveMulti(tree, indices) {
  if (!Array.isArray(indices) || indices.length === 0) {
    throw new Error("proveMulti requires at least 1 leaf index");
  }
  const sortedUnique = Array.from(new Set(indices)).sort((a, b) => a - b);
  for (let i = 0; i < sortedUnique.length; i += 1) {
    const idx = sortedUnique[i];
    if (!Number.isInteger(idx) || idx < 0 || idx >= tree.leafCount) {
      throw new Error("Multiproof index out of range: " + String(idx));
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
  };
}

export async function verifyMulti(leavesInOrder, multiproof, expectedRootHex) {
  if (
    !multiproof ||
    !Array.isArray(multiproof.indices) ||
    !Array.isArray(leavesInOrder) ||
    leavesInOrder.length === 0 ||
    leavesInOrder.length !== multiproof.indices.length ||
    !Number.isInteger(multiproof.leafCount) ||
    multiproof.leafCount <= 0 ||
    !Array.isArray(multiproof.siblingHashesHex) ||
    !isValidHex64(expectedRootHex)
  ) {
    return false;
  }

  for (let i = 0; i < multiproof.indices.length; i += 1) {
    const idx = multiproof.indices[i];
    if (!Number.isInteger(idx) || idx < 0 || idx >= multiproof.leafCount) {
      return false;
    }
    if (i > 0 && idx <= multiproof.indices[i - 1]) {
      return false;
    }
  }

  let leafDigests;
  try {
    leafDigests = await Promise.all(leavesInOrder.map((lf) => hashLeafWebCrypto(lf)));
  } catch {
    return false;
  }

  const digestByIndex = new Map();
  for (let i = 0; i < multiproof.indices.length; i += 1) {
    digestByIndex.set(multiproof.indices[i], leafDigests[i]);
  }

  let sibCursor = 0;
  async function reconstruct(lo, hi, qs) {
    if (qs.length === 0) {
      if (sibCursor >= multiproof.siblingHashesHex.length) {
        throw new Error("Underflow in multiproof sibling hashes");
      }
      const hx = multiproof.siblingHashesHex[sibCursor];
      sibCursor += 1;
      if (!isValidHex64(hx)) {
        throw new Error("Invalid sibling hex in multiproof");
      }
      return hexToBytesChecked(hx);
    }
    if (hi - lo === 1) {
      return digestByIndex.get(lo);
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
    if (sibCursor !== multiproof.siblingHashesHex.length) {
      return false;
    }
    return constantTimeHexEqual(bytesToHex(rootBytes), expectedRootHex.toLowerCase());
  } catch {
    return false;
  }
}

export async function generateEd25519ActorKey() {
  return subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
}

export function encodeEnvelopePayload(envelopeFields) {
  const canonicalMsg = canonicalizeJcs({
    chainId: String(envelopeFields.chainId),
    counts: {
      MODEL: Number(envelopeFields.counts.MODEL),
      SBOM: Number(envelopeFields.counts.SBOM),
      TOOL: Number(envelopeFields.counts.TOOL),
    },
    epoch: Number(envelopeFields.epoch),
    merkleRoot: String(envelopeFields.merkleRoot).toLowerCase(),
    nonce: String(envelopeFields.nonce),
    signerId: String(envelopeFields.signerId),
  });
  return textEncoder.encode(ENVELOPE_DOMAIN_PREFIX + canonicalMsg);
}

export async function signRootEnvelope(privateKey, fields) {
  const payloadBytes = encodeEnvelopePayload(fields);
  const sigBuf = await subtle.sign({ name: "Ed25519" }, privateKey, payloadBytes);
  return {
    chainId: String(fields.chainId),
    counts: {
      MODEL: Number(fields.counts.MODEL),
      SBOM: Number(fields.counts.SBOM),
      TOOL: Number(fields.counts.TOOL),
    },
    epoch: Number(fields.epoch),
    merkleRoot: String(fields.merkleRoot).toLowerCase(),
    nonce: String(fields.nonce),
    signatureHex: bytesToHex(new Uint8Array(sigBuf)),
    signerId: String(fields.signerId),
  };
}

export class VaiegEdgeGuard {
  constructor(options = {}) {
    this.trustedSigners = new Map(options.trustedSigners || []);
    this.revokedSigners = new Set(options.revokedSigners || []);
    this.seenNonces = new Set();
    this.verifiedEnvelopeCache = new Map();
    this.enableEnvelopeSessionCache = Boolean(options.enableEnvelopeSessionCache);
  }

  registerSigner(signerId, publicKey) {
    this.trustedSigners.set(String(signerId), publicKey);
  }

  revokeSigner(signerId) {
    this.revokedSigners.add(String(signerId));
    this.verifiedEnvelopeCache.clear();
  }

  async verifyEnvelopeSignature(envelope, consumeNonce = true) {
    if (!envelope || typeof envelope !== "object" || !envelope.counts) {
      return { ok: false, reason: "MALFORMED_ENVELOPE" };
    }
    if (
      !(envelope.counts.SBOM >= 1 && envelope.counts.MODEL >= 1 && envelope.counts.TOOL >= 1)
    ) {
      return { ok: false, reason: "INCOMPLETE_TRI_DOMAIN_MANIFEST" };
    }
    const signerId = String(envelope.signerId || "");
    if (!this.trustedSigners.has(signerId) || this.revokedSigners.has(signerId)) {
      return { ok: false, reason: "UNTRUSTED_OR_REVOKED_SIGNER" };
    }
    const nonceKey = signerId + "::" + String(envelope.nonce || "");
    if (consumeNonce && this.seenNonces.has(nonceKey)) {
      return { ok: false, reason: "REPLAY_NONCE_DETECTED" };
    }
    if (typeof envelope.signatureHex !== "string" || envelope.signatureHex.length !== 128) {
      return { ok: false, reason: "INVALID_SIGNATURE_FORMAT" };
    }

    const cacheKey =
      signerId +
      "|" +
      String(envelope.merkleRoot) +
      "|" +
      String(envelope.epoch) +
      "|" +
      String(envelope.nonce) +
      "|" +
      envelope.signatureHex;

    let sigOk = false;
    if (!consumeNonce && this.enableEnvelopeSessionCache && this.verifiedEnvelopeCache.has(cacheKey)) {
      sigOk = this.verifiedEnvelopeCache.get(cacheKey);
    } else {
      try {
        const pubKey = this.trustedSigners.get(signerId);
        const msgBytes = encodeEnvelopePayload(envelope);
        const sigBytes = hexToBytesChecked(envelope.signatureHex);
        sigOk = await subtle.verify({ name: "Ed25519" }, pubKey, sigBytes, msgBytes);
        if (sigOk && this.enableEnvelopeSessionCache) {
          this.verifiedEnvelopeCache.set(cacheKey, true);
        }
      } catch {
        sigOk = false;
      }
    }

    if (!sigOk) {
      return { ok: false, reason: "INVALID_ED25519_SIGNATURE" };
    }
    if (consumeNonce) {
      this.seenNonces.add(nonceKey);
    }
    return { ok: true, reason: "OK" };
  }

  async verifyExecGuard({
    envelope,
    leaf,
    proof,
    reqDomain,
    reqEnvId,
    consumeNonce = true,
  }) {
    const envRes = await this.verifyEnvelopeSignature(envelope, consumeNonce);
    if (!envRes.ok) {
      return envRes;
    }
    if (!leaf || leaf.domain !== reqDomain) {
      return { ok: false, reason: "DOMAIN_TAG_CONFUSION" };
    }
    if (leaf.envId !== reqEnvId) {
      return { ok: false, reason: "HERMETIC_ENV_SEPARATION_VIOLATION" };
    }
    const incOk = await verifyInclusion(leaf, proof, envelope.merkleRoot);
    if (!incOk) {
      return { ok: false, reason: "INVALID_MERKLE_INCLUSION_PROOF" };
    }
    return { ok: true, reason: "ADMITTED" };
  }

  async verifyTriBundleExec({
    envelope,
    sbomLeaf,
    modelLeaf,
    toolLeaf,
    orderedLeaves,
    multiproof,
    reqEnvId,
    consumeNonce = true,
  }) {
    const envRes = await this.verifyEnvelopeSignature(envelope, consumeNonce);
    if (!envRes.ok) {
      return envRes;
    }
    if (
      !sbomLeaf ||
      !modelLeaf ||
      !toolLeaf ||
      sbomLeaf.domain !== "SBOM" ||
      modelLeaf.domain !== "MODEL" ||
      toolLeaf.domain !== "TOOL"
    ) {
      return { ok: false, reason: "DOMAIN_TAG_CONFUSION" };
    }
    if (
      sbomLeaf.envId !== reqEnvId ||
      modelLeaf.envId !== reqEnvId ||
      toolLeaf.envId !== reqEnvId
    ) {
      return { ok: false, reason: "HERMETIC_ENV_SEPARATION_VIOLATION" };
    }
    const multiOk = await verifyMulti(orderedLeaves, multiproof, envelope.merkleRoot);
    if (!multiOk) {
      return { ok: false, reason: "INVALID_MERKLE_MULTIPROOF" };
    }
    return { ok: true, reason: "ADMITTED_TRI_BUNDLE" };
  }
}
