// SPDX-License-Identifier: MIT
export type ArtifactDomain = "SBOM" | "MODEL" | "TOOL";

export interface ArtifactLeafInput {
  id: string;
  domain: ArtifactDomain;
  sha256Hex: string;
  envId: number;
  version?: string;
}

export interface NormalizedArtifactLeaf {
  domain: ArtifactDomain;
  envId: number;
  id: string;
  sha256Hex: string;
  version: string;
}

export interface MerkleProofStep {
  side: "left" | "right";
  hashHex: string;
}

export interface MerkleMultiproof {
  indices: number[];
  leafCount: number;
  siblingHashesHex: string[];
}

export interface TriManifestCounts {
  SBOM: number;
  MODEL: number;
  TOOL: number;
}

export interface UnifiedMerkleTree {
  counts: TriManifestCounts;
  leafCount: number;
  leafHashes: Uint8Array[];
  leaves: NormalizedArtifactLeaf[];
  nodeCache: Map<string, Uint8Array>;
  rootBytes: Uint8Array;
  rootHex: string;
}

export interface SignedRootEnvelope {
  chainId: string;
  counts: TriManifestCounts;
  epoch: number;
  merkleRoot: string;
  nonce: string;
  signatureHex: string;
  signerId: string;
}

export interface GuardVerdict {
  ok: boolean;
  reason: string;
}

export declare const DOMAIN_CODES: Readonly<Record<ArtifactDomain, number>>;
export declare const ENVELOPE_DOMAIN_PREFIX: string;

export declare function canonicalizeJcs(value: unknown): string;
export declare function bytesToHex(bytes: Uint8Array): string;
export declare function hexToBytes(hex: string): Uint8Array;
export declare function isValidHex64(s: string): boolean;
export declare function normalizeLeafRecord(leaf: ArtifactLeafInput): NormalizedArtifactLeaf;
export declare function hashLeafWebCrypto(leaf: ArtifactLeafInput): Promise<Uint8Array>;
export declare function hashNodeWebCrypto(leftBytes: Uint8Array, rightBytes: Uint8Array): Promise<Uint8Array>;
export declare function rfc9162SplitPoint(m: number): number;
export declare function buildUnifiedMerkleTree(artifacts: ArtifactLeafInput[]): Promise<UnifiedMerkleTree>;
export declare function proveInclusion(tree: UnifiedMerkleTree, leafIndex: number): MerkleProofStep[];
export declare function verifyInclusion(
  leaf: ArtifactLeafInput,
  proofSteps: MerkleProofStep[],
  expectedRootHex: string
): Promise<boolean>;
export declare function proveMulti(tree: UnifiedMerkleTree, indices: number[]): MerkleMultiproof;
export declare function verifyMulti(
  leavesInOrder: ArtifactLeafInput[],
  multiproof: MerkleMultiproof,
  expectedRootHex: string
): Promise<boolean>;
export declare function generateEd25519ActorKey(): Promise<CryptoKeyPair>;
export declare function signRootEnvelope(
  privateKey: CryptoKey,
  fields: Omit<SignedRootEnvelope, "signatureHex">
): Promise<SignedRootEnvelope>;

export declare class VaiegEdgeGuard {
  constructor(options?: {
    trustedSigners?: Array<[string, CryptoKey]>;
    revokedSigners?: string[];
    enableEnvelopeSessionCache?: boolean;
  });
  registerSigner(signerId: string, publicKey: CryptoKey): void;
  revokeSigner(signerId: string): void;
  verifyEnvelopeSignature(envelope: SignedRootEnvelope, consumeNonce?: boolean): Promise<GuardVerdict>;
  verifyExecGuard(params: {
    envelope: SignedRootEnvelope;
    leaf: ArtifactLeafInput;
    proof: MerkleProofStep[];
    reqDomain: ArtifactDomain;
    reqEnvId: number;
    consumeNonce?: boolean;
  }): Promise<GuardVerdict>;
  verifyTriBundleExec(params: {
    envelope: SignedRootEnvelope;
    sbomLeaf: ArtifactLeafInput;
    modelLeaf: ArtifactLeafInput;
    toolLeaf: ArtifactLeafInput;
    orderedLeaves: ArtifactLeafInput[];
    multiproof: MerkleMultiproof;
    reqEnvId: number;
    consumeNonce?: boolean;
  }): Promise<GuardVerdict>;
}
