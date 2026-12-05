/-
  SPDX-License-Identifier: MIT
  VAIEG-Merkle-Guard v0.2.0: Tiered Supply-Chain Merkle Tree & JSON-LD Companion Verifier
  Package: HIBRIT-KESIF-202612051636-0CC075
  Topic: KONU-4-ONCU-ARGE-VITRIN
  Reference: Okafor, Schorlemmer, Torres-Arias, Davis (arXiv:2406.10109v1, ACM SCORED 2022)

  Formalization Properties:
  - Pure-Init constructive Lean 4.36.0 (--trust=0 -DwarningAsError=true)
  - Zero external imports, zero axioms across all 12 universal theorems
  - Zero decide tactics; primitive kernel recursor proofs throughout
-/

namespace VaiegTieredJsonLdGuard

inductive SupplyTier where
  | sourceRepo       : SupplyTier
  | buildArtifact    : SupplyTier
  | publishedPackage : SupplyTier
  deriving Repr

def tierCode : SupplyTier -> Nat
  | SupplyTier.sourceRepo       => 65
  | SupplyTier.buildArtifact    => 66
  | SupplyTier.publishedPackage => 67

def tierDecode : Nat -> SupplyTier
  | 65 => SupplyTier.sourceRepo
  | 66 => SupplyTier.buildArtifact
  | _  => SupplyTier.publishedPackage

def tierEqBool (t1 t2 : SupplyTier) : Bool :=
  Nat.beq (tierCode t1) (tierCode t2)

structure TieredLeaf where
  artifactId     : Nat
  tier           : SupplyTier
  binarySha256   : Nat
  metadataSha256 : Nat
  provSha256     : Nat
  upstreamHash   : Nat
  envId          : Nat
  deriving Repr

inductive MerkleStep where
  | leftSibling  : Nat -> MerkleStep
  | rightSibling : Nat -> MerkleStep
  deriving Repr

structure TierHashOps where
  hashTierLeaf  : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  hashIntraNode : Nat -> Nat -> Nat
  hashSuperNode : Nat -> Nat -> Nat

def computeTierLeafHash (H : TierHashOps) (lf : TieredLeaf) : Nat :=
  H.hashTierLeaf
    (tierCode lf.tier)
    lf.artifactId
    lf.binarySha256
    lf.metadataSha256
    lf.provSha256
    lf.upstreamHash
    lf.envId

def evalIntraPath (H : TierHashOps) : Nat -> List MerkleStep -> Nat
  | acc, [] => acc
  | acc, MerkleStep.leftSibling sib :: rest =>
      evalIntraPath H (H.hashIntraNode sib acc) rest
  | acc, MerkleStep.rightSibling sib :: rest =>
      evalIntraPath H (H.hashIntraNode acc sib) rest

def verifyTierInclusion (H : TierHashOps) (lf : TieredLeaf) (path : List MerkleStep) (tierRoot : Nat) : Bool :=
  Nat.beq (evalIntraPath H (computeTierLeafHash H lf) path) tierRoot

def tieredSuperRoot (H : TierHashOps) (r1 r2 r3 : Nat) : Nat :=
  H.hashSuperNode (H.hashSuperNode r1 r2) r3

structure SignedTierRoot where
  tier       : SupplyTier
  merkleRoot : Nat
  nonce      : Nat
  signerId   : Nat
  signature  : Nat
  deriving Repr

structure SignedSuperRoot where
  superRoot : Nat
  tier1Root : Nat
  tier2Root : Nat
  tier3Root : Nat
  nonce     : Nat
  signerId  : Nat
  signature : Nat
  deriving Repr

structure EdgeGuardVerifier where
  verifyTierSig  : SupplyTier -> Nat -> Nat -> Nat -> Nat -> Bool
  verifySuperSig : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool

def distinctThreeNat (a b c : Nat) : Bool :=
  !(Nat.beq a b) && (!(Nat.beq b c) && !(Nat.beq a c))

def verifyTieredChainBundle
    (H : TierHashOps)
    (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot)
    (sEnv : SignedSuperRoot) : Bool :=
  let hSrcInc := verifyTierInclusion H srcLeaf srcProof env1.merkleRoot
  let hBldInc := verifyTierInclusion H bldLeaf bldProof env2.merkleRoot
  let hPkgInc := verifyTierInclusion H pkgLeaf pkgProof env3.merkleRoot
  let hSuperBind :=
    Nat.beq (tieredSuperRoot H env1.merkleRoot env2.merkleRoot env3.merkleRoot) sEnv.superRoot &&
    (Nat.beq env1.merkleRoot sEnv.tier1Root &&
    (Nat.beq env2.merkleRoot sEnv.tier2Root &&
     Nat.beq env3.merkleRoot sEnv.tier3Root))
  let hSigs :=
    V.verifyTierSig env1.tier env1.merkleRoot env1.nonce env1.signerId env1.signature &&
    (V.verifyTierSig env2.tier env2.merkleRoot env2.nonce env2.signerId env2.signature &&
    (V.verifyTierSig env3.tier env3.merkleRoot env3.nonce env3.signerId env3.signature &&
     V.verifySuperSig sEnv.superRoot sEnv.tier1Root sEnv.tier2Root sEnv.tier3Root sEnv.nonce sEnv.signerId sEnv.signature))
  let hLineage :=
    Nat.beq srcLeaf.upstreamHash 0 &&
    (Nat.beq bldLeaf.upstreamHash (computeTierLeafHash H srcLeaf) &&
     Nat.beq pkgLeaf.upstreamHash (computeTierLeafHash H bldLeaf))
  let hTierDomains :=
    tierEqBool env1.tier SupplyTier.sourceRepo &&
    (tierEqBool env2.tier SupplyTier.buildArtifact &&
    (tierEqBool env3.tier SupplyTier.publishedPackage &&
    (tierEqBool srcLeaf.tier SupplyTier.sourceRepo &&
    (tierEqBool bldLeaf.tier SupplyTier.buildArtifact &&
     tierEqBool pkgLeaf.tier SupplyTier.publishedPackage))))
  let hEnvDisjoint := distinctThreeNat srcLeaf.envId bldLeaf.envId pkgLeaf.envId
  hSrcInc && (hBldInc && (hPkgInc && (hSuperBind && (hSigs && (hLineage && (hTierDomains && hEnvDisjoint))))))

/-! Primitive constructive kernel helpers -/

def falseEqTrueElim {α : Sort u} (h : false = true) : α :=
  let P : Bool -> Type := fun b => match b with | false => Unit | true => Empty
  Empty.elim (Eq.mp (congrArg P h) ())

def trueEqFalseElim {α : Sort u} (h : true = false) : α :=
  falseEqTrueElim (Eq.symm h)

theorem bool_absurd {b : Bool} (hT : b = true) (hF : b = false) : False :=
  trueEqFalseElim (Eq.trans (Eq.symm hT) hF)

theorem eq_false_of_not_true (b : Bool) (h : b = true -> False) : b = false :=
  Bool.rec (motive := fun x => (x = true -> False) -> x = false)
    (fun _ => rfl)
    (fun hT => False.elim (hT rfl))
    b h

theorem and_left (a b : Bool) (h : (a && b) = true) : a = true :=
  Bool.rec (motive := fun x => (x && b) = true -> x = true)
    (fun hF => falseEqTrueElim hF)
    (fun _ => rfl)
    a h

theorem and_right (a b : Bool) (h : (a && b) = true) : b = true :=
  Bool.rec (motive := fun x => (x && b) = true -> b = true)
    (fun hF => falseEqTrueElim hF)
    (fun hT => hT)
    a h

theorem and_both (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true :=
  Eq.ndrec (motive := fun x => (x && b) = true)
    (Eq.ndrec (motive := fun y => (true && y) = true) rfl (Eq.symm hb))
    (Eq.symm ha)

theorem not_true_to_false (b : Bool) (h : (!b) = true) : b = false :=
  Bool.rec (motive := fun x => (!x) = true -> x = false)
    (fun _ => rfl)
    (fun hF => falseEqTrueElim hF)
    b h

theorem nat_beq_refl : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | Nat.succ k => nat_beq_refl k

theorem nat_beq_eq : ∀ (a b : Nat), Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => falseEqTrueElim h
  | Nat.succ _, 0, h => falseEqTrueElim h
  | Nat.succ k, Nat.succ m, h => congrArg Nat.succ (nat_beq_eq k m h)

theorem nat_beq_of_eq (a b : Nat) (h : a = b) : Nat.beq a b = true :=
  Eq.ndrec (motive := fun x => Nat.beq a x = true) (nat_beq_refl a) h

theorem nat_neq_of_beq_false (a b : Nat) (h : Nat.beq a b = false) : a ≠ b :=
  fun hEq => bool_absurd (nat_beq_of_eq a b hEq) h

theorem tierDecode_code : ∀ (t : SupplyTier), tierDecode (tierCode t) = t
  | SupplyTier.sourceRepo       => rfl
  | SupplyTier.buildArtifact    => rfl
  | SupplyTier.publishedPackage => rfl

/-- Theorem 1: Tier domain codes (65, 66, 67) are strictly injective. -/
theorem tierCode_injective (t1 t2 : SupplyTier) (h : tierCode t1 = tierCode t2) : t1 = t2 :=
  Eq.trans (Eq.symm (tierDecode_code t1)) (Eq.trans (congrArg tierDecode h) (tierDecode_code t2))

theorem tierEqBool_eq (t1 t2 : SupplyTier) (h : tierEqBool t1 t2 = true) : t1 = t2 :=
  tierCode_injective t1 t2 (nat_beq_eq (tierCode t1) (tierCode t2) h)

def SuperNodeInjective (H : TierHashOps) : Prop :=
  ∀ a1 b1 a2 b2 : Nat, H.hashSuperNode a1 b1 = H.hashSuperNode a2 b2 -> a1 = a2 ∧ b1 = b2

def IntraNodeInjective (H : TierHashOps) : Prop :=
  ∀ a1 b1 a2 b2 : Nat, H.hashIntraNode a1 b1 = H.hashIntraNode a2 b2 -> a1 = a2 ∧ b1 = b2

def TierLeafHashInjective (H : TierHashOps) : Prop :=
  ∀ c1 i1 b1 m1 p1 u1 e1 c2 i2 b2 m2 p2 u2 e2 : Nat,
    H.hashTierLeaf c1 i1 b1 m1 p1 u1 e1 = H.hashTierLeaf c2 i2 b2 m2 p2 u2 e2 ->
    c1 = c2 ∧ i1 = i2 ∧ b1 = b2 ∧ m1 = m2 ∧ p1 = p2 ∧ u1 = u2 ∧ e1 = e2

/-- Theorem 2: Collision-free super-node hashing uniquely pins all three tier roots. -/
theorem tieredSuperRoot_injective
    (H : TierHashOps)
    (hSuper : SuperNodeInjective H)
    (r1 r2 r3 s1 s2 s3 : Nat)
    (hEq : tieredSuperRoot H r1 r2 r3 = tieredSuperRoot H s1 s2 s3) :
    r1 = s1 ∧ r2 = s2 ∧ r3 = s3 :=
  let hOut := hSuper (H.hashSuperNode r1 r2) r3 (H.hashSuperNode s1 s2) s3 hEq
  let hIn := hSuper r1 r2 s1 s2 hOut.1
  ⟨hIn.1, hIn.2, hOut.2⟩

/-! Formal Definitions of the Three VAIEG Properties (arXiv:2406.10109 SoK) -/

def VaiegProperty1Transparent
    (H : TierHashOps)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot)
    (sEnv : SignedSuperRoot) : Prop :=
  verifyTierInclusion H srcLeaf srcProof env1.merkleRoot = true ∧
  verifyTierInclusion H bldLeaf bldProof env2.merkleRoot = true ∧
  verifyTierInclusion H pkgLeaf pkgProof env3.merkleRoot = true ∧
  tieredSuperRoot H env1.merkleRoot env2.merkleRoot env3.merkleRoot = sEnv.superRoot ∧
  env1.merkleRoot = sEnv.tier1Root ∧
  env2.merkleRoot = sEnv.tier2Root ∧
  env3.merkleRoot = sEnv.tier3Root

def VaiegProperty2Valid
    (H : TierHashOps)
    (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (env1 env2 env3 : SignedTierRoot)
    (sEnv : SignedSuperRoot) : Prop :=
  V.verifyTierSig env1.tier env1.merkleRoot env1.nonce env1.signerId env1.signature = true ∧
  V.verifyTierSig env2.tier env2.merkleRoot env2.nonce env2.signerId env2.signature = true ∧
  V.verifyTierSig env3.tier env3.merkleRoot env3.nonce env3.signerId env3.signature = true ∧
  V.verifySuperSig sEnv.superRoot sEnv.tier1Root sEnv.tier2Root sEnv.tier3Root sEnv.nonce sEnv.signerId sEnv.signature = true ∧
  srcLeaf.upstreamHash = 0 ∧
  bldLeaf.upstreamHash = computeTierLeafHash H srcLeaf ∧
  pkgLeaf.upstreamHash = computeTierLeafHash H bldLeaf

def VaiegProperty3Separated
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (env1 env2 env3 : SignedTierRoot) : Prop :=
  env1.tier = SupplyTier.sourceRepo ∧
  env2.tier = SupplyTier.buildArtifact ∧
  env3.tier = SupplyTier.publishedPackage ∧
  srcLeaf.tier = SupplyTier.sourceRepo ∧
  bldLeaf.tier = SupplyTier.buildArtifact ∧
  pkgLeaf.tier = SupplyTier.publishedPackage ∧
  srcLeaf.envId ≠ bldLeaf.envId ∧
  bldLeaf.envId ≠ pkgLeaf.envId ∧
  srcLeaf.envId ≠ pkgLeaf.envId

/-- Theorem 3: Companion verifier acceptance implies VAIEG Property 1 (Transparency). -/
theorem companion_verifier_implies_transparency
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hOk : verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = true) :
    VaiegProperty1Transparent H srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv :=
  let h1 := and_left _ _ hOk
  let r1 := and_right _ _ hOk
  let h2 := and_left _ _ r1
  let r2 := and_right _ _ r1
  let h3 := and_left _ _ r2
  let r3 := and_right _ _ r2
  let hSup := and_left _ _ r3
  let hs1 := nat_beq_eq _ _ (and_left _ _ hSup)
  let sr1 := and_right _ _ hSup
  let hs2 := nat_beq_eq _ _ (and_left _ _ sr1)
  let sr2 := and_right _ _ sr1
  let hs3 := nat_beq_eq _ _ (and_left _ _ sr2)
  let hs4 := nat_beq_eq _ _ (and_right _ _ sr2)
  ⟨h1, h2, h3, hs1, hs2, hs3, hs4⟩

/-- Theorem 4: Companion verifier acceptance implies VAIEG Property 2 (Validity + Lineage). -/
theorem companion_verifier_implies_validity
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hOk : verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = true) :
    VaiegProperty2Valid H V srcLeaf bldLeaf pkgLeaf env1 env2 env3 sEnv :=
  let r1 := and_right _ _ hOk
  let r2 := and_right _ _ r1
  let r3 := and_right _ _ r2
  let r4 := and_right _ _ r3
  let hSigs := and_left _ _ r4
  let r5 := and_right _ _ r4
  let hLin := and_left _ _ r5
  let s1 := and_left _ _ hSigs
  let sr1 := and_right _ _ hSigs
  let s2 := and_left _ _ sr1
  let sr2 := and_right _ _ sr1
  let s3 := and_left _ _ sr2
  let s4 := and_right _ _ sr2
  let l1 := nat_beq_eq _ _ (and_left _ _ hLin)
  let lr1 := and_right _ _ hLin
  let l2 := nat_beq_eq _ _ (and_left _ _ lr1)
  let l3 := nat_beq_eq _ _ (and_right _ _ lr1)
  ⟨s1, s2, s3, s4, l1, l2, l3⟩

/-- Theorem 5: Companion verifier acceptance implies VAIEG Property 3 (Separation). -/
theorem companion_verifier_implies_separation
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hOk : verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = true) :
    VaiegProperty3Separated srcLeaf bldLeaf pkgLeaf env1 env2 env3 :=
  let r1 := and_right _ _ hOk
  let r2 := and_right _ _ r1
  let r3 := and_right _ _ r2
  let r4 := and_right _ _ r3
  let r5 := and_right _ _ r4
  let r6 := and_right _ _ r5
  let hDom := and_left _ _ r6
  let hDis := and_right _ _ r6
  let d1 := tierEqBool_eq _ _ (and_left _ _ hDom)
  let dr1 := and_right _ _ hDom
  let d2 := tierEqBool_eq _ _ (and_left _ _ dr1)
  let dr2 := and_right _ _ dr1
  let d3 := tierEqBool_eq _ _ (and_left _ _ dr2)
  let dr3 := and_right _ _ dr2
  let d4 := tierEqBool_eq _ _ (and_left _ _ dr3)
  let dr4 := and_right _ _ dr3
  let d5 := tierEqBool_eq _ _ (and_left _ _ dr4)
  let d6 := tierEqBool_eq _ _ (and_right _ _ dr4)
  let e12 := nat_neq_of_beq_false _ _ (not_true_to_false _ (and_left _ _ hDis))
  let er1 := and_right _ _ hDis
  let e23 := nat_neq_of_beq_false _ _ (not_true_to_false _ (and_left _ _ er1))
  let e13 := nat_neq_of_beq_false _ _ (not_true_to_false _ (and_right _ _ er1))
  ⟨d1, d2, d3, d4, d5, d6, e12, e23, e13⟩

/-- Theorem 6: Unified Companion Verifier Soundness over all three VAIEG properties. -/
theorem companion_verifier_sound_all_three_vaieg_properties
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hOk : verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = true) :
    VaiegProperty1Transparent H srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv ∧
    VaiegProperty2Valid H V srcLeaf bldLeaf pkgLeaf env1 env2 env3 sEnv ∧
    VaiegProperty3Separated srcLeaf bldLeaf pkgLeaf env1 env2 env3 :=
  ⟨companion_verifier_implies_transparency H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk,
   companion_verifier_implies_validity H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk,
   companion_verifier_implies_separation H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk⟩

/-- Theorem 7: Broken Tier-1 -> Tier-2 lineage deterministically rejects bundle. -/
theorem verifier_rejects_broken_t1_t2_lineage
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hBroken : bldLeaf.upstreamHash ≠ computeTierLeafHash H srcLeaf) :
    verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = false :=
  eq_false_of_not_true _ (fun hOk =>
    let hVal := companion_verifier_implies_validity H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk
    hBroken hVal.2.2.2.2.2.1)

/-- Theorem 8: Broken Tier-2 -> Tier-3 lineage deterministically rejects bundle. -/
theorem verifier_rejects_broken_t2_t3_lineage
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hBroken : pkgLeaf.upstreamHash ≠ computeTierLeafHash H bldLeaf) :
    verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = false :=
  eq_false_of_not_true _ (fun hOk =>
    let hVal := companion_verifier_implies_validity H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk
    hBroken hVal.2.2.2.2.2.2)

/-- Theorem 9: Cross-tier confusion on any leaf deterministically rejects bundle. -/
theorem verifier_rejects_cross_tier_confusion
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hWrong : bldLeaf.tier ≠ SupplyTier.buildArtifact) :
    verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = false :=
  eq_false_of_not_true _ (fun hOk =>
    let hSep := companion_verifier_implies_separation H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk
    hWrong hSep.2.2.2.2.1)

/-- Theorem 10: Hermetic envId overlap across tiers deterministically rejects bundle. -/
theorem verifier_rejects_env_overlap
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hOverlap : srcLeaf.envId = bldLeaf.envId) :
    verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = false :=
  eq_false_of_not_true _ (fun hOk =>
    let hSep := companion_verifier_implies_separation H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk
    hSep.2.2.2.2.2.2.1 hOverlap)

/-- Theorem 11: Forged or invalid super-root Ed25519 signature deterministically rejects bundle. -/
theorem verifier_rejects_invalid_super_sig
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (srcLeaf bldLeaf pkgLeaf : TieredLeaf)
    (srcProof bldProof pkgProof : List MerkleStep)
    (env1 env2 env3 : SignedTierRoot) (sEnv : SignedSuperRoot)
    (hBadSig : V.verifySuperSig sEnv.superRoot sEnv.tier1Root sEnv.tier2Root sEnv.tier3Root sEnv.nonce sEnv.signerId sEnv.signature = false) :
    verifyTieredChainBundle H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv = false :=
  eq_false_of_not_true _ (fun hOk =>
    let hVal := companion_verifier_implies_validity H V srcLeaf bldLeaf pkgLeaf srcProof bldProof pkgProof env1 env2 env3 sEnv hOk
    bool_absurd hVal.2.2.2.1 hBadSig)

theorem tieredLeaf_ext
    (a1 a2 : TieredLeaf)
    (hId : a1.artifactId = a2.artifactId)
    (hTr : a1.tier = a2.tier)
    (hBn : a1.binarySha256 = a2.binarySha256)
    (hMt : a1.metadataSha256 = a2.metadataSha256)
    (hPv : a1.provSha256 = a2.provSha256)
    (hUp : a1.upstreamHash = a2.upstreamHash)
    (hEn : a1.envId = a2.envId) :
    a1 = a2 :=
  match a1, a2, hId, hTr, hBn, hMt, hPv, hUp, hEn with
  | TieredLeaf.mk _ _ _ _ _ _ _, TieredLeaf.mk _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

theorem computeTierLeafHash_injective
    (H : TierHashOps)
    (hInj : TierLeafHashInjective H)
    (x y : TieredLeaf)
    (hEq : computeTierLeafHash H x = computeTierLeafHash H y) :
    x = y :=
  let hf := hInj
    (tierCode x.tier) x.artifactId x.binarySha256 x.metadataSha256 x.provSha256 x.upstreamHash x.envId
    (tierCode y.tier) y.artifactId y.binarySha256 y.metadataSha256 y.provSha256 y.upstreamHash y.envId
    hEq
  tieredLeaf_ext x y hf.2.1 (tierCode_injective x.tier y.tier hf.1) hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2

/-- Theorem 12 (Transitive Supply-Chain Pinning): Under collision-free leaf hashing, any verified
    Tier-3 published package leaf uniquely pins both its Tier-2 build leaf and its Tier-1 source leaf. -/
theorem transitive_supply_chain_pinning
    (H : TierHashOps) (V : EdgeGuardVerifier)
    (hLeafInj : TierLeafHashInjective H)
    (srcA bldA srcB bldB pkg : TieredLeaf)
    (p1A p2A p3A p1B p2B p3B : List MerkleStep)
    (e1A e2A e3A e1B e2B e3B : SignedTierRoot)
    (sA sB : SignedSuperRoot)
    (hOkA : verifyTieredChainBundle H V srcA bldA pkg p1A p2A p3A e1A e2A e3A sA = true)
    (hOkB : verifyTieredChainBundle H V srcB bldB pkg p1B p2B p3B e1B e2B e3B sB = true) :
    bldA = bldB ∧ srcA = srcB :=
  let vA := companion_verifier_implies_validity H V srcA bldA pkg p1A p2A p3A e1A e2A e3A sA hOkA
  let vB := companion_verifier_implies_validity H V srcB bldB pkg p1B p2B p3B e1B e2B e3B sB hOkB
  let hBldHashEq : computeTierLeafHash H bldA = computeTierLeafHash H bldB :=
    Eq.trans (Eq.symm vA.2.2.2.2.2.2) vB.2.2.2.2.2.2
  let hBldEq : bldA = bldB := computeTierLeafHash_injective H hLeafInj bldA bldB hBldHashEq
  let hUpEq : bldA.upstreamHash = bldB.upstreamHash := congrArg TieredLeaf.upstreamHash hBldEq
  let hSrcHashEq : computeTierLeafHash H srcA = computeTierLeafHash H srcB :=
    Eq.trans (Eq.symm vA.2.2.2.2.2.1) (Eq.trans hUpEq vB.2.2.2.2.2.1)
  let hSrcEq : srcA = srcB := computeTierLeafHash_injective H hLeafInj srcA srcB hSrcHashEq
  ⟨hBldEq, hSrcEq⟩

#print axioms tierCode_injective
#print axioms tieredSuperRoot_injective
#print axioms companion_verifier_implies_transparency
#print axioms companion_verifier_implies_validity
#print axioms companion_verifier_implies_separation
#print axioms companion_verifier_sound_all_three_vaieg_properties
#print axioms verifier_rejects_broken_t1_t2_lineage
#print axioms verifier_rejects_broken_t2_t3_lineage
#print axioms verifier_rejects_cross_tier_confusion
#print axioms verifier_rejects_env_overlap
#print axioms verifier_rejects_invalid_super_sig
#print axioms transitive_supply_chain_pinning

end VaiegTieredJsonLdGuard
