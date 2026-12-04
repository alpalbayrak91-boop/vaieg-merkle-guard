/-
  SPDX-License-Identifier: MIT
  VAIEG-Merkle-Guard: Verified AI Agent Supply-Chain Execution Guard
  Package: HIBRIT-KESIF-202612042252-617261
  Topic: KONU-4-ONCU-ARGE-VITRIN
  Primary Reference: Okafor, Schorlemmer, Torres-Arias, Davis (arXiv:2406.10109v1, ACM SCORED 2022)
  "SoK: Analysis of Software Supply Chain Security by Establishing Secure Design Properties"

  Formalization Properties:
  - Pure-Init constructive Lean 4.36.0 (--trust=0 -DwarningAsError=true)
  - Zero external imports, zero axioms on all 18/18 theorems (#print axioms reports no axioms)
  - Zero decide tactics; primitive recursor & retraction proofs throughout
-/

namespace VaiegMerkleGuard

inductive DomainTag where
  | sbom  : DomainTag
  | model : DomainTag
  | tool  : DomainTag
  deriving Repr

def domainTagCode : DomainTag -> Nat
  | DomainTag.sbom  => 17
  | DomainTag.model => 34
  | DomainTag.tool  => 51

def domainTagDecode : Nat -> DomainTag
  | 17 => DomainTag.sbom
  | 34 => DomainTag.model
  | _  => DomainTag.tool

def domainEqBool (d1 d2 : DomainTag) : Bool :=
  Nat.beq (domainTagCode d1) (domainTagCode d2)

structure ArtifactLeaf where
  artifactId    : Nat
  domain        : DomainTag
  payloadDigest : Nat
  envId         : Nat
  deriving Repr

inductive MerkleStep where
  | leftSibling  : Nat -> MerkleStep
  | rightSibling : Nat -> MerkleStep
  deriving Repr

structure HashOps where
  hashLeaf : Nat -> Nat -> Nat -> Nat -> Nat
  hashNode : Nat -> Nat -> Nat

def computeLeafHash (H : HashOps) (leaf : ArtifactLeaf) : Nat :=
  H.hashLeaf (domainTagCode leaf.domain) leaf.artifactId leaf.payloadDigest leaf.envId

def evalMerklePath (H : HashOps) : Nat -> List MerkleStep -> Nat
  | acc, [] => acc
  | acc, MerkleStep.leftSibling sib :: rest =>
      evalMerklePath H (H.hashNode sib acc) rest
  | acc, MerkleStep.rightSibling sib :: rest =>
      evalMerklePath H (H.hashNode acc sib) rest

def verifyInclusionProof (H : HashOps) (leaf : ArtifactLeaf) (proof : List MerkleStep) (expectedRoot : Nat) : Bool :=
  Nat.beq (evalMerklePath H (computeLeafHash H leaf) proof) expectedRoot

def triRoot (H : HashOps) (sbomRoot modelRoot toolRoot : Nat) : Nat :=
  H.hashNode (H.hashNode sbomRoot modelRoot) toolRoot

structure TriManifestCounts where
  sbomCount  : Nat
  modelCount : Nat
  toolCount  : Nat
  deriving Repr

def triManifestComplete (c : TriManifestCounts) : Bool :=
  Nat.ble 1 c.sbomCount && (Nat.ble 1 c.modelCount && Nat.ble 1 c.toolCount)

structure SignedEnvelope where
  envelopeId : Nat
  chainId    : Nat
  epoch      : Nat
  merkleRoot : Nat
  counts     : TriManifestCounts
  nonce      : Nat
  signerId   : Nat
  signature  : Nat
  deriving Repr

structure EnvelopeMsg where
  chainId    : Nat
  epoch      : Nat
  merkleRoot : Nat
  counts     : TriManifestCounts
  nonce      : Nat
  deriving Repr

def envelopeMsg (env : SignedEnvelope) : EnvelopeMsg :=
  { chainId := env.chainId
  , epoch := env.epoch
  , merkleRoot := env.merkleRoot
  , counts := env.counts
  , nonce := env.nonce }

def inNatList (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys =>
      if Nat.beq x y then true
      else inNatList x ys

structure KeyRegistry where
  trustedSigners : List Nat
  revokedSigners : List Nat
  verifyPrimitive : Nat -> EnvelopeMsg -> Nat -> Bool

def signerActive (reg : KeyRegistry) (signerId : Nat) : Bool :=
  inNatList signerId reg.trustedSigners && !(inNatList signerId reg.revokedSigners)

def ed25519Verify (reg : KeyRegistry) (signerId : Nat) (msg : EnvelopeMsg) (sig : Nat) : Bool :=
  signerActive reg signerId && reg.verifyPrimitive signerId msg sig

def execGuard
    (H : HashOps)
    (reg : KeyRegistry)
    (replayLog : List Nat)
    (env : SignedEnvelope)
    (leaf : ArtifactLeaf)
    (proof : List MerkleStep)
    (reqDomain : DomainTag)
    (reqEnvId : Nat) : Bool :=
  triManifestComplete env.counts &&
  (ed25519Verify reg env.signerId (envelopeMsg env) env.signature &&
  (!(inNatList env.nonce replayLog) &&
  (verifyInclusionProof H leaf proof env.merkleRoot &&
  (domainEqBool leaf.domain reqDomain &&
   Nat.beq leaf.envId reqEnvId))))

/-! Primitive kernel recursor helpers (0 propext, 0 Classical.choice, 0 Quot.sound) -/

def boolFalseEqTrueElim {α : Sort u} (h : false = true) : α :=
  let P : Bool -> Type := fun b => match b with | false => Unit | true => Empty
  Empty.elim (Eq.mp (congrArg P h) ())

def boolTrueEqFalseElim {α : Sort u} (h : true = false) : α :=
  boolFalseEqTrueElim (Eq.symm h)

theorem bool_true_false_absurd {b : Bool} (hT : b = true) (hF : b = false) : False :=
  boolTrueEqFalseElim (Eq.trans (Eq.symm hT) hF)

theorem eq_false_of_true_imp_false (b : Bool) (h : b = true -> False) : b = false :=
  Bool.rec (motive := fun x => (x = true -> False) -> x = false)
    (fun _ => rfl)
    (fun hT => False.elim (hT rfl))
    b h

theorem and_true_left (a b : Bool) (h : (a && b) = true) : a = true :=
  Bool.rec (motive := fun x => (x && b) = true -> x = true)
    (fun hF => boolFalseEqTrueElim hF)
    (fun _ => rfl)
    a h

theorem and_true_right (a b : Bool) (h : (a && b) = true) : b = true :=
  Bool.rec (motive := fun x => (x && b) = true -> b = true)
    (fun hF => boolFalseEqTrueElim hF)
    (fun hT => hT)
    a h

theorem and_intro_bool (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true :=
  Eq.ndrec (motive := fun x => (x && b) = true)
    (Eq.ndrec (motive := fun y => (true && y) = true) rfl (Eq.symm hb))
    (Eq.symm ha)

theorem neg_true_imp_false (b : Bool) (h : (!b) = true) : b = false :=
  Bool.rec (motive := fun x => (!x) = true -> x = false)
    (fun _ => rfl)
    (fun hF => boolFalseEqTrueElim hF)
    b h

theorem false_imp_neg_true (b : Bool) (h : b = false) : (!b) = true :=
  Eq.ndrec (motive := fun x => (!x) = true) rfl (Eq.symm h)

theorem nat_beq_refl_pure : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | Nat.succ k => nat_beq_refl_pure k

theorem nat_beq_eq_pure : ∀ (a b : Nat), Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => boolFalseEqTrueElim h
  | Nat.succ _, 0, h => boolFalseEqTrueElim h
  | Nat.succ k, Nat.succ m, h => congrArg Nat.succ (nat_beq_eq_pure k m h)

theorem domainTagDecode_code : ∀ (d : DomainTag), domainTagDecode (domainTagCode d) = d
  | DomainTag.sbom  => rfl
  | DomainTag.model => rfl
  | DomainTag.tool  => rfl

theorem domainTagCode_injective (d1 d2 : DomainTag) (h : domainTagCode d1 = domainTagCode d2) : d1 = d2 :=
  Eq.trans (Eq.symm (domainTagDecode_code d1)) (Eq.trans (congrArg domainTagDecode h) (domainTagDecode_code d2))

theorem domainEqBool_refl (d : DomainTag) : domainEqBool d d = true :=
  nat_beq_refl_pure (domainTagCode d)

theorem domainEqBool_eq (d1 d2 : DomainTag) (h : domainEqBool d1 d2 = true) : d1 = d2 :=
  domainTagCode_injective d1 d2 (nat_beq_eq_pure (domainTagCode d1) (domainTagCode d2) h)

theorem domainEqBool_of_eq (d1 d2 : DomainTag) (h : d1 = d2) : domainEqBool d1 d2 = true :=
  Eq.ndrec (motive := fun x => domainEqBool d1 x = true) (domainEqBool_refl d1) h

theorem nat_beq_of_eq (a b : Nat) (h : a = b) : Nat.beq a b = true :=
  Eq.ndrec (motive := fun x => Nat.beq a x = true) (nat_beq_refl_pure a) h

/-- Theorem 1 (Primary Target): Execution admission strictly requires both a valid
    Merkle inclusion proof and a valid Ed25519 signature over the root envelope. -/
theorem exec_requires_valid_inclusion_and_sig
    (H : HashOps)
    (reg : KeyRegistry)
    (replayLog : List Nat)
    (env : SignedEnvelope)
    (leaf : ArtifactLeaf)
    (proof : List MerkleStep)
    (reqDomain : DomainTag)
    (reqEnvId : Nat)
    (hExec : execGuard H reg replayLog env leaf proof reqDomain reqEnvId = true) :
    verifyInclusionProof H leaf proof env.merkleRoot = true ∧
    ed25519Verify reg env.signerId (envelopeMsg env) env.signature = true :=
  let h1 := and_true_right _ _ hExec
  let hSig := and_true_left _ _ h1
  let h2 := and_true_right _ _ h1
  let h3 := and_true_right _ _ h2
  let hInc := and_true_left _ _ h3
  ⟨hInc, hSig⟩

/-- Theorem 2: Exact bidirectional characterization of `execGuard`. -/
theorem exec_guard_iff_all_gates
    (H : HashOps)
    (reg : KeyRegistry)
    (replayLog : List Nat)
    (env : SignedEnvelope)
    (leaf : ArtifactLeaf)
    (proof : List MerkleStep)
    (reqDomain : DomainTag)
    (reqEnvId : Nat) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = true ↔
      (triManifestComplete env.counts = true ∧
       ed25519Verify reg env.signerId (envelopeMsg env) env.signature = true ∧
       inNatList env.nonce replayLog = false ∧
       verifyInclusionProof H leaf proof env.merkleRoot = true ∧
       leaf.domain = reqDomain ∧
       leaf.envId = reqEnvId) :=
  Iff.intro
    (fun hExec =>
      let hTri := and_true_left _ _ hExec
      let r1 := and_true_right _ _ hExec
      let hSig := and_true_left _ _ r1
      let r2 := and_true_right _ _ r1
      let hFresh := neg_true_imp_false _ (and_true_left _ _ r2)
      let r3 := and_true_right _ _ r2
      let hInc := and_true_left _ _ r3
      let r4 := and_true_right _ _ r3
      let hDom := domainEqBool_eq leaf.domain reqDomain (and_true_left _ _ r4)
      let hEnv := nat_beq_eq_pure leaf.envId reqEnvId (and_true_right _ _ r4)
      ⟨hTri, hSig, hFresh, hInc, hDom, hEnv⟩)
    (fun hAll =>
      match hAll with
      | ⟨hTri, hSig, hFresh, hInc, hDom, hEnv⟩ =>
          let hDomB := domainEqBool_of_eq leaf.domain reqDomain hDom
          let hEnvB := nat_beq_of_eq leaf.envId reqEnvId hEnv
          let s5 := and_intro_bool _ _ hDomB hEnvB
          let s4 := and_intro_bool _ _ hInc s5
          let s3 := and_intro_bool _ _ (false_imp_neg_true _ hFresh) s4
          let s2 := and_intro_bool _ _ hSig s3
          and_intro_bool _ _ hTri s2)

/-- Theorem 3: Invalid Merkle inclusion proof deterministically blocks execution. -/
theorem exec_rejects_invalid_inclusion
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hBadInc : verifyInclusionProof H leaf proof env.merkleRoot = false) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hBoth := exec_requires_valid_inclusion_and_sig H reg replayLog env leaf proof reqDomain reqEnvId hG
    bool_true_false_absurd hBoth.1 hBadInc)

/-- Theorem 4: Invalid or revoked Ed25519 signature deterministically blocks execution. -/
theorem exec_rejects_invalid_sig
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hBadSig : ed25519Verify reg env.signerId (envelopeMsg env) env.signature = false) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hBoth := exec_requires_valid_inclusion_and_sig H reg replayLog env leaf proof reqDomain reqEnvId hG
    bool_true_false_absurd hBoth.2 hBadSig)

/-- Theorem 5: Replayed nonce deterministically blocks execution. -/
theorem exec_rejects_replay_nonce
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hReplay : inNatList env.nonce replayLog = true) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hAll := (exec_guard_iff_all_gates H reg replayLog env leaf proof reqDomain reqEnvId).mp hG
    bool_true_false_absurd hReplay hAll.2.2.1)

/-- Theorem 6: Incomplete tri-domain manifest blocks execution. -/
theorem exec_rejects_missing_tri_domain
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hIncTri : triManifestComplete env.counts = false) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hAll := (exec_guard_iff_all_gates H reg replayLog env leaf proof reqDomain reqEnvId).mp hG
    bool_true_false_absurd hAll.1 hIncTri)

/-- Theorem 7: Cross-domain substitution blocks execution. -/
theorem exec_rejects_domain_confusion
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hMis : leaf.domain ≠ reqDomain) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hAll := (exec_guard_iff_all_gates H reg replayLog env leaf proof reqDomain reqEnvId).mp hG
    hMis hAll.2.2.2.2.1)

/-- Theorem 8: Cross-environment escape (`leaf.envId ≠ reqEnvId`) blocks execution. -/
theorem exec_rejects_env_escape
    (H : HashOps) (reg : KeyRegistry) (replayLog : List Nat)
    (env : SignedEnvelope) (leaf : ArtifactLeaf) (proof : List MerkleStep)
    (reqDomain : DomainTag) (reqEnvId : Nat)
    (hEsc : leaf.envId ≠ reqEnvId) :
    execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  eq_false_of_true_imp_false _ (fun hG =>
    let hAll := (exec_guard_iff_all_gates H reg replayLog env leaf proof reqDomain reqEnvId).mp hG
    hEsc hAll.2.2.2.2.2)

def LeafHashInjective (H : HashOps) : Prop :=
  ∀ d1 i1 p1 e1 d2 i2 p2 e2 : Nat,
    H.hashLeaf d1 i1 p1 e1 = H.hashLeaf d2 i2 p2 e2 ->
    d1 = d2 ∧ i1 = i2 ∧ p1 = p2 ∧ e1 = e2

def NodeHashInjective (H : HashOps) : Prop :=
  ∀ l1 r1 l2 r2 : Nat,
    H.hashNode l1 r1 = H.hashNode l2 r2 -> l1 = l2 ∧ r1 = r2

theorem evalMerklePath_acc_injective
    (H : HashOps) (hNode : NodeHashInjective H) :
    ∀ (path : List MerkleStep) (a1 a2 : Nat),
      evalMerklePath H a1 path = evalMerklePath H a2 path -> a1 = a2
  | [], _, _, hEq => hEq
  | MerkleStep.leftSibling sib :: rest, a1, a2, hEq =>
      let hMid := evalMerklePath_acc_injective H hNode rest (H.hashNode sib a1) (H.hashNode sib a2) hEq
      (hNode sib a1 sib a2 hMid).2
  | MerkleStep.rightSibling sib :: rest, a1, a2, hEq =>
      let hMid := evalMerklePath_acc_injective H hNode rest (H.hashNode a1 sib) (H.hashNode a2 sib) hEq
      (hNode a1 sib a2 sib hMid).1

theorem artifactLeaf_ext
    (id1 id2 : Nat) (dom1 dom2 : DomainTag) (pay1 pay2 env1 env2 : Nat)
    (hId : id1 = id2) (hDom : dom1 = dom2) (hPay : pay1 = pay2) (hEnv : env1 = env2) :
    ArtifactLeaf.mk id1 dom1 pay1 env1 = ArtifactLeaf.mk id2 dom2 pay2 env2 :=
  Eq.ndrec (motive := fun x => ArtifactLeaf.mk id1 dom1 pay1 env1 = ArtifactLeaf.mk x dom2 pay2 env2)
    (Eq.ndrec (motive := fun x => ArtifactLeaf.mk id1 dom1 pay1 env1 = ArtifactLeaf.mk id1 x pay2 env2)
      (Eq.ndrec (motive := fun x => ArtifactLeaf.mk id1 dom1 pay1 env1 = ArtifactLeaf.mk id1 dom1 x env2)
        (Eq.ndrec (motive := fun x => ArtifactLeaf.mk id1 dom1 pay1 env1 = ArtifactLeaf.mk id1 dom1 pay1 x)
          rfl hEnv) hPay) hDom) hId

/-- Theorem 9: Collision-free Merkle path uniqueness. -/
theorem merkle_path_collision_free_unique
    (H : HashOps)
    (hLeaf : LeafHashInjective H)
    (hNode : NodeHashInjective H)
    (l1 l2 : ArtifactLeaf)
    (proof : List MerkleStep)
    (root : Nat)
    (h1 : verifyInclusionProof H l1 proof root = true)
    (h2 : verifyInclusionProof H l2 proof root = true) :
    l1 = l2 :=
  let e1 := nat_beq_eq_pure _ root h1
  let e2 := nat_beq_eq_pure _ root h2
  let ePath := Eq.trans e1 (Eq.symm e2)
  let eAcc := evalMerklePath_acc_injective H hNode proof (computeLeafHash H l1) (computeLeafHash H l2) ePath
  match l1, l2, eAcc with
  | ArtifactLeaf.mk id1 dom1 pay1 env1, ArtifactLeaf.mk id2 dom2 pay2 env2, hLeafEq =>
      let hFields := hLeaf
        (domainTagCode dom1) id1 pay1 env1
        (domainTagCode dom2) id2 pay2 env2 hLeafEq
      let hDom := domainTagCode_injective dom1 dom2 hFields.1
      artifactLeaf_ext id1 id2 dom1 dom2 pay1 pay2 env1 env2 hFields.2.1 hDom hFields.2.2.1 hFields.2.2.2

/-- Theorem 10 (OMEGA-LEAN Tri-Root Binding): Combining SBOM, Model, and Tool roots into
    `triRoot` uniquely pins all three manifest roots simultaneously. -/
theorem omega_lean_tri_root_binding_injective
    (H : HashOps)
    (hNode : NodeHashInjective H)
    (s1 m1 t1 s2 m2 t2 : Nat)
    (hEq : triRoot H s1 m1 t1 = triRoot H s2 m2 t2) :
    s1 = s2 ∧ m1 = m2 ∧ t1 = t2 :=
  let hOuter := hNode (H.hashNode s1 m1) t1 (H.hashNode s2 m2) t2 hEq
  let hInner := hNode s1 m1 s2 m2 hOuter.1
  ⟨hInner.1, hInner.2, hOuter.2⟩

structure SupplyLink where
  linkId     : Nat
  leaf       : ArtifactLeaf
  proof      : List MerkleStep
  reqDomain  : DomainTag
  reqEnvId   : Nat
  envelope   : SignedEnvelope
  replaySnap : List Nat

def SoKTransparent (H : HashOps) (chain : List SupplyLink) (log : List SignedEnvelope) : Prop :=
  ∀ lnk : SupplyLink, lnk ∈ chain ->
    ∃ env : SignedEnvelope, env ∈ log ∧
      env = lnk.envelope ∧
      triManifestComplete env.counts = true ∧
      verifyInclusionProof H lnk.leaf lnk.proof env.merkleRoot = true

/-- OMEGA-LEAN Lemma 1 (Transparency Soundness, arXiv:2406.10109 §3.2). -/
theorem omega_lean_transparency_soundness
    (H : HashOps)
    (reg : KeyRegistry)
    (chain : List SupplyLink)
    (log : List SignedEnvelope)
    (hAdmitted : ∀ lnk : SupplyLink, lnk ∈ chain ->
      lnk.envelope ∈ log ∧
      execGuard H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId = true) :
    SoKTransparent H chain log :=
  fun lnk hMem =>
    let hPair := hAdmitted lnk hMem
    let hGates := (exec_guard_iff_all_gates H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId).mp hPair.2
    ⟨lnk.envelope, hPair.1, rfl, hGates.1, hGates.2.2.2.1⟩

/-- OMEGA-LEAN Lemma 2 (Transparency Contrapositive / Shadow-Artifact Rejection). -/
theorem omega_lean_transparency_unlogged_rejected
    (H : HashOps)
    (reg : KeyRegistry)
    (replayLog : List Nat)
    (log : List SignedEnvelope)
    (leaf : ArtifactLeaf)
    (proof : List MerkleStep)
    (reqDomain : DomainTag)
    (reqEnvId : Nat)
    (hUnlogged : ∀ env : SignedEnvelope, env ∈ log -> verifyInclusionProof H leaf proof env.merkleRoot = false) :
    ∀ env : SignedEnvelope, env ∈ log ->
      execGuard H reg replayLog env leaf proof reqDomain reqEnvId = false :=
  fun env hInLog =>
    exec_rejects_invalid_inclusion H reg replayLog env leaf proof reqDomain reqEnvId (hUnlogged env hInLog)

def SoKValidLink
    (AuthenticActor : Nat -> Prop)
    (AuthorizedRootArtifact : Nat -> ArtifactLeaf -> Prop)
    (lnk : SupplyLink) : Prop :=
  AuthenticActor lnk.envelope.signerId ∧
  inNatList lnk.envelope.nonce lnk.replaySnap = false ∧
  AuthorizedRootArtifact lnk.envelope.merkleRoot lnk.leaf ∧
  lnk.leaf.domain = lnk.reqDomain

/-- OMEGA-LEAN Lemma 3 (Validity Soundness, arXiv:2406.10109 §3.2). -/
theorem omega_lean_validity_soundness
    (H : HashOps)
    (reg : KeyRegistry)
    (AuthenticActor : Nat -> Prop)
    (AuthorizedRootArtifact : Nat -> ArtifactLeaf -> Prop)
    (hSigSound : ∀ signer msg sig, ed25519Verify reg signer msg sig = true -> AuthenticActor signer)
    (hRootSound : ∀ leaf proof root, verifyInclusionProof H leaf proof root = true -> AuthorizedRootArtifact root leaf)
    (lnk : SupplyLink)
    (hExec : execGuard H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId = true) :
    SoKValidLink AuthenticActor AuthorizedRootArtifact lnk :=
  let hGates := (exec_guard_iff_all_gates H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId).mp hExec
  ⟨hSigSound lnk.envelope.signerId (envelopeMsg lnk.envelope) lnk.envelope.signature hGates.2.1,
   hGates.2.2.1,
   hRootSound lnk.leaf lnk.proof lnk.envelope.merkleRoot hGates.2.2.2.1,
   hGates.2.2.2.2.1⟩

def SoKSeparated (chain : List SupplyLink) : Prop :=
  ∀ l1 l2 : SupplyLink, l1 ∈ chain -> l2 ∈ chain -> l1.linkId ≠ l2.linkId -> l1.leaf.envId ≠ l2.leaf.envId

/-- OMEGA-LEAN Lemma 4 (Separation Hermetic Isolation, arXiv:2406.10109 §3.2). -/
theorem omega_lean_separation_hermetic_isolation
    (H : HashOps)
    (reg : KeyRegistry)
    (chain : List SupplyLink)
    (hAdmitted : ∀ lnk : SupplyLink, lnk ∈ chain ->
      execGuard H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId = true)
    (hSchedulerIso : ∀ l1 l2 : SupplyLink, l1 ∈ chain -> l2 ∈ chain -> l1.linkId ≠ l2.linkId -> l1.reqEnvId ≠ l2.reqEnvId) :
    SoKSeparated chain :=
  fun l1 l2 hm1 hm2 hNeqId hEqEnv =>
    let g1 := (exec_guard_iff_all_gates H reg l1.replaySnap l1.envelope l1.leaf l1.proof l1.reqDomain l1.reqEnvId).mp (hAdmitted l1 hm1)
    let g2 := (exec_guard_iff_all_gates H reg l2.replaySnap l2.envelope l2.leaf l2.proof l2.reqDomain l2.reqEnvId).mp (hAdmitted l2 hm2)
    let hReqEq := Eq.trans (Eq.symm g1.2.2.2.2.2) (Eq.trans hEqEnv g2.2.2.2.2.2)
    hSchedulerIso l1 l2 hm1 hm2 hNeqId hReqEq

/-- OMEGA-LEAN Lemma 5 (Separation No Cross-Environment Leak). -/
theorem omega_lean_separation_no_cross_env_leak
    (H : HashOps) (reg : KeyRegistry)
    (replayA replayB : List Nat)
    (envA envB : SignedEnvelope)
    (leaf : ArtifactLeaf)
    (proofA proofB : List MerkleStep)
    (domA domB : DomainTag)
    (idA idB : Nat)
    (hNeq : idA ≠ idB)
    (hAdmitA : execGuard H reg replayA envA leaf proofA domA idA = true) :
    execGuard H reg replayB envB leaf proofB domB idB = false :=
  let gA := (exec_guard_iff_all_gates H reg replayA envA leaf proofA domA idA).mp hAdmitA
  let hLeafNeqB : leaf.envId ≠ idB := fun hEqB =>
    hNeq (Eq.trans (Eq.symm gA.2.2.2.2.2) hEqB)
  exec_rejects_env_escape H reg replayB envB leaf proofB domB idB hLeafNeqB

def evalDagChain (H : HashOps) (reg : KeyRegistry) : List SupplyLink -> Bool
  | [] => true
  | lnk :: rest =>
      execGuard H reg lnk.replaySnap lnk.envelope lnk.leaf lnk.proof lnk.reqDomain lnk.reqEnvId &&
      evalDagChain H reg rest

theorem bool_and_false_left (b : Bool) : (false && b) = false := rfl

theorem bool_and_false_right (b : Bool) : (b && false) = false :=
  Bool.rec (motive := fun x => (x && false) = false) rfl rfl b

/-- OMEGA-LEAN Lemma 6 (DAG Propagation Containment, Okafor et al. §3.1). -/
theorem omega_lean_dag_propagation_containment
    (H : HashOps) (reg : KeyRegistry) :
    ∀ (path : List SupplyLink) (bad : SupplyLink),
      bad ∈ path ->
      execGuard H reg bad.replaySnap bad.envelope bad.leaf bad.proof bad.reqDomain bad.reqEnvId = false ->
      evalDagChain H reg path = false
  | _ :: tl, _, List.Mem.head _, hFail =>
      Eq.trans
        (congrArg (fun x => x && evalDagChain H reg tl) hFail)
        (bool_and_false_left (evalDagChain H reg tl))
  | hd :: tl, bad, List.Mem.tail _ hTail, hFail =>
      let hTlFalse := omega_lean_dag_propagation_containment H reg tl bad hTail hFail
      Eq.trans
        (congrArg (fun y => execGuard H reg hd.replaySnap hd.envelope hd.leaf hd.proof hd.reqDomain hd.reqEnvId && y) hTlFalse)
        (bool_and_false_right _)

theorem mem_append_left_pure {α : Type} (x : α) :
    ∀ (l1 l2 : List α), x ∈ l1 -> x ∈ l1 ++ l2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: tl, l2, List.Mem.tail _ hTail => List.Mem.tail _ (mem_append_left_pure x tl l2 hTail)

/-- OMEGA-LEAN Lemma 7 (Append-Only Transparency Monotonicity). -/
theorem omega_lean_bitemporal_log_monotonicity
    (H : HashOps)
    (chain : List SupplyLink)
    (log ext : List SignedEnvelope)
    (hTrans : SoKTransparent H chain log) :
    SoKTransparent H chain (log ++ ext) :=
  fun lnk hMem =>
    match hTrans lnk hMem with
    | ⟨env, hInLog, hEq, hTri, hInc⟩ =>
        ⟨env, mem_append_left_pure env log ext hInLog, hEq, hTri, hInc⟩

inductive PrunedMultiTree where
  | leaf : Nat -> PrunedMultiTree
  | node : PrunedMultiTree -> PrunedMultiTree -> PrunedMultiTree
  deriving Repr

def multiLeaves : PrunedMultiTree -> Nat
  | PrunedMultiTree.leaf _ => 1
  | PrunedMultiTree.node l r => multiLeaves l + multiLeaves r

def multiInternal : PrunedMultiTree -> Nat
  | PrunedMultiTree.leaf _ => 0
  | PrunedMultiTree.node l r => (multiInternal l + multiInternal r) + 1

theorem nat_succ_add_pure (x : Nat) : ∀ (y : Nat), Nat.succ x + y = Nat.succ (x + y)
  | 0 => rfl
  | Nat.succ k => congrArg Nat.succ (nat_succ_add_pure x k)

/-- OMEGA-LEAN Lemma 8 (Multiproof Compression Law): `multiLeaves t = multiInternal t + 1`. -/
theorem omega_lean_binary_tree_leaf_internal_law :
    ∀ (t : PrunedMultiTree), multiLeaves t = multiInternal t + 1
  | PrunedMultiTree.leaf _ => rfl
  | PrunedMultiTree.node l r =>
      let ihl := omega_lean_binary_tree_leaf_internal_law l
      let ihr := omega_lean_binary_tree_leaf_internal_law r
      let s1 : multiLeaves l + multiLeaves r = (multiInternal l + 1) + multiLeaves r :=
        congrArg (fun u => u + multiLeaves r) ihl
      let s2 : (multiInternal l + 1) + multiLeaves r = (multiInternal l + 1) + (multiInternal r + 1) :=
        congrArg (fun v => (multiInternal l + 1) + v) ihr
      let s3 : (multiInternal l + 1) + (multiInternal r + 1) = Nat.succ ((multiInternal l + 1) + multiInternal r) :=
        rfl
      let s4 : Nat.succ ((multiInternal l + 1) + multiInternal r) = Nat.succ (Nat.succ (multiInternal l + multiInternal r)) :=
        congrArg Nat.succ (nat_succ_add_pure (multiInternal l) (multiInternal r))
      Eq.trans s1 (Eq.trans s2 (Eq.trans s3 s4))

#print axioms exec_requires_valid_inclusion_and_sig
#print axioms exec_guard_iff_all_gates
#print axioms exec_rejects_invalid_inclusion
#print axioms exec_rejects_invalid_sig
#print axioms exec_rejects_replay_nonce
#print axioms exec_rejects_missing_tri_domain
#print axioms exec_rejects_domain_confusion
#print axioms exec_rejects_env_escape
#print axioms merkle_path_collision_free_unique
#print axioms omega_lean_tri_root_binding_injective
#print axioms omega_lean_transparency_soundness
#print axioms omega_lean_transparency_unlogged_rejected
#print axioms omega_lean_validity_soundness
#print axioms omega_lean_separation_hermetic_isolation
#print axioms omega_lean_separation_no_cross_env_leak
#print axioms omega_lean_dag_propagation_containment
#print axioms omega_lean_bitemporal_log_monotonicity
#print axioms omega_lean_binary_tree_leaf_internal_law

end VaiegMerkleGuard
