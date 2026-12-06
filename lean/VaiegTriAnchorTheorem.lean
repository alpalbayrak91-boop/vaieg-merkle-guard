/-
  SPDX-License-Identifier: MIT
  VAIEG-Merkle-Guard: Universal {5, 7} Tri-Anchor Saving Theorem (Pure-Init Lean 4.36.0)
  Package: KOMUTAN-HAKEM-BLG-80FD7C4F
  Target Finding: BLG-80FD7C4F
  Topic: KONU-4-ONCU-ARGE-VITRIN

  Formalization Properties:
  - Pure-Init constructive Lean 4.36.0 (--trust=0 -DwarningAsError=true)
  - Zero external imports, zero axioms on all 9/9 theorems (#print axioms reports no axioms)
  - Zero decide tactics; universal proofs for all n >= 1 and all binary trees
-/

namespace VaiegTriAnchorTheorem

/-! ### Pure-Init Axiom-Free Helpers -/

theorem ite_true_pure {α : Sort u} {p : Prop} [h : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a :=
  match h with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hnp => False.elim (hnp hp)

theorem ite_false_pure {α : Sort u} {p : Prop} [h : Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b :=
  match h with
  | Decidable.isTrue hp => False.elim (hnp hp)
  | Decidable.isFalse _ => rfl

theorem add2_rearrange (x y : Nat) : (x + 1) + (y + 1 + 2) = (x + (y + 2)) + 2 := by
  rw [Nat.add_right_comm y 1 2]
  rw [Nat.add_right_comm x 1 (y + 2 + 1)]
  rw [← Nat.add_assoc x (y + 2) 1]

theorem add2_rhs_rearrange (x y : Nat) : (x + y) + 2 = (x + 1) + (y + 1) := by
  rw [Nat.add_assoc x 1, Nat.add_left_comm 1 y 1, ← Nat.add_assoc]

theorem add3_rearrange (x y z : Nat) :
    (x + 1) + (y + 1 + (z + 1) + 4) = (x + (y + z + 4)) + 3 := by
  rw [Nat.add_assoc y 1 (z + 1), Nat.add_left_comm 1 z 1, ← Nat.add_assoc y z 2]
  rw [Nat.add_right_comm (y + z) 2 4]
  rw [Nat.add_right_comm x 1 (y + z + 4 + 2)]
  rw [← Nat.add_assoc x (y + z + 4) 2]

theorem add3_rhs_rearrange (x y z : Nat) :
    (x + y + z) + 3 = x + 1 + (y + 1) + (z + 1) := by
  rw [Nat.add_assoc x 1 (y + 1), Nat.add_left_comm 1 y 1, ← Nat.add_assoc x y 2]
  rw [Nat.add_assoc (x + y) 2 (z + 1), Nat.add_left_comm 2 z 1, ← Nat.add_assoc (x + y) z 3]

theorem add3_left2_rearrange (m d r : Nat) :
    (m + r) + (d + 1 + 0 + 4) = (m + (d + 2)) + r + 3 := by
  rw [Nat.add_zero]
  have h5 : d + 1 + 4 = (d + 2) + 3 := by
    rw [Nat.add_assoc d 1 4, Nat.add_assoc d 2 3]
  rw [h5]
  rw [Nat.add_right_comm m r ((d + 2) + 3)]
  rw [← Nat.add_assoc m (d + 2) 3]
  rw [Nat.add_right_comm (m + (d + 2)) 3 r]

theorem add3_right2_rearrange (l m d : Nat) :
    (l + m) + (0 + (d + 1) + 4) = l + (m + (d + 2)) + 3 := by
  rw [Nat.zero_add]
  have h5 : d + 1 + 4 = (d + 2) + 3 := by
    rw [Nat.add_assoc d 1 4, Nat.add_assoc d 2 3]
  rw [h5]
  rw [Nat.add_assoc l m ((d + 2) + 3)]
  rw [← Nat.add_assoc m (d + 2) 3]
  rw [← Nat.add_assoc l (m + (d + 2)) 3]

theorem add3_right2_rhs (x y z : Nat) :
    x + (y + z) + 3 = x + 1 + (y + 1) + (z + 1) := by
  rw [← Nat.add_assoc x y z]
  exact add3_rhs_rearrange x y z

theorem add_sub_cancel_pure : ∀ (a k : Nat), (a + k) - k = a
  | a, 0 => rfl
  | a, k + 1 => by
      rw [← Nat.add_assoc, Nat.succ_sub_succ_eq_sub]
      exact add_sub_cancel_pure a k

theorem sub_add_cancel_pure : ∀ {a b : Nat}, b ≤ a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_lt_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (sub_add_cancel_pure (Nat.le_of_succ_le_succ h))

theorem sub_lt_sub_right_pure {a b c : Nat} (hle : c ≤ a) (hlt : a < b) : a - c < b - c := by
  have hcb : c ≤ b := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hlt)
  have hsum : (a - c) + c < (b - c) + c := by
    rw [sub_add_cancel_pure hle, sub_add_cancel_pure hcb]
    exact hlt
  exact Nat.lt_of_add_lt_add_right hsum

theorem sub_lt_right_of_lt_add_pure {x lc r : Nat} (hle : lc ≤ x) (hlt : x < lc + r) : x - lc < r := by
  have hsum : (x - lc) + lc < r + lc := by
    rw [sub_add_cancel_pure hle, Nat.add_comm r lc]
    exact hlt
  exact Nat.lt_of_add_lt_add_right hsum

/-! ### Part 1: Universal Pairwise LCA-Depth Saving Identity for Any Binary Tree -/

inductive BinTree where
  | leaf : BinTree
  | node : BinTree -> BinTree -> BinTree
  deriving Repr

def leafCount : BinTree -> Nat
  | BinTree.leaf => 1
  | BinTree.node l r => leafCount l + leafCount r

/-- Depth of leaf `i` (0-indexed from left) in `t`. -/
def leafDepth : BinTree -> Nat -> Nat
  | BinTree.leaf, _ => 0
  | BinTree.node l r, i =>
      if i < leafCount l then leafDepth l i + 1
      else leafDepth r (i - leafCount l) + 1

/-- External sibling hashes in a 1-leaf inclusion proof. -/
def multi1 : BinTree -> Nat -> Nat
  | BinTree.leaf, _ => 0
  | BinTree.node l r, a =>
      if a < leafCount l then multi1 l a + 1
      else multi1 r (a - leafCount l) + 1

/-- External sibling hashes in a deduplicated 2-leaf multiproof (a < b). -/
def multi2 : BinTree -> Nat -> Nat -> Nat
  | BinTree.leaf, _, _ => 0
  | BinTree.node l r, a, b =>
      let lc := leafCount l
      if b < lc then multi2 l a b + 1
      else if lc ≤ a then multi2 r (a - lc) (b - lc) + 1
      else multi1 l a + multi1 r (b - lc)

/-- External sibling hashes in a deduplicated 3-leaf multiproof (a < b < c). -/
def multi3 : BinTree -> Nat -> Nat -> Nat -> Nat
  | BinTree.leaf, _, _, _ => 0
  | BinTree.node l r, a, b, c =>
      let lc := leafCount l
      if c < lc then multi3 l a b c + 1
      else if lc ≤ a then multi3 r (a - lc) (b - lc) (c - lc) + 1
      else if b < lc then multi2 l a b + multi1 r (c - lc)
      else multi1 l a + multi2 r (b - lc) (c - lc)

/-- Depth of LCA(a, b) in `t` (for a < b). -/
def lcaDepthTree : BinTree -> Nat -> Nat -> Nat
  | BinTree.leaf, _, _ => 0
  | BinTree.node l r, a, b =>
      let lc := leafCount l
      if b < lc then lcaDepthTree l a b + 1
      else if lc ≤ a then lcaDepthTree r (a - lc) (b - lc) + 1
      else 0

theorem multi1_eq_leafDepth : ∀ (t : BinTree) (a : Nat), multi1 t a = leafDepth t a
  | BinTree.leaf, _ => rfl
  | BinTree.node l r, a => by
      dsimp only [multi1, leafDepth]
      split
      · exact congrArg Nat.succ (multi1_eq_leafDepth l a)
      · exact congrArg Nat.succ (multi1_eq_leafDepth r (a - leafCount l))

/-- Exact 2-leaf multiproof saving law for any binary tree and any a < b < leafCount t:
    `multi2 t a b + (lcaDepthTree t a b + 2) = leafDepth t a + leafDepth t b`. -/
theorem binTree_multi2_saving_law :
    ∀ (t : BinTree) (a b : Nat), a < b -> b < leafCount t ->
      multi2 t a b + (lcaDepthTree t a b + 2) = leafDepth t a + leafDepth t b
  | BinTree.leaf, a, b, hab, hb =>
      False.elim (Nat.not_lt_zero a (Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ hb)))
  | BinTree.node l r, a, b, hab, hb => by
      dsimp only [multi2, lcaDepthTree, leafDepth, leafCount] at *
      by_cases hbl : b < leafCount l
      · have hal : a < leafCount l := Nat.lt_trans hab hbl
        rw [ite_true_pure hbl, ite_true_pure hbl, ite_true_pure hal, ite_true_pure hbl]
        have ih := binTree_multi2_saving_law l a b hab hbl
        exact Eq.trans (add2_rearrange _ _) (Eq.trans (congrArg (· + 2) ih) (add2_rhs_rearrange _ _))
      · rw [ite_false_pure hbl, ite_false_pure hbl, ite_false_pure hbl]
        by_cases hal : leafCount l ≤ a
        · have hnotal : ¬ (a < leafCount l) := Nat.not_lt_of_le hal
          rw [ite_true_pure hal, ite_true_pure hal, ite_false_pure hnotal]
          have hab' : a - leafCount l < b - leafCount l := sub_lt_sub_right_pure hal hab
          have hb' : b - leafCount l < leafCount r := sub_lt_right_of_lt_add_pure (Nat.le_of_not_lt hbl) hb
          have ih := binTree_multi2_saving_law r (a - leafCount l) (b - leafCount l) hab' hb'
          exact Eq.trans (add2_rearrange _ _) (Eq.trans (congrArg (· + 2) ih) (add2_rhs_rearrange _ _))
        · have ha_lt : a < leafCount l := Nat.lt_of_not_le hal
          rw [ite_false_pure hal, ite_false_pure hal, ite_true_pure ha_lt]
          rw [multi1_eq_leafDepth, multi1_eq_leafDepth, Nat.zero_add]
          exact add2_rhs_rearrange _ _

/-- Exact 3-leaf multiproof saving law for any binary tree and any a < b < c < leafCount t:
    `multi3 t a b c + (lcaDepthTree t a b + lcaDepthTree t b c + 4) = leafDepth t a + leafDepth t b + leafDepth t c`. -/
theorem binTree_multi3_saving_law :
    ∀ (t : BinTree) (a b c : Nat), a < b -> b < c -> c < leafCount t ->
      multi3 t a b c + (lcaDepthTree t a b + lcaDepthTree t b c + 4) =
      leafDepth t a + leafDepth t b + leafDepth t c
  | BinTree.leaf, a, b, c, hab, hbc, hc =>
      False.elim (Nat.not_lt_zero a (Nat.lt_of_lt_of_le (Nat.lt_trans hab hbc) (Nat.le_of_lt_succ hc)))
  | BinTree.node l r, a, b, c, hab, hbc, hc => by
      dsimp only [multi3, lcaDepthTree, leafDepth, leafCount] at *
      by_cases hcl : c < leafCount l
      · have hbl : b < leafCount l := Nat.lt_trans hbc hcl
        have hal : a < leafCount l := Nat.lt_trans hab hbl
        rw [ite_true_pure hcl, ite_true_pure hbl, ite_true_pure hcl,
            ite_true_pure hal, ite_true_pure hbl, ite_true_pure hcl]
        have ih := binTree_multi3_saving_law l a b c hab hbc hcl
        exact Eq.trans (add3_rearrange _ _ _) (Eq.trans (congrArg (· + 3) ih) (add3_rhs_rearrange _ _ _))
      · rw [ite_false_pure hcl, ite_false_pure hcl, ite_false_pure hcl]
        by_cases hal : leafCount l ≤ a
        · have hnotal : ¬ (a < leafCount l) := Nat.not_lt_of_le hal
          have hbl_ge : leafCount l ≤ b := Nat.le_of_lt (Nat.lt_of_le_of_lt hal hab)
          have hnotbl : ¬ (b < leafCount l) := Nat.not_lt_of_le hbl_ge
          rw [ite_true_pure hal, ite_false_pure hnotbl, ite_true_pure hal, ite_true_pure hbl_ge,
              ite_false_pure hnotal, ite_false_pure hnotbl]
          have hab' : a - leafCount l < b - leafCount l := sub_lt_sub_right_pure hal hab
          have hbc' : b - leafCount l < c - leafCount l := sub_lt_sub_right_pure hbl_ge hbc
          have hc' : c - leafCount l < leafCount r := sub_lt_right_of_lt_add_pure (Nat.le_of_not_lt hcl) hc
          have ih := binTree_multi3_saving_law r (a - leafCount l) (b - leafCount l) (c - leafCount l) hab' hbc' hc'
          exact Eq.trans (add3_rearrange _ _ _) (Eq.trans (congrArg (· + 3) ih) (add3_rhs_rearrange _ _ _))
        · have ha_lt : a < leafCount l := Nat.lt_of_not_le hal
          rw [ite_false_pure hal, ite_true_pure ha_lt]
          by_cases hbl : b < leafCount l
          · have hnotbl_ge : ¬ (leafCount l ≤ b) := Nat.not_le_of_gt hbl
            rw [ite_true_pure hbl, ite_true_pure hbl, ite_false_pure hnotbl_ge, ite_true_pure hbl]
            rw [multi1_eq_leafDepth]
            have ih2 := binTree_multi2_saving_law l a b hab hbl
            exact Eq.trans (add3_left2_rearrange _ _ _)
              (Eq.trans (congrArg (fun u => u + leafDepth r (c - leafCount l) + 3) ih2)
                (add3_rhs_rearrange _ _ _))
          · have hbl_ge : leafCount l ≤ b := Nat.le_of_not_lt hbl
            rw [ite_false_pure hbl, ite_false_pure hbl, ite_false_pure hal, ite_true_pure hbl_ge, ite_false_pure hbl]
            rw [multi1_eq_leafDepth]
            have hbc' : b - leafCount l < c - leafCount l := sub_lt_sub_right_pure hbl_ge hbc
            have hc' : c - leafCount l < leafCount r := sub_lt_right_of_lt_add_pure (Nat.le_of_not_lt hcl) hc
            have ih2 := binTree_multi2_saving_law r (b - leafCount l) (c - leafCount l) hbc' hc'
            exact Eq.trans (add3_right2_rearrange _ _ _)
              (Eq.trans (congrArg (fun u => leafDepth l a + u + 3) ih2)
                (add3_right2_rhs _ _ _))

/-! ### Part 2: Universal RFC 9162 {5, 7} Tri-Anchor Saving Dichotomy for ALL n >= 1 -/

def pow2 : Nat -> Nat
  | 0 => 1
  | k + 1 => pow2 k + pow2 k

theorem pow2_pos : ∀ (k : Nat), 1 ≤ pow2 k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (pow2_pos k) (Nat.le_add_right (pow2 k) (pow2 k))

theorem pow2_le_of_le : ∀ {i j : Nat}, i ≤ j -> pow2 i ≤ pow2 j
  | _, _, Nat.le.refl => Nat.le_refl _
  | _, _ + 1, Nat.le.step h => Nat.le_trans (pow2_le_of_le h) (Nat.le_add_right _ _)

theorem pow2_succ_le_of_lt {i j : Nat} (h : i < j) : pow2 i + pow2 i ≤ pow2 j :=
  pow2_le_of_le h

/-- Specification of RFC 9162 Section 2.1.1 split point: largest power of 2 strictly less than m. -/
def IsRfc9162Split (m s : Nat) : Prop :=
  ∃ j : Nat, s = pow2 j ∧ s < m ∧ m ≤ s + s

theorem isRfc9162Split_unique {m s1 s2 : Nat}
    (h1 : IsRfc9162Split m s1) (h2 : IsRfc9162Split m s2) : s1 = s2 := by
  rcases h1 with ⟨j1, rfl, hlt1, hle1⟩
  rcases h2 with ⟨j2, rfl, hlt2, hle2⟩
  by_cases hlt : j1 < j2
  · have hstep : pow2 j1 + pow2 j1 ≤ pow2 j2 := pow2_succ_le_of_lt hlt
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans hle1 hstep) hlt2)
  · by_cases hgt : j2 < j1
    · have hstep : pow2 j2 + pow2 j2 ≤ pow2 j1 := pow2_succ_le_of_lt hgt
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans hle2 hstep) hlt1)
    · have heq : j1 = j2 := Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
      exact congrArg pow2 heq

theorem split_pow2_succ (k : Nat) : IsRfc9162Split (pow2 (k + 1)) (pow2 k) :=
  ⟨k, rfl, Nat.lt_add_of_pos_right (pow2_pos k), Nat.le_refl (pow2 (k + 1))⟩

/-- Inductive characterization of LCA depth in an RFC 9162 Merkle tree on [lo, hi). -/
inductive Rfc9162LcaDepth : Nat -> Nat -> Nat -> Nat -> Nat -> Prop where
  | split {lo hi s a b : Nat} :
      IsRfc9162Split (hi - lo) s -> a < lo + s -> lo + s ≤ b ->
      Rfc9162LcaDepth lo hi a b 0
  | left {lo hi s a b d : Nat} :
      IsRfc9162Split (hi - lo) s -> a < lo + s -> b < lo + s ->
      Rfc9162LcaDepth lo (lo + s) a b d ->
      Rfc9162LcaDepth lo hi a b (d + 1)
  | right {lo hi s a b d : Nat} :
      IsRfc9162Split (hi - lo) s -> lo + s ≤ a -> lo + s ≤ b ->
      Rfc9162LcaDepth (lo + s) hi a b d ->
      Rfc9162LcaDepth lo hi a b (d + 1)

theorem rfc9162LcaDepth_unique {lo hi a b d1 d2 : Nat}
    (h1 : Rfc9162LcaDepth lo hi a b d1) (h2 : Rfc9162LcaDepth lo hi a b d2) : d1 = d2 := by
  induction h1 generalizing d2 with
  | split hs1 ha1 hb1 =>
      cases h2 with
      | split _ _ _ => rfl
      | left hs2 _ hb2 _ =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at hb1
          exact False.elim (Nat.not_lt_of_le hb1 hb2)
      | right hs2 ha2 _ _ =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at ha1
          exact False.elim (Nat.not_lt_of_le ha2 ha1)
  | left hs1 ha1 hb1 hsub1 ih =>
      cases h2 with
      | split hs2 _ hb2 =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at hb1
          exact False.elim (Nat.not_lt_of_le hb2 hb1)
      | left hs2 _ _ hsub2 =>
          have hseq := isRfc9162Split_unique hs1 hs2
          subst hseq
          exact congrArg Nat.succ (ih hsub2)
      | right hs2 ha2 _ _ =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at ha1
          exact False.elim (Nat.not_lt_of_le ha2 ha1)
  | right hs1 ha1 hb1 hsub1 ih =>
      cases h2 with
      | split hs2 ha2 _ =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at ha1
          exact False.elim (Nat.not_lt_of_le ha1 ha2)
      | left hs2 _ hb2 _ =>
          have hseq := isRfc9162Split_unique hs1 hs2
          rw [hseq] at hb1
          exact False.elim (Nat.not_lt_of_le hb1 hb2)
      | right hs2 _ _ hsub2 =>
          have hseq := isRfc9162Split_unique hs1 hs2
          subst hseq
          exact congrArg Nat.succ (ih hsub2)

theorem split_3n_le_4p (n k : Nat)
    (hlo : pow2 k ≤ n) (hle : 3 * n ≤ 4 * pow2 k) :
    IsRfc9162Split (3 * n) (pow2 (k + 1)) := by
  refine ⟨k + 1, rfl, ?_, ?_⟩
  · have hp : 1 ≤ pow2 k := pow2_pos k
    have h1 : pow2 k + pow2 k < pow2 k + pow2 k + pow2 k := Nat.lt_add_of_pos_right hp
    have h3p : pow2 k + pow2 k + pow2 k = 3 * pow2 k := by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
    have hmono : 3 * pow2 k ≤ 3 * n := Nat.mul_le_mul_left 3 hlo
    exact Nat.lt_of_lt_of_le (h3p ▸ h1) hmono
  · have h4p : 4 * pow2 k = pow2 (k + 1) + pow2 (k + 1) := by
      dsimp only [pow2]
      rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_assoc]
    exact h4p ▸ hle

theorem split_3n_gt_4p (n k : Nat)
    (hhi : n < pow2 (k + 1)) (hgt : 4 * pow2 k < 3 * n) :
    IsRfc9162Split (3 * n) (pow2 (k + 2)) := by
  refine ⟨k + 2, rfl, ?_, ?_⟩
  · have h4p : 4 * pow2 k = pow2 (k + 2) := by
      dsimp only [pow2]
      rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_assoc]
    exact h4p ▸ hgt
  · have h3n_le : 3 * n ≤ 3 * pow2 (k + 1) := Nat.mul_le_mul_left 3 (Nat.le_of_lt hhi)
    have h6_le_8 : 3 * pow2 (k + 1) ≤ pow2 (k + 2) + pow2 (k + 2) := by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
      have hsub : pow2 (k + 1) ≤ pow2 (k + 1) + pow2 (k + 1) := Nat.le_add_right _ _
      exact Nat.add_le_add_left hsub (pow2 (k + 1) + pow2 (k + 1))
    exact Nat.le_trans h3n_le h6_le_8

theorem anchor_case_le_4p (n k : Nat)
    (hlo : pow2 k ≤ n) (hhi : n < pow2 (k + 1)) (hle : 3 * n ≤ 4 * pow2 k) :
    Rfc9162LcaDepth 0 (3 * n) n (2 * n) 0 ∧ Rfc9162LcaDepth 0 (3 * n) 0 n 1 := by
  have hsp : IsRfc9162Split (3 * n - 0) (pow2 (k + 1)) := by
    rw [Nat.sub_zero]
    exact split_3n_le_4p n k hlo hle
  have h2n_ge : 0 + pow2 (k + 1) ≤ 2 * n := by
    rw [Nat.zero_add]
    dsimp only [pow2]
    rw [Nat.two_mul]
    exact Nat.add_le_add hlo hlo
  have hn_lt : n < 0 + pow2 (k + 1) := by rw [Nat.zero_add]; exact hhi
  have h0_lt : 0 < 0 + pow2 (k + 1) := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (pow2_pos (k + 1))
  have h0_lt_p : 0 < 0 + pow2 k := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (pow2_pos k)
  have hn_ge_p : 0 + pow2 k ≤ n := by rw [Nat.zero_add]; exact hlo
  have hsp_left : IsRfc9162Split (0 + pow2 (k + 1) - 0) (pow2 k) := by
    rw [Nat.zero_add, Nat.sub_zero]
    exact split_pow2_succ k
  exact ⟨Rfc9162LcaDepth.split hsp hn_lt h2n_ge,
         Rfc9162LcaDepth.left hsp h0_lt hn_lt (Rfc9162LcaDepth.split hsp_left h0_lt_p hn_ge_p)⟩

theorem anchor_case_gt_4p (n k : Nat)
    (hlo : pow2 k ≤ n) (hhi : n < pow2 (k + 1)) (hgt : 4 * pow2 k < 3 * n) :
    Rfc9162LcaDepth 0 (3 * n) n (2 * n) 1 ∧ Rfc9162LcaDepth 0 (3 * n) 0 n 2 := by
  have hsp : IsRfc9162Split (3 * n - 0) (pow2 (k + 2)) := by
    rw [Nat.sub_zero]
    exact split_3n_gt_4p n k hhi hgt
  have h2n_lt : 2 * n < 0 + pow2 (k + 2) := by
    rw [Nat.zero_add, Nat.two_mul]
    dsimp only [pow2]
    exact Nat.add_lt_add hhi hhi
  have hn_lt_4p : n < 0 + pow2 (k + 2) :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (pow2_pos k) hlo))) (by rw [Nat.two_mul]; exact Nat.le_refl _)) h2n_lt
  have h0_lt_4p : 0 < 0 + pow2 (k + 2) := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (pow2_pos (k + 2))
  have hsp2 : IsRfc9162Split (0 + pow2 (k + 2) - 0) (pow2 (k + 1)) := by
    rw [Nat.zero_add, Nat.sub_zero]
    exact split_pow2_succ (k + 1)
  have hn_lt_2p : n < 0 + pow2 (k + 1) := by rw [Nat.zero_add]; exact hhi
  have h2n_ge_2p : 0 + pow2 (k + 1) ≤ 2 * n := by
    rw [Nat.zero_add]
    dsimp only [pow2]
    rw [Nat.two_mul]
    exact Nat.add_le_add hlo hlo
  have h0_lt_2p : 0 < 0 + pow2 (k + 1) := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (pow2_pos (k + 1))
  have hsp1 : IsRfc9162Split (0 + pow2 (k + 1) - 0) (pow2 k) := by
    rw [Nat.zero_add, Nat.sub_zero]
    exact split_pow2_succ k
  have h0_lt_p : 0 < 0 + pow2 k := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (pow2_pos k)
  have hn_ge_p : 0 + pow2 k ≤ n := by rw [Nat.zero_add]; exact hlo
  exact ⟨Rfc9162LcaDepth.left hsp hn_lt_4p h2n_lt (Rfc9162LcaDepth.split hsp2 hn_lt_2p h2n_ge_2p),
         Rfc9162LcaDepth.left hsp h0_lt_4p hn_lt_4p
           (Rfc9162LcaDepth.left hsp2 h0_lt_2p hn_lt_2p
             (Rfc9162LcaDepth.split hsp1 h0_lt_p hn_ge_p))⟩

/-- Every positive integer n >= 1 lies in a unique dyadic bracket [pow2 k, pow2 (k+1)). -/
theorem exists_dyadic_bracket : ∀ (n : Nat), 1 ≤ n -> ∃ k : Nat, pow2 k ≤ n ∧ n < pow2 (k + 1)
  | 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 1, _ => ⟨0, Nat.le_refl 1, Nat.lt_succ_self 1⟩
  | n + 2, _ => by
      have ih := exists_dyadic_bracket (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      rcases ih with ⟨k, hlo, hhi⟩
      by_cases hlt : n + 2 < pow2 (k + 1)
      · exact ⟨k, Nat.le_trans hlo (Nat.le_succ _), hlt⟩
      · have heq : pow2 (k + 1) = n + 2 := Nat.le_antisymm (Nat.le_of_not_lt hlt) hhi
        refine ⟨k + 1, ?_, ?_⟩
        · rw [heq]; exact Nat.le_refl _
        · rw [← heq]; exact Nat.lt_add_of_pos_right (pow2_pos (k + 1))

/-- Universal {5, 7} Tri-Anchor Saving Theorem (for ALL n >= 1):
    For any n >= 1, with dyadic bracket pow2 k <= n < 2 * pow2 k, the unique RFC 9162
    anchor saving `d01 + d12 + 4` equals 5 iff `3 * n <= 4 * pow2 k`, and 7 otherwise. -/
theorem universal_tri_anchor_5_7_dichotomy (n k d01 d12 : Nat)
    (hlo : pow2 k ≤ n) (hhi : n < pow2 (k + 1))
    (h01 : Rfc9162LcaDepth 0 (3 * n) 0 n d01)
    (h12 : Rfc9162LcaDepth 0 (3 * n) n (2 * n) d12) :
    d01 + d12 + 4 = if 3 * n ≤ 4 * pow2 k then 5 else 7 := by
  by_cases hle : 3 * n ≤ 4 * pow2 k
  · rw [ite_true_pure hle]
    have h := anchor_case_le_4p n k hlo hhi hle
    have hd12 : d12 = 0 := rfc9162LcaDepth_unique h12 h.1
    have hd01 : d01 = 1 := rfc9162LcaDepth_unique h01 h.2
    rw [hd01, hd12]
  · rw [ite_false_pure hle]
    have hgt : 4 * pow2 k < 3 * n := Nat.lt_of_not_le hle
    have h := anchor_case_gt_4p n k hlo hhi hgt
    have hd12 : d12 = 1 := rfc9162LcaDepth_unique h12 h.1
    have hd01 : d01 = 2 := rfc9162LcaDepth_unique h01 h.2
    rw [hd01, hd12]

#print axioms multi1_eq_leafDepth
#print axioms binTree_multi2_saving_law
#print axioms binTree_multi3_saving_law
#print axioms isRfc9162Split_unique
#print axioms rfc9162LcaDepth_unique
#print axioms anchor_case_le_4p
#print axioms anchor_case_gt_4p
#print axioms exists_dyadic_bracket
#print axioms universal_tri_anchor_5_7_dichotomy

end VaiegTriAnchorTheorem
