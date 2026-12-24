/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dTerm
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The case split of f3d: soundness

`dZone_sound`: if the check of all orders is true for a table of configurations, then for all
positive parameters there is a decomposition of `dSharp` (one of `dPats`) such that every piece has
a configuration in the table for which the parameters are in its region (`DAt`).
`dSharp_eq_sum` is the decomposition.
-/

public section

namespace QED.ThreeLoopE.SetEF3d

open SetEPC

/-! ### The decompositions -/

/-- The sign of a term. -/
@[expose] def dSgn : DForest → ℂ
  | .one | .pa | .qa => 1
  | .a | .p | .q => -1

/-- The value of a piece, without the powers of the parameters. -/
@[expose] noncomputable def dPc (d : ℂ) (α : Fin 8 → ℝ) : DPiece → ℂ
  | (X, none) => dVal X d α
  | (X, some Y) => dVal X d α - dVal (dJoin X Y) d α

/-- **The decompositions of the subtracted density.** -/
theorem dSharp_eq_sum {l : List DPiece} (hl : l ∈ dPats) (d : ℂ) (α : Fin 8 → ℝ) :
    dSharp d α = (∏ i, (α i : ℂ) ^ (dNu i - 1)) *
      (l.map fun p => dSgn p.1 * dPc d α p).sum := by
  simp only [dSharp, dTerm_eq]
  generalize ∏ i, (α i : ℂ) ^ (dNu i - 1) = q
  simp only [dPats, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dPatA, dPatS, dPatF, dPatG, dPatH, dPc, dSgn, dJoin] <;> ring

/-! ### One configuration in one order -/

/-- The parameters are in the region of the configuration `c`. -/
structure DAt (c : ℕ) (α : Fin 8 → ℝ) : Prop where
  bit : ∀ e r, dBit c e r = true → α e ≤ α (dBe c r)
  le₀₁ : α (dBe c 1) ≤ α (dBe c 0)
  le₁₂ : α (dBe c 2) ≤ α (dBe c 1)
  crit : PCrit (dCr c) (dO c) (dI c) fun r => Real.log (α (dBe c r))

theorem dAll_iff {p : Fin 8 → Bool} : dAll p = true ↔ ∀ e, p e = true := by
  simp [dAll, Fin.forall_fin_succ]

private theorem gap_nonneg {x : Fin 3 → ℝ} (h1 : x 1 ≤ x 0) (h2 : x 2 ≤ x 1) {o i : Fin 3}
    (h : o ≤ i) : 0 ≤ pGap x o i := by
  have hx : x i ≤ x o := by
    fin_cases o <;> fin_cases i <;> simp at h ⊢ <;> first | assumption | exact h2.trans h1
  unfold pGap; linarith [min_le_min_right 0 hx]

theorem dUse_sound {rep : Fin 8 → Fin 8} {rk : Fin 8 → ℕ} {i j k : Fin 8} {c : ℕ}
    {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e)
    (hrk : ∀ e f, rep f = f → rk f ≤ rk e → α e ≤ α f)
    (h : dUse rep rk (decide (α k * α i ≤ α j ^ 2)) i j k c = true) : DAt c α := by
  simp only [dUse, Bool.and_eq_true, pAll_iff, dAll_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have bit : ∀ e r, dBit c e r = true → α e ≤ α (dBe c r) := fun e r hb =>
    hrk _ _ (h1 r) ((h5 e r).resolve_left (by rw [hb]; simp))
  have l1 := hrk _ _ (h1 0) h3
  have l2 := hrk _ _ (h1 1) h4
  have L : ∀ {a b : Fin 8}, α a ≤ α b → Real.log (α a) ≤ Real.log (α b) := fun h =>
    Real.log_le_log (hα _) h
  have m0 : 0 ≤ max (Real.log (α (dBe c 0))) 0 := le_max_right _ _
  have hg := gap_nonneg (x := fun r => Real.log (α (dBe c r))) (L l1) (L l2) h2
  have reg : ∀ {u v}, dReg i j k u v c = true → i = dBe c 0 ∧ j = dBe c 1 ∧ k = dBe c 2 ∧
      dO c = u ∧ dI c = v := fun h => by
    simp only [dReg, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.symm, h.1.1.1.2.symm, h.1.1.2.symm, h.1.2, h.2⟩
  have hnr : ∀ {a b c' : Fin 8}, α a * α b ≤ α c' ^ 2 ↔
      Real.log (α a) + Real.log (α b) ≤ 2 * Real.log (α c') := fun {a b c'} => by
    rw [← Real.log_mul (hα a).ne' (hα b).ne', show 2 * Real.log (α c') = Real.log (α c' ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log_iff (mul_pos (hα a) (hα b)) (pow_pos (hα c') 2)).symm
  simp only [dRay, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h6
  have cov : ∀ {p : Fin 8 → Bool}, (dAll fun g => !p g) = false → ∃ g, p g = true := fun h => by
    by_contra hc
    push Not at hc
    rw [dAll_iff.2 fun g => by simpa using hc g] at h
    exact absurd h (by simp)
  refine ⟨bit, l1, l2, fun t ht => ?_⟩
  fin_cases t
  · simp [dCr] at ht
  · change c.testBit 9 = true at ht
    rcases h6.1 with (h | h) | ⟨hn, h⟩
    · rw [ht] at h; simp at h
    · obtain ⟨g, hg'⟩ := cov h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at hg'
      obtain ⟨⟨⟨q1, -⟩, q2⟩, q3⟩ := hg'
      have e1 : α (dBe c 0) ≤ α g := hrk _ _ q1 q3
      have e2 : α g ≤ α (dBe c 1) := q2.elim (bit g 1) fun h => (bit g 2 h).trans l2
      have e3 : α (dBe c 1) = α (dBe c 0) := le_antisymm l1 (e1.trans e2)
      simp only [pStep, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e3, sub_self]
      exact add_nonneg hg m0
    · obtain ⟨rfl, rfl, rfl, ho, hi⟩ := reg h
      have hn := hnr.1 hn
      have a1 := L l1; have a2 := L l2
      simp only [ho, hi, pStep, pGap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      generalize Real.log (α (dBe c 0)) = x0 at *
      generalize Real.log (α (dBe c 1)) = x1 at *
      generalize Real.log (α (dBe c 2)) = x2 at *
      rcases le_total x0 0 with b0 | b0 <;> rcases le_total x1 0 with b1 | b1 <;>
        rcases le_total x2 0 with b2 | b2 <;> simp only [min_eq_left, min_eq_right, max_eq_left,
          max_eq_right, b0, b1, b2] <;> linarith
  · change c.testBit 10 = true at ht
    rcases h6.2 with (h | h) | ⟨hn, h⟩
    · rw [ht] at h; simp at h
    · obtain ⟨g, hg'⟩ := cov h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at hg'
      obtain ⟨⟨⟨⟨q1, -⟩, -⟩, q2⟩, q3⟩ := hg'
      have e1 : α (dBe c 1) ≤ α g := q3.elim (fun h => l1.trans (hrk _ _ q1 h)) (hrk _ _ q1)
      have e3 : α (dBe c 2) = α (dBe c 1) := le_antisymm l2 (e1.trans (bit g 2 q2))
      simp only [pStep, Fin.reduceFinMk, Matrix.cons_val, e3, sub_self]
      exact add_nonneg hg m0
    · obtain ⟨rfl, rfl, rfl, ho, hi⟩ := reg h
      have hn := not_le.1 (mt hnr.2 hn)
      have a1 := L l1; have a2 := L l2
      simp only [ho, hi, pStep, pGap, Fin.reduceFinMk, Matrix.cons_val]
      generalize Real.log (α (dBe c 0)) = x0 at *
      generalize Real.log (α (dBe c 1)) = x1 at *
      generalize Real.log (α (dBe c 2)) = x2 at *
      rcases le_total x0 0 with b0 | b0 <;> rcases le_total x1 0 with b1 | b1 <;>
        rcases le_total x2 0 with b2 | b2 <;> simp only [min_eq_left, min_eq_right, max_eq_left,
          max_eq_right, b0, b1, b2] <;> linarith

/-! ### The order of the parameters -/

/-- Earlier elements of a sorted list are larger. -/
theorem le_of_idxOf {α : Fin 8 → ℝ} {o : List (Fin 8)} (h : o.Pairwise fun a b => α b ≤ α a)
    {u v : Fin 8} (hu : u ∈ o) (hv : v ∈ o) (huv : o.idxOf u ≤ o.idxOf v) : α v ≤ α u := by
  have h1 := List.idxOf_lt_length_iff.2 hu
  have h2 := List.idxOf_lt_length_iff.2 hv
  rcases huv.eq_or_lt with h3 | h3
  · have : u = v := by
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
    rw [this]
  · have := List.pairwise_iff_getElem.1 h _ _ h1 h2 h3
    rwa [List.getElem_idxOf h1, List.getElem_idxOf h2] at this

variable {tab : DForest → Option DBlk → List ℕ}

theorem dFit_sound {rep : Fin 8 → Fin 8} {o : List (Fin 8)} {rk : Fin 8 → ℕ} {i j k : Fin 8}
    {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e)
    (hrk : ∀ e f, rep f = f → rk f ≤ rk e → α e ≤ α f) {l : List DPiece}
    (h : dFit tab rep o rk (decide (α k * α i ≤ α j ^ 2)) i j k l = true) :
    ∀ p ∈ l, ∃ c ∈ tab p.1 p.2, DAt c α := fun p hp => by
  have h1 := List.all_eq_true.1 h p hp
  simp only [List.any_eq_true, Bool.and_eq_true] at h1
  obtain ⟨c, hc, -, h2⟩ := h1
  exact ⟨c, hc, dUse_sound hα hrk h2⟩

/-- **The case split.** -/
theorem dZone_sound (h : ∀ s₁ ∈ [(0 : Fin 8), 3], ∀ s₂ ∈ [(1 : Fin 8), 7], ∀ o ∈ dOrd s₁ s₂,
    dZone tab s₁ s₂ o = true) {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e) :
    ∃ l ∈ dPats, ∀ p ∈ l, ∃ c ∈ tab p.1 p.2, DAt c α := by
  obtain ⟨s₁, m₁, a0, a3⟩ : ∃ s₁ ∈ [(0 : Fin 8), 3], α 0 ≤ α s₁ ∧ α 3 ≤ α s₁ := by
    rcases le_total (α 0) (α 3) with h | h
    exacts [⟨3, by simp, h, le_rfl⟩, ⟨0, by simp, le_rfl, h⟩]
  obtain ⟨s₂, m₂, a1, a7⟩ : ∃ s₂ ∈ [(1 : Fin 8), 7], α 1 ≤ α s₂ ∧ α 7 ≤ α s₂ := by
    rcases le_total (α 1) (α 7) with h | h
    exacts [⟨7, by simp, h, le_rfl⟩, ⟨1, by simp, le_rfl, h⟩]
  let r : Fin 8 → Fin 8 → Prop := fun a b => α b ≤ α a
  have : Std.Total r := ⟨fun a b => le_total (α b) (α a)⟩
  have : IsTrans (Fin 8) r := ⟨fun a b c h1 h2 => le_trans h2 h1⟩
  have : DecidableRel r := fun _ _ => Classical.propDecidable _
  obtain ⟨o, ho, hs⟩ : ∃ o : List (Fin 8), o.Perm [s₁, s₂, 4, 5, 6, 2] ∧
      o.Pairwise fun a b => α b ≤ α a :=
    ⟨_, List.perm_insertionSort r _, List.pairwise_insertionSort r _⟩
  have hz := h s₁ m₁ s₂ m₂ o (List.mem_permutations'.2 ho)
  have hrep : ∀ e, α e ≤ α (dRep s₁ s₂ e) ∧ dRep s₁ s₂ e ∈ o := fun e => by
    rw [ho.mem_iff]
    fin_cases e <;> simp [dRep, a0, a1, a3, a7]
  have hrk : ∀ e f, dRep s₁ s₂ f = f → dRk s₁ s₂ o f ≤ dRk s₁ s₂ o e → α e ≤ α f :=
    fun e f hf hle => by
      have hm := (hrep f).2
      rw [hf] at hm
      rw [dRk, dRk, hf] at hle
      exact (hrep e).1.trans (le_of_idxOf hs hm (hrep e).2 hle)
  unfold dZone at hz
  generalize dNth o [s₁, s₂, 4] 0 = i at hz
  generalize dNth o [s₁, s₂, 4] 1 = j at hz
  generalize dNth o [2, 5, 6] 0 = k at hz
  have F := fun l => dFit_sound (tab := tab) (o := o) (i := i) (j := j) (k := k) (l := l) hα hrk
  have mem : ∀ s, dPatF s ∈ dPats ∧ dPatG s ∈ dPats ∧ dPatH s ∈ dPats := fun s => by
    cases s <;> simp [dPats]
  have mA : dPatA ∈ dPats := by simp [dPats]
  have mS : dPatS ∈ dPats := by simp [dPats]
  simp only at hz
  generalize hn : decide (α k * α i ≤ α j ^ 2) = near at F
  split_ifs at hz with c1 c2 c3 <;> simp only [Bool.and_eq_true, Bool.or_eq_true] at hz <;>
    cases near
  · rcases hz.2 with h | h
    exacts [⟨_, mA, F _ h.2⟩, ⟨_, (mem _).1, F _ h⟩]
  · exact ⟨_, mA, F _ hz.1⟩
  · exact ⟨_, mS, F _ hz.2⟩
  · exact ⟨_, mS, F _ hz.1⟩
  · exact ⟨_, (mem _).2.1, F _ hz.2⟩
  · exact ⟨_, (mem _).2.1, F _ hz.1⟩
  · exact ⟨_, (mem _).2.2, F _ hz.2⟩
  · exact ⟨_, (mem _).2.2, F _ hz.1⟩

end QED.ThreeLoopE.SetEF3d
