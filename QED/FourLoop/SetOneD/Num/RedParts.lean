/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The four sums in terms of the masters: the general step

A sum is given as a combination of the values of the old labels and of values at rest, with
factored denominators (`rows`). `part_row`: if the kernel check `linK` of `partItems` passes,
the sum is the combination of the masters with the coefficients of the row `w` of `P`.

An index from `2^45` on stands for a value at rest (`allVal`).
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The offset of the indices of values at rest. -/
def restOff : ℕ := 2 ^ 45

/-- The value of an index: a value of a label at `s`, with a factor `2` for each numerator, or a
value at rest. -/
noncomputable def allVal (d s : ℝ) (κ : ℕ) : ℝ :=
  if κ < restOff then 2 ^ Rel.deg (Rel.unpack Rel.sectors κ) * pval d s κ
  else Point.val ⟨Rel.unpack Rel.sectors (κ - restOff), true⟩ d s

/-- The coefficient of the master `a` in the sum `w`. -/
def sumE (w a : ℕ) : Ent := (sums.getD w []).getD a .o

/-- The relation of a point at rest is empty. -/
def restAt (b : ℕ) : Rcomb := ⟨restOff + masterKeys.getD b 0, 1, [], []⟩

/-- The terms of the masters in the row `w`, times the denominator `q`. -/
noncomputable def masterItems (q : Fc) (w : ℕ) : List (Mt × Row) :=
  ((List.range 36).flatMap fun b => tailItems q (scale.getD b 0) (sumE w b) (relAt b)) ++
    (tailItems q 0 (sumE w 36) (restAt 36) ++ tailItems q 0 (sumE w 37) (restAt 37))

/-- The combination of the row `w`. Each member of `rows` is an integer with a combination and its
denominator. -/
noncomputable def partItems (q : Fc) (w : ℕ) (rows : List (ℤ × Rcomb)) : List (Mt × Row) :=
  (rows.map fun r => ((q.cut r.2.den).mt r.1 pOne [[1]], r.2.E)) ++ masterItems q w

/-- The denominators of the row `w` divide `q`. -/
noncomputable def masterOk (q : Fc) (w : ℕ) : Bool :=
  (List.range 38).all fun b => (sumE w b).num.isEmpty || q.dvd (sumE w b).den

/-- The denominators divide the common denominator `q`. -/
noncomputable def partOk (q : Fc) (w : ℕ) (rows : List (ℤ × Rcomb)) : Bool :=
  (rows.all fun r => q.dvd r.2.den) && masterOk q w

/-- The value of the sum. -/
noncomputable def rowsVal (rows : List (ℤ × Rcomb)) (d s : ℝ) : ℝ :=
  (rows.map fun r => (r.1 : ℝ) * (r.2.E.val d s (allVal d s) / r.2.den.val d s)).sum

theorem sums_length : ∀ r ∈ sums, ∀ E ∈ r, E.exp.length ≤ 16 := by decide +kernel

/-- An index for a value of a label without numerators at `s`. -/
def IsPlain (κ : ℕ) : Prop := κ < restOff ∧ Rel.deg (Rel.unpack Rel.sectors κ) = 0

instance (κ : ℕ) : Decidable (IsPlain κ) := inferInstanceAs (Decidable (_ ∧ _))

theorem IsPlain.val {κ : ℕ} (h : IsPlain κ) (d s : ℝ) : allVal d s κ = pval d s κ := by
  rw [allVal, ite_eq_left h.1, h.2, pow_zero, one_mul]

theorem relAt_small : ∀ b < 36, IsPlain (relAt b).key ∧ ∀ p ∈ (relAt b).E, IsPlain p.1 := by
  decide +kernel

theorem relAt_all {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) {b : ℕ}
    (hb : b < 36) : (relAt b).E.val d s (allVal d s) = 0 := by
  rw [← relAt_zero hd hs b, Row.val, Row.val]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [((relAt_small b hb).2 p hp).val]

theorem rows_sum {q : Fc} {rows : List (ℤ × Rcomb)} (h : ∀ r ∈ rows, q.dvd r.2.den = true)
    {d s : ℝ} (hq : q.val d s ≠ 0) :
    sumI (rows.map fun r => ((q.cut r.2.den).mt r.1 pOne [[1]], r.2.E)) d s (allVal d s) =
      q.val d s * rowsVal rows d s := by
  induction rows with
  | nil => simp [sumI, rowsVal]
  | cons r l ih =>
    have h3 := Fc.cut_mul (h r List.mem_cons_self) d s
    have h4 : r.2.den.val d s ≠ 0 := fun h => hq (by rw [← h3, h, mul_zero])
    have h5 : rowsVal (r :: l) d s =
      r.1 * (r.2.E.val d s (allVal d s) / r.2.den.val d s) + rowsVal l d s := by simp [rowsVal]
    rw [List.map_cons, sumI_cons, ih fun r hr => h r (List.mem_cons_of_mem _ hr), Fc.mt_val,
      pOne_val, unit_val, h5, ← h3]
    field_simp

/-- The masters without the points at rest. -/
theorem point_val (ρ : ℝ → ℝ) (z d s : ℝ) (b : Fin 38) (hb : (b : ℕ) < 36) :
    ((reduction ρ z).point b).val d s = allVal d s (relAt b).key := by
  rw [(relAt_small b hb).1.val]
  change Point.val ⟨Rel.unpack Rel.sectors (masterKeys.getD b 0), decide (36 ≤ (b : ℕ))⟩ d s = _
  rw [masterKeys_eq b hb, decide_eq_false (not_le.2 hb)]
  rfl

/-- The points at rest. -/
theorem point_rest (ρ : ℝ → ℝ) (z d s : ℝ) (b : Fin 38) (hb : 36 ≤ (b : ℕ)) :
    ((reduction ρ z).point b).val d s = allVal d s (restAt b).key := by
  have h : ¬ restOff + masterKeys.getD b 0 < restOff := by omega
  rw [allVal, restAt, ite_eq_right h, Nat.add_sub_cancel_left]
  change Point.val ⟨Rel.unpack Rel.sectors (masterKeys.getD b 0), decide (36 ≤ (b : ℕ))⟩ d s = _
  rw [decide_eq_true hb]

/-- **A sum in terms of the masters**: `items` is the sum `F` times `q`. -/
theorem part_items (ρ : ℝ → ℝ) (z : ℝ) {W D : ℕ} {T : T} {q : Fc} {items : List (Mt × Row)}
    (w : Fin 4) (hc : linK W D T fac₂ (items ++ masterItems q w) = true) (hk : masterOk q w = true)
    {d s F : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (hq : q.val d s ≠ 0)
    (h : sumI items d s (allVal d s) = q.val d s * F) :
    F = ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  have h1 : sumI (items ++ masterItems q w) d s (allVal d s) = 0 := linK_ok hc d s _
  rw [masterOk] at hk
  have h2 : ∀ b < 38, _ := fun b hb => List.all_eq_true.1 hk b (List.mem_range.2 hb)
  have h3 : ∀ b < 38, (sumE w b).exp.length ≤ 16 := fun b _ => length_getD sums_length w b
  rw [sumI_append, h, masterItems, sumI_append, sumI_append, sumI_flatMap,
    tailItems_sum (h3 36 (by norm_num)) (h2 36 (by norm_num)) (Row.val_nil _ _ _) hq,
    tailItems_sum (h3 37 (by norm_num)) (h2 37 (by norm_num)) (Row.val_nil _ _ _) hq,
    Finset.sum_congr rfl fun b hb => tailItems_sum (h3 b ((Finset.mem_range.1 hb).trans
      (by norm_num))) (h2 b ((Finset.mem_range.1 hb).trans (by norm_num))) (relAt_all hd hs
        (Finset.mem_range.1 hb)) hq, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
  have h4 : ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s =
      ∑ b ∈ Finset.range 36, (d - 4) ^ scale.getD b 0 * (sumE w b).val fac (d - 4) s *
        allVal d s (relAt b).key + ((d - 4) ^ 0 * (sumE w 36).val fac (d - 4) s *
          allVal d s (restAt 36).key + (d - 4) ^ 0 * (sumE w 37).val fac (d - 4) s *
            allVal d s (restAt 37).key) := by
    have h5 : ∀ b : Fin 38, (reduction ρ z).P d s w b * ((reduction ρ z).point b).val d s =
        (fun b : ℕ => (d - 4) ^ scale.getD b 0 * (sumE w b).val fac (d - 4) s *
          allVal d s (if b < 36 then (relAt b).key else (restAt b).key)) b := by
      intro b
      by_cases hb : (b : ℕ) < 36
      · rw [point_val ρ z d s b hb]; simp only [hb, ite_true]; rfl
      · rw [point_rest ρ z d s b (not_lt.1 hb)]; simp only [hb, ite_false]; rfl
    refine (Finset.sum_congr rfl fun b _ => h5 b).trans ?_
    refine (Fin.sum_univ_eq_sum_range (fun b : ℕ => (d - 4) ^ scale.getD b 0 *
      (sumE w b).val fac (d - 4) s *
        allVal d s (if b < 36 then (relAt b).key else (restAt b).key)) 38).trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine congrArg₂ _ (Finset.sum_congr rfl fun b hb => ?_) ?_
    · simp only [Finset.mem_range.1 hb, ite_true]
    · rw [scale_rest 36 (by norm_num) le_rfl, scale_rest 37 (by norm_num) (by norm_num)]
      simp
  rw [h4]
  refine mul_left_cancel₀ hq ?_
  linear_combination h1

/-- **A sum in terms of the masters**, from a combination with denominators. -/
theorem part_row (ρ : ℝ → ℝ) (z : ℝ) {W D : ℕ} {T : T} {q : Fc} {rows : List (ℤ × Rcomb)}
    (w : Fin 4) (hc : linK W D T fac₂ (partItems q w rows) = true) (hk : partOk q w rows = true)
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (hq : q.val d s ≠ 0) :
    rowsVal rows d s =
      ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  rw [partOk, Bool.and_eq_true] at hk
  exact part_items ρ z w hc hk.2 hd hs hq (rows_sum (List.all_eq_true.1 hk.1) hq)

end QED.FourLoop.QuenchedLoop.Num.Red
