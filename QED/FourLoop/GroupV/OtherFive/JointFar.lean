/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointBasisBounds
public import QED.FourLoop.GroupV.OtherFive.JointInfinity

/-!
# The constants that can contribute at the far end

Only five positions besides the tadpole product can have a nonzero
constant. We can use the bounds at one for all five, or prove narrower
intervals just for those with nonzero weight.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- Indices of the five constants other than the tadpole product. -/
def extra : Finset (Fin 857) := {1, 11, 67, 68, 134}

/-- The proposed exact part of the endpoint uses only the tadpole product. -/
def base (i : Fin 857) : ℚ := if i = 0 then 1 / 16 else 0

/-- All the other constants are explicitly known. -/
theorem known_extra : ∀ i, known i = if i ∈ extra then none else some (base i) := by
  decide +kernel

/-- A specified interval on each extra position. The values off those positions are ignored. -/
def centre (a : Fin 857 → ℚ) (i : Fin 857) : ℚ := if i ∈ extra then a i else base i

/-- Only the extra constants can charge the error budget. -/
def rad (b : Fin 857 → ℚ) (i : Fin 857) : ℚ := if i ∈ extra then b i else 0

/-- At extra places the function at one is the constant to enclose. -/
theorem extra_value {i : Fin 857} (h : i ∈ extra) : constant i = model.value 1 i := by
  have hc : OtherFive.fnCst i = true := by
    have hk := known_extra i
    rw [ite_eq_left h, known] at hk
    cases hh : OtherFive.fnCst i with
    | true => rfl
    | false => rw [hh] at hk; simp at hk
  rw [constant, hc, Bool.cond_true, value_pos i one_pos, OtherFive.fnT_const hc zero_le_one]

/-- Only these six places require checks of the collected weights. -/
def active : Finset (Fin 857) := insert 0 extra

/-- Discard all other weights before doing any arithmetic with the actual numbers. -/
theorem active_only (w : Fin 857 → ℚ) :
    ∑ i, (w i : ℝ) * constant i = ∑ i ∈ active, (w i : ℝ) * constant i := by
  symm
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  have h0 : i ≠ 0 := fun h => hi (mem_insert.2 (Or.inl h))
  have he : i ∉ extra := fun h => hi (mem_insert.2 (Or.inr h))
  have h : known i = some 0 := by
    rw [known_extra, ite_eq_right he, base, ite_eq_right h0]
  rw [(infinity i).eq 0 h, Rat.cast_zero, mul_zero]

/-- Exact formula, allowing cancellation among the five terms even when none
of the individual values is known to high precision. -/
theorem collect (w : Fin 857 → ℚ) :
    ∑ i, (w i : ℝ) * constant i =
      (w 0 : ℝ) / 16 + ∑ i ∈ extra, (w i : ℝ) * G 1 i := by
  have h0 : constant 0 = 1 / 16 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (infinity 0).eq (1 / 16) (by decide +kernel)
  rw [active_only, active, sum_insert (by decide), h0, ← mul_div_assoc, mul_one]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [extra_value hi, value_pos i one_pos]
  rfl

/-- If the final weights are rounded, check only the six active ones.
For an uncertain constant either the stored weight or its error may force
an interval to be supplied. -/
theorem six_rounded {W w η a b : Fin 857 → ℚ} {u κ : ℚ}
    (hw : ∀ i ∈ active, |W i - w i| ≤ η i)
    (hv : ∀ i ∈ extra, w i ≠ 0 ∨ η i ≠ 0 → |G 1 i - a i| ≤ b i)
    (hc : ∑ i ∈ active, (|w i| * rad b i + η i * (|centre a i| + rad b i)) +
      |∑ i ∈ active, w i * centre a i - u| ≤ κ) :
    |∑ i, (W i : ℝ) * constant i - u| ≤ κ := by
  rw [active_only]
  refine QED.FourLoop.Passage.abs_sum_mul_sub_le hw ?_ hc
  intro i _ hi
  by_cases he : i ∈ extra
  · rw [centre, rad, ite_eq_left he, ite_eq_left he, extra_value he, value_pos i one_pos]
    exact hv i he hi
  · have ht := (infinity i).eq (base i) (by rw [known_extra, ite_eq_right he])
    simp [centre, rad, he, ht]

/-- An enclosure at each extra position with nonzero weight suffices. -/
theorem far_limit {w a b : Fin 857 → ℚ}
    (h : ∀ i ∈ extra, w i ≠ 0 → |model.value 1 i - a i| ≤ b i) :
    ∀ i, w i ≠ 0 → |constant i - centre a i| ≤ rad b i := by
  intro i hi
  by_cases he : i ∈ extra
  · rw [extra_value he, centre, ite_eq_left he, rad, ite_eq_left he]
    exact h i he hi
  · have hc := (infinity i).eq (base i) (by rw [known_extra, ite_eq_right he])
    simp [hc, centre, rad, he]

/-- A bound with no new analytic input. Useful if the extra weights are negligible. -/
theorem far_bound (w : Fin 857 → ℚ) :
    ∀ i, w i ≠ 0 → |constant i - centre 0 i| ≤ rad B i :=
  far_limit (w := w) (a := 0) (b := B) fun i _ _ => by simpa using at_one i

/-- The contribution of the exact part is just `w 0 / 16`. -/
theorem centre_sum (w a : Fin 857 → ℚ) :
    ∑ i, w i * centre a i = w 0 / 16 + ∑ i ∈ extra, w i * a i := by
  have hz : (0 : Fin 857) ∉ extra := by decide
  have h (i : Fin 857) : w i * centre a i =
      (if i = 0 then w 0 / 16 else 0) + if i ∈ extra then w i * a i else 0 := by
    by_cases hi : i = 0
    · subst i
      simp [centre, base, hz, div_eq_mul_inv]
    · by_cases he : i ∈ extra <;> simp [centre, base, hi, he]
  simp_rw [h]
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_eq_single_of_mem 0 (mem_univ _) (fun i _ hi => ite_eq_right hi)]
    exact ite_eq_left rfl
  · rw [← sum_filter]
    exact congrArg (fun s => ∑ i ∈ s, w i * a i) (by ext; simp)

/-- The whole cost of the uncertain constants is a sum over at most five positions. -/
theorem rad_sum (w b : Fin 857 → ℚ) :
    ∑ i, |w i| * rad b i = ∑ i ∈ extra, |w i| * b i := by
  simp only [rad, mul_ite, mul_zero, ← sum_filter]
  simp

/-- The five extra constants have a much smaller combined absolute bound
than the entire table of 857 values. -/
theorem extra_bound : ∑ i ∈ extra, B i = 2373445 := by
  rw [extra, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  decide +kernel

/-- Even without exact cancellation, sufficiently small weights need no new
values. This charges less than one five-hundredth of the joint allowance. -/
theorem far_tolerance {w : Fin 857 → ℚ} (hw : ∀ i ∈ extra, |w i| ≤ 1 / 10 ^ 54) :
    ∑ i, |w i| * rad B i < 196608 * (8 / 10 ^ 51) / 500 := by
  rw [rad_sum]
  calc
    _ ≤ ∑ i ∈ extra, 1 / 10 ^ 54 * B i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (Nat.cast_nonneg _)
    _ = 1 / 10 ^ 54 * 2373445 := by rw [← mul_sum, extra_bound]
    _ < _ := by decide +kernel

/-- If all five extra weights vanish, the end of the row is exact. -/
theorem exact_far {w : Fin 857 → ℚ} (h : ∀ i ∈ extra, w i = 0) :
    ∑ i, (w i : ℝ) * constant i = ((w 0 / 16 : ℚ) : ℝ) := by
  have h0 : ∑ i ∈ extra, (w i : ℝ) * G 1 i = 0 :=
    sum_eq_zero fun i hi => by rw [h i hi, Rat.cast_zero, zero_mul]
  rw [collect, h0, add_zero, Rat.cast_div, Rat.cast_ofNat]

end QED.FourLoop.GroupV.OtherFive.Basis
