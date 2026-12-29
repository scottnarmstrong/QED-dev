/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.PathBounds

/-!
# Bounds of the functions of the path of @@NAME@@ at `t = 0` and `t = 1`

The table `fnBnd` bounds the functions on both sides of `t = 1`. This file has the consequences for
single points, which the sum of all errors needs.

* `abs_pathValue_one_le`: the values at `t = 1`, for the joint of the two rows;
* `abs_pathValue_zero_le`: the values at `t = 0` of the functions that converge there;
* `weightTolerance`: the error allowed for a weight at `t = 0`; it is zero for a function without a
  value there;
* `sum_weightTolerance_mul_valueBound_le`: the error from the weights at `t = 0`.
-/

open Finset Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

/-- The bound of the function `i` of the path, from the table `fnBnd`. -/
def valueBound (i : Fin @@NF@@) : ℚ := fnBnd (pathFunction i)

/-- A bound is not negative. -/
theorem valueBound_nonneg (i : Fin @@NF@@) : 0 ≤ valueBound i := Nat.cast_nonneg _

/-- **The values at `t = 1`.** -/
theorem abs_pathValue_one_le (i : Fin @@NF@@) : |pathValue 1 i| ≤ valueBound i := by
  have := (fnBnd_pathFunction i).far 1 le_rfl
  rw [one_pow, mul_one] at this
  rw [valueBound, Rat.cast_natCast]
  exact this

/-- **The values at `t = 0`** of the functions whose bound for `t ≤ 1` has no power of `t`. The
bound for `t > 0` holds in the limit. -/
theorem abs_pathValue_zero_le (i : Fin @@NF@@) (h : edgePow (pathFunction i) = 0) :
    |pathValue 0 i| ≤ valueBound i := by
  have hc : fnConv (pathFunction i) = true := by
    cases h1 : fnConv (pathFunction i) with
    | true => rfl
    | false => rw [edgePow, h1] at h; exact absurd h one_ne_zero
  obtain ⟨K, hK⟩ := fnT_zero_bound (pathFunction_lt i) hc
  have h1 : Tendsto (fun t : ℝ => K * t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun t : ℝ => K * t ^ (1 / 4 : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr (by norm_num)))
    simpa using h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h3 : Tendsto (fun t => pathValue t i) (𝓝[>] (0 : ℝ)) (𝓝 (pathValue 0 i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun t => norm_nonneg _) (h2.mono fun t ht => ?_) h1
    rw [Real.norm_eq_abs]
    exact hK t ht
  refine le_of_tendsto h3.abs (h2.mono fun t ht => ?_)
  have h4 := (fnBnd_pathFunction i).near t ht.1 ht.2.le
  rw [h, pow_zero, one_mul] at h4
  rw [valueBound, Rat.cast_natCast]
  exact h4

/-- The error allowed for the weight of the function `i` at `t = 0`: `c`, and zero for a function
without a value there. -/
def weightTolerance (c : ℚ) (i : ℕ) : ℚ :=
  if edgePow (pathFunctionList.getD i 0) = 0 then c else 0

/-- The error allowed for a weight is not negative. -/
theorem weightTolerance_nonneg {c : ℚ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ weightTolerance c i := by
  rw [weightTolerance]
  split_ifs
  exacts [hc, le_rfl]

/-- **The bounds of the values at `t = 0`** for all functions whose weight may have an error. -/
theorem abs_fnT_zero_le {c : ℚ} (i : Fin @@NF@@) (h : weightTolerance c i ≠ 0) :
    |fnT (pathFunction i) 0| ≤ valueBound i :=
  abs_pathValue_zero_le i (by
    by_contra h1
    exact h (ite_eq_right h1))

/-- No number of the table is larger than this one. -/
private theorem fnBnd_le_max : (List.range @@allfunctions@@).all (fun i =>
    Nat.ble (fnBnd i) @@largest_bound@@) = true := by decide +kernel

/-- **The error from the weights at `t = 0`**: the largest bound, for each of the @@NF@@ functions. -/
theorem sum_weightTolerance_mul_valueBound_le {c : ℚ} (hc : 0 ≤ c) :
    ∑ i : Fin @@NF@@, weightTolerance c i * valueBound i ≤ @@NF@@ * (c * @@largest_bound@@) := by
  refine (sum_le_card_nsmul univ _ (c * @@largest_bound@@) fun i _ => ?_).trans_eq (by simp)
  have h1 : fnBnd (pathFunction i) ≤ @@largest_bound@@ := Nat.le_of_ble_eq_true
    (List.all_eq_true.1 fnBnd_le_max _ (List.mem_range.2 (pathFunction_lt i)))
  have h2 : valueBound i ≤ @@largest_bound@@ := by
    rw [valueBound]
    exact_mod_cast h1
  rw [weightTolerance]
  split_ifs
  · exact mul_le_mul_of_nonneg_left h2 hc
  · rw [zero_mul]
    exact mul_nonneg hc (by norm_num)

end QED.FourLoop.GroupV.@@NS@@
