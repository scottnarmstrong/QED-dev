/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointBasisRates
public import QED.FourLoop.GroupV.OtherFive.EndBoundTable

/-!
# Explicit bounds for the concrete path and its shell weights

The growth powers in the generated certificates must agree with those
in the independent path index. The total cost of rounding the weights
can be estimated with one sum of the 857 bounds.
-/

open Finset Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- None of the functions lacks an explicit bound. -/
theorem has_bound : ∀ i : Fin 857, OtherFive.fnBnd i ≠ 0 := by decide +kernel

/-- In particular the 17 squares all use exponent two on the last leg. -/
theorem growth_eq : ∀ i : Fin 857, OtherFive.numPow i = degree i := by decide +kernel

/-- Bound on the normalized function. -/
def B (i : Fin 857) : ℚ := OtherFive.fnBnd i

/-- A pointwise estimate down to zero gives the same estimate on the mass shell. -/
theorem at_zero (i : Fin 857) (hc : OtherFive.fnConv i = true) :
    |model.value 0 i| ≤ B i := by
  obtain ⟨K, hK⟩ := OtherFive.fnT_zero_bound i.isLt hc
  have h1 : Tendsto (fun t : ℝ => K * t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun t : ℝ => K * t ^ (1 / 4 : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr (by norm_num)))
    simpa using h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h3 : Tendsto (OtherFive.fnT i) (𝓝[>] (0 : ℝ)) (𝓝 (OtherFive.fnT i 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun t => norm_nonneg _) (h2.mono fun t ht => ?_) h1
    rw [Real.norm_eq_abs]
    exact hK t ht
  rw [value_zero i hc, B, Rat.cast_natCast]
  refine le_of_tendsto h3.abs (h2.mono fun t ht => ?_)
  have h := (OtherFive.fnBnd_spec i.isLt (has_bound i)).near t ht.1 ht.2.le
  rw [OtherFive.edgePow, hc, Bool.cond_true, pow_zero, one_mul] at h
  exact h

/-- Bound with the powers fixed by the index, including both endpoints of the lower leg. -/
theorem bound (i : Fin 857) :
    Bound (fun t => model.value t i) (OtherFive.edgePow i) (degree i) (B i) := by
  have h := OtherFive.fnBnd_spec i.isLt (has_bound i)
  constructor
  · intro t ht ht'
    rcases ht.eq_or_lt with rfl | h0
    · cases hc : OtherFive.fnConv i with
      | true =>
        rw [OtherFive.edgePow, hc, Bool.cond_true, pow_zero, one_mul]
        exact at_zero i hc
      | false =>
        rw [OtherFive.edgePow, hc, Bool.cond_false, pow_one, zero_mul, B, Rat.cast_natCast]
        exact Nat.cast_nonneg _
    · rw [value_pos i h0, B, Rat.cast_natCast]
      exact h.near t h0 ht'
  · intro t ht
    rw [value_pos i (one_pos.trans_le ht), B, Rat.cast_natCast, ← growth_eq]
    exact h.far t ht

/-- All endpoint fields for the 857 functions, including the 283 final places. -/
noncomputable def ends : EndsTable model id where
  c i := OtherFive.fnConv i
  p := p
  v := constant
  known := known
  q := q
  g i := OtherFive.edgePow i
  B := B
  cert i := ⟨regular i, onShell i, zero i, infinity i, bound i⟩
  final k hk := final_converges ⟨k, mem_range.1 hk⟩

/-- The zeroth Taylor coefficient at the joint has the same bound. -/
theorem at_one (i : Fin 857) : |model.value 1 i| ≤ B i := by
  simpa only [one_pow, mul_one] using (bound i).far 1 le_rfl

/-- The common bound for rounding all 857 coefficients. -/
def sumBound : ℚ := 68416551696104882

/-- Exact sum of the entire table of positive constants. -/
theorem total_bound : ∑ i : Fin 857, B i = sumBound := by
  have h : ∑ i : Fin 857, OtherFive.fnBnd i = 68416551696104882 := by
    rw [← Fin.sum_ofFn]
    decide +kernel
  unfold B sumBound
  exact_mod_cast h

/-- This pays for all the differences in the shell weights simultaneously. -/
theorem weight_cost {η : Fin 857 → ℚ} {u : ℚ} (h : ∀ i, η i ≤ u) :
    ∑ i, η i * B i ≤ u * sumBound := by
  rw [← total_bound, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg _)

/-- A sufficient tolerance is one unit at place 64 for each convergent function.
This consumes less than one two-hundredth of the allowance of the five sets. -/
theorem tolerance64 {η : Fin 857 → ℚ} (h : ∀ i, η i ≤ 1 / 10 ^ 64) :
    ∑ i, η i * B i < 196608 * (8 / 10 ^ 51) / 200 :=
  (weight_cost h).trans_lt (by decide +kernel)

end QED.FourLoop.GroupV.OtherFive.Basis
