/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointOpenPath
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field

/-!
# The two common segment costs and a regular cut

A constant derivative bound on a finite leg costs the length times
the bound. On the last leg the inverse square costs the reciprocal
of the starting point times the bound.
-/

open Finset Filter Topology Set

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {G w : ℝ → Fin n → ℝ} {a b C ε : ℚ}

namespace OpenSegment

/-- Use only a uniform bound on the open segment, possibly starting at zero. -/
noncomputable def finite (hab : a < b) (cost : C * (b - a) ≤ ε)
    (test : ∀ x ∈ Ioo (a : ℝ) (b : ℝ), ∃ v, HasDerivAt (pairing w G) v x ∧ |v| ≤ C) :
    OpenSegment G ε where
  W := Window.between (show (a : ℝ) < b by exact_mod_cast hab)
  w := w
  B x := C * x
  c := C * (a : ℝ)
  d := C * (b : ℝ)
  first := (continuousAt_const.mul continuousAt_id).continuousWithinAt
  last := (continuousAt_const.mul continuousAt_id).continuousWithinAt
  test x hx := by
    obtain ⟨v, hv, h⟩ := test x hx
    exact ⟨v, C, hv, by simpa using (hasDerivAt_id' x).const_mul (C : ℝ), h⟩
  cost := by rw [← mul_sub]; exact_mod_cast cost

/-- A last segment with inverse square decay of the residual. -/
noncomputable def tail (ha : 0 < a) (cost : C / a ≤ ε)
    (test : ∀ x ∈ Ioi (a : ℝ), ∃ v, HasDerivAt (pairing w G) v x ∧ |v| ≤ C / x ^ 2) :
    OpenSegment G ε where
  W := Window.tail a
  w := w
  B x := -(C : ℝ) * x⁻¹
  c := -(C : ℝ) * (a : ℝ)⁻¹
  d := 0
  first := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    exact ((hasDerivAt_inv ha'.ne').const_mul (-(C : ℝ))).continuousAt.continuousWithinAt
  last := by
    simpa [Window.tail] using tendsto_inv_atTop_zero.const_mul (-(C : ℝ))
  test x hx := by
    have hx' : 0 < x := lt_trans (by exact_mod_cast ha) (show (a : ℝ) < x from hx)
    obtain ⟨v, hv, h⟩ := test x hx
    refine ⟨v, _, hv, (hasDerivAt_inv hx'.ne').const_mul (-(C : ℝ)), ?_⟩
    simpa only [neg_mul_neg, div_eq_mul_inv] using h
  cost := by
    rw [zero_sub, neg_mul, neg_neg, ← div_eq_mul_inv]
    exact_mod_cast cost

end OpenSegment

/-- At a regular cut only changes in the row cost anything. -/
theorem jump_regular {p L L' : ℝ} {z : ℝ → Fin n → ℝ} {u v : Fin n → ℝ}
    {β : Fin n → ℝ} (hg : ContinuousAt G p)
    (hw : Tendsto w (𝓝[<] p) (𝓝 u)) (hz : Tendsto z (𝓝[>] p) (𝓝 v))
    (hL : Tendsto (pairing w G) (𝓝[<] p) (𝓝 L))
    (hL' : Tendsto (pairing z G) (𝓝[>] p) (𝓝 L'))
    (hb : ∀ i, u i ≠ v i → |G p i| ≤ β i)
    (he : ∑ i, |u i - v i| * β i ≤ ε) : |L - L'| ≤ ε := by
  have pair {l : Filter ℝ} (hl : l ≤ 𝓝 p) {w : ℝ → Fin n → ℝ} {u : Fin n → ℝ}
      (h : Tendsto w l (𝓝 u)) : Tendsto (pairing w G) l (𝓝 (∑ i, u i * G p i)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 h i).mul
      (tendsto_pi_nhds.1 (hg.tendsto.mono_left hl) i)
  rw [tendsto_nhds_unique hL (pair nhdsWithin_le_nhds hw),
    tendsto_nhds_unique hL' (pair nhdsWithin_le_nhds hz), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans he)
  rw [← sub_mul, abs_mul]
  by_cases hi : u i = v i
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)

end QED.FourLoop.GroupV.OtherFive
