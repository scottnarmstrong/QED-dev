/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterTermEndpoint

/-!
# Set (e), master I₄: the linear ray in finite endpoint coefficients

The integral of the scale value is a sum of the constant coefficients
of the endpoint expansions. This takes the one-sided limits before
substituting any exceptional reciprocal coordinate.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped Interval

namespace QED.ThreeLoopE

/-- Difference of the finite parts of the primitive at one open interval's endpoints. -/
noncomputable def i4P1OuterFiniteDifference (j : I4OuterSector) (z a b : ℝ) : ℝ :=
  (i4P1OuterPrimPolynomial j z b (-1)).coeff 0 -
    (i4P1OuterPrimPolynomial j z a 1).coeff 0

/-- The linear scale value integrated along a fixed half ray, in finite parts. -/
noncomputable def i4P1OuterFiniteRay (z : ℝ) : ℝ :=
  let K := z * (1 - z)
  i4P1OuterFiniteDifference .low z 0 K + i4P1OuterFiniteDifference .low z K z +
    i4P1OuterFiniteDifference .mid z z (1 - z) + i4P1OuterFiniteDifference .high z (1 - z) 1

private theorem i4_outer_interval_finite_difference (j : I4OuterSector)
    {z a b : ℝ} (hz : z ∈ Ioo 0 (1/2)) (hab : a < b)
    (hi : IntervalIntegrable (i4P1ScaleValue z) volume a b)
    (hs : Ioo a b ⊆ i4OuterSectorSet j z)
    (hr : ∀ t ∈ Ioo a b, ∀ e : I4OuterRoot, t ≠ e.value z) :
    (∫ p in a..b, i4P1ScaleValue z p) = i4P1OuterFiniteDifference j z a b := by
  obtain ⟨r, s, hL, hR, he⟩ := i4_outer_finite_limits hab hi
    (fun p hp => i4_hasDerivAt_p1_outer_prim j hz (hs hp) (hr p hp))
  have hz' : z ∈ Ioo 0 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
  rw [he, i4_outer_prim_left_eq j hz' hR, i4_outer_prim_right_eq j hz' hL]
  rfl

theorem i4_p1_outer_finite_ray_eq {z : ℝ} (hz : z ∈ Ioo 0 (1/2))
    (hi : Integrable (i4P1ScaleValue z) i4UnitVolume) :
    (∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p) = i4P1OuterFiniteRay z := by
  let c := 1 - z
  let K := z * c
  have hzc : z < c := by dsimp [c]; linarith [hz.2]
  have hc : c < 1 := sub_lt_self _ hz.1
  have hK0 : 0 < K := mul_pos hz.1 (hz.1.trans hzc)
  have hKz : K < z := by simpa only [K, mul_one] using mul_lt_mul_of_pos_left hc hz.1
  have hI : IntervalIntegrable (i4P1ScaleValue z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have h (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (i4P1ScaleValue z) volume a b := by
    refine hI.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have h0 := h 0 K le_rfl hK0.le ((hKz.trans hzc).trans hc).le
  have h1 := h K z hK0.le hKz.le (hzc.trans hc).le
  have h2 := h z c hz.1.le hzc.le hc.le
  have h3 := h c 1 (hz.1.trans hzc).le hc.le le_rfl
  have hf₀ := i4_outer_interval_finite_difference .low hz hK0 h0 (Ioo_subset_Ioo le_rfl hKz.le)
    (by
      intro p hp a
      cases a
      · exact hp.1.ne'
      · exact (hp.2.trans hKz).ne
      · exact ((hp.2.trans hKz).trans hzc).ne
      · exact (((hp.2.trans hKz).trans hzc).trans hc).ne
      · exact hp.2.ne)
  have hf₁ := i4_outer_interval_finite_difference .low hz hKz h1 (Ioo_subset_Ioo hK0.le le_rfl)
    (by
      intro p hp a
      cases a
      · exact (hK0.trans hp.1).ne'
      · exact hp.2.ne
      · exact (hp.2.trans hzc).ne
      · exact ((hp.2.trans hzc).trans hc).ne
      · exact hp.1.ne')
  have hf₂ := i4_outer_interval_finite_difference .mid hz hzc h2 Subset.rfl (by
    intro p hp a
    cases a
    · exact (hz.1.trans hp.1).ne'
    · exact hp.1.ne'
    · exact hp.2.ne
    · exact (hp.2.trans hc).ne
    · exact (hKz.trans hp.1).ne')
  have hf₃ := i4_outer_interval_finite_difference .high hz hc h3 Subset.rfl (by
    intro p hp a
    cases a
    · exact ((hz.1.trans hzc).trans hp.1).ne'
    · exact (hzc.trans hp.1).ne'
    · exact hp.1.ne'
    · exact hp.2.ne
    · exact ((hKz.trans hzc).trans hp.1).ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals ((h0.trans h1).trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals (h0.trans h1) h2,
    ← intervalIntegral.integral_add_adjacent_intervals h0 h1, hf₀, hf₁, hf₂, hf₃]
  rfl

end QED.ThreeLoopE

end
