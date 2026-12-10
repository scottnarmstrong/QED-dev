/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterHarmonicReg
public import QED.ThreeLoopE.SetEMastersI4OuterNarrowSector

/-!
# Set (e), master I₄: harmonic constants of the narrow sectors

Only endpoint letters survive in the two narrow sectors. Their
normalized limits are the regularized values of binary harmonic
words with the sign from the reciprocal convention.
-/

@[expose] public section

open Set Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Boundary value of a word in either narrow sector. -/
noncomputable def i4OuterNarrowConstant (j : I4ReciprocalSector) (w : List I4OuterRoot) : ℝ :=
  if ∀ e ∈ w, e = j.start ∨ e = j.finish then
    let u := w.map (i4OuterBinaryLabel j.start)
    i4OuterHarmonicWordSign u * hplReg u
  else 0

theorem i4_outer_narrow_constant_eq (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    i4OuterTwoRootEndpoint j.start j.finish w = i4OuterNarrowConstant j w := by
  by_cases hw : ∀ e ∈ w, e = j.start ∨ e = j.finish
  · have h : j.start ≠ j.finish := by cases j <;> decide
    rw [i4OuterNarrowConstant, ite_eq_left hw, i4_outer_two_root_endpoint_model h hw,
      i4_outer_harmonic_endpoint_eq_reg]
  · have hE : ∃ e ∈ w, e ≠ j.start ∧ e ≠ j.finish := by push Not at hw; exact hw
    obtain ⟨e, he, ha, hb⟩ := hE
    rw [i4OuterNarrowConstant, ite_eq_right hw, i4_outer_two_root_endpoint_eq_zero_of_mem ha hb he]

theorem i4_outer_narrow_sector_gpl_limit (j : I4ReciprocalSector)
    (hj : j = .prodLeft ∨ j = .rightOne) (w : List I4OuterRoot) :
    Tendsto (i4OuterSectorGPL j w) (𝓝[>] 0) (𝓝 (i4OuterNarrowConstant j w)) := by
  rw [← i4_outer_narrow_constant_eq]
  exact i4_outer_narrow_sector_gpl_tendsto j hj w

end QED.ThreeLoopE

end
