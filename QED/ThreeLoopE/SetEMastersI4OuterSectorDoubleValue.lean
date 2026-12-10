/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorDouble
import QED.ThreeLoopE.SetEMastersI4P1OuterLogFinite

/-!
# Set (e), master I₄: explicit double-letter endpoint values

On coincident letters the finite part is a difference of logarithm
squares. Distinct letters add two real dilogarithms of root ratios.
-/

@[expose] public section

open Set Real Polynomial

namespace QED.ThreeLoopE

private theorem i4_outer_double_word_finite (u v e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterDoubleWordPoly u v e s).coeff 0 =
      if v = u then log (e - u) ^ 2 / 2 - log v * log (e - u)
      else (log (u - v) - log v) * log (e - u) - i4RealDilog ((e - u) / (v - u)) := by
  rw [i4OuterDoubleWordPoly, coeff_sub, mul_coeff_zero, coeff_C_zero,
    i4_outer_affine_log_finite u e s hs, i4_outer_log_pole_finite v u e s hs]
  split <;> ring

theorem i4_outer_sector_gpl_double_value (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (c d : I4OuterRoot) :
    let u := j.chart z c
    let v := j.chart z d
    i4OuterSectorGPL j [c, d] z =
      if d = c then (log (1 - u) - log u) ^ 2 / 2
      else (log (u - v) - log v) * (log (1 - u) - log u) -
        i4RealDilog ((1 - u) / (v - u)) + i4RealDilog (-u / (v - u)) := by
  let r := I4OuterRoot.value z
  let u := j.chart z c
  let v := j.chart z d
  have hab : j.start ≠ j.finish :=
    fun h => (i4_outer_sector_start_lt_finish j hz).ne (congrArg r h)
  dsimp only
  rw [i4_outer_sector_gpl_eq_reciprocal j hz]
  by_cases h : d = c
  · subst d
    rw [ite_eq_left rfl]
    have hG := i4_reciprocal_endpoint_double_eq_poly (i4_outer_half_root_injective hz) hab
      (i4_outer_sector_chart_avoids j hz) c c
    dsimp only at hG
    rw [hG, i4_outer_double_word_finite _ _ _ _ (Or.inr rfl),
      i4_outer_double_word_finite _ _ _ _ (Or.inl rfl)]
    change (if u = u then _ else _) - (if u = u then _ else _) = _
    simp only [ite_true, zero_sub, log_neg_eq_log, I4ReciprocalSector.chart]
    ring
  · have H := i4_reciprocal_endpoint_double_eq_poly (i4_outer_half_root_injective hz) hab
      (i4_outer_sector_chart_avoids j hz) c d
    dsimp only at H
    rw [H, i4_outer_double_word_finite _ _ _ _ (Or.inr rfl),
      i4_outer_double_word_finite _ _ _ _ (Or.inl rfl), ite_eq_right h]
    have hv : v ≠ u := (i4_outer_sector_chart_injective j hz).ne h
    change (if v = u then _ else _) - (if v = u then _ else _) = _
    simp only [ite_eq_right hv, zero_sub, log_neg_eq_log, I4ReciprocalSector.chart]
    ring

end QED.ThreeLoopE

end
