/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.PathLines

/-!
# Group IV(c): the real parts of the lines on the path are positive

`path_pos`: the real parts of all thirteen lines are positive on the path, almost everywhere.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (ae_comb_ne_zero ae_halfSpace sum_sq_pos len_nonneg)

/-- The momenta of the lines vanish only on a set of measure zero. -/
theorem ae_momOf_ne_zero (h : Fin 13) : ∀ᵐ k, momOf (coefC h) k ≠ 0 := by
  have key : ∀ h : Fin 13, ∃ i : Fin 4, coefC h i.castSucc ≠ 0 := by decide
  refine ae_comb_ne_zero (v := fun i => (coefC h i.castSucc : ℝ)) fun h0 => ?_
  obtain ⟨i, hi⟩ := key h
  exact hi (Int.cast_eq_zero.1 (congrFun h0 i))

/-- **The real part of a line on the path is positive** if its momentum is not zero. -/
theorem re_pos {M : ℝ} (hM : 1 / 2 < M) (h : Fin 13) (x : Point)
    (hx : momOf (coefC h) x.1 ≠ 0) : 0 < ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re := by
  have h1 := sum_sq_pos hx
  have h0 (i) := half_nonneg (len_nonneg (spatial x.1 i))
  rcases lt_or_ge h.val 4 with h4 | h4
  · exact (by positivity : _ < _).trans_le (le_re_photon h h4 x)
  have hl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ (h = 9 ∨ h = 10 ∨ h = 11) ∨ h = 12 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | hl | rfl
  · rw [momOf_coefC] at h1
    exact (add_pos_of_pos_of_nonneg h1 (h0 0)).trans_le (le_re_electron 0 x)
  · rw [momOf_coefC] at h1
    exact (add_pos_of_pos_of_nonneg h1 (h0 1)).trans_le (le_re_electron 1 x)
  · rw [momOf_coefC] at h1
    exact (add_pos_of_pos_of_nonneg h1 (h0 3)).trans_le (le_re_electron 2 x)
  · rw [momOf_coefC] at h1
    exact (add_pos_of_pos_of_nonneg h1 (add_nonneg (h0 0) (h0 3))).trans_le (le_re_pair 0 x)
  · rw [momOf_coefC] at h1
    exact (add_pos_of_pos_of_nonneg h1 (add_nonneg (h0 1) (h0 3))).trans_le (le_re_pair 1 x)
  · refine lt_of_lt_of_le ?_ (le_re_loop h hl x)
    nlinarith [sq_nonneg x.2]
  · rw [momOf_coefC] at h1
    exact (add_pos h1 (by norm_num)).trans_le (le_re_low x)

/-- **On the path the real parts of the lines are positive**, almost everywhere. -/
theorem path_pos {M : ℝ} (hM : 1 / 2 < M) {d : ℝ} : ∀ᵐ x ∂dimMeasure d 2, ∀ h : Fin 13,
    0 < ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re := by
  refine (withDensity_absolutelyContinuous halfSpace _).ae_le ?_
  filter_upwards [ae_halfSpace (ae_all_iff.2 ae_momOf_ne_zero)] with x hx h
  exact re_pos hM h x (hx.1 h)

end QED.FourLoop.LoopC

end
