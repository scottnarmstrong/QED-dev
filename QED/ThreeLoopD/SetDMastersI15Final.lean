/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15Gamma
public import QED.ThreeLoopD.SetDMastersI15KValFourHxTarget
import QED.ThreeLoopD.SetDMastersI15KValFour
import QED.ThreeLoopD.SetDMastersI15KValFourHxCertificate
import QED.ThreeLoopD.SetDMastersI15KValFourWVReplay

/-!
# Laurent expansion of set (d) master I15

The signed slice and the harmonic expression give the same rational
polynomial after the slice denominator is cleared. The two evaluated slices
supply the final Taylor coefficient of the regular factor.
-/

public section

open Set

namespace QED.ThreeLoopD

/-- The signed slice primitive equals its harmonic expression on the open interval. -/
theorem i15HxPhi41_eq_i15H4 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15HxPhi41 u = i15H4 u := by
  have h := i15Hx4_polynomial_evaluation hu
  rw [i15Hx4SlicePoly_value hu, i15Hx4H4Poly_value hu] at h
  have hn : (24 : ℝ) * u * (1 - u) ≠ 0 := by
    exact (mul_pos (mul_pos (by norm_num) hu.1) (sub_pos.2 hu.2)).ne'
  exact mul_left_cancel₀ hn h

/-- The truncated Laurent expansion of master I15. -/
theorem hasTruncLaurent_setDMasterI15 :
    HasTruncLaurent setDMasterI15 setDLaurentI15 3 := by
  apply hasTruncLaurent_setDMasterI15_of_i15K
  apply hasTruncLaurent_i15K_of_inner_F4
  · exact fun _ hx => integrableOn_and_integral_i15A1k_four_inner hx
  · exact fun _ hu hi => (integral_i15A23k_four_primitive hu hi).trans (i15HxPhi41_eq_i15H4 hu)

end QED.ThreeLoopD
