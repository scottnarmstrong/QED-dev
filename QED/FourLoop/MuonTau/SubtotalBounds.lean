module

public import QED.FourLoop.MuonTau.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Conversion of the four-group subtotal to the anomaly -/

@[expose] public section

open Set Real

namespace QED.FourLoop.MuonTau

/-- The mixed II(a) integral is zero, for any ratios. -/
private theorem mixed_zero (y z : ℝ) : mixedIIa y z = 0 := by simp [mixedIIa]

/-- The conversion to the anomaly, using a rational coefficient enclosure. -/
theorem convert_subtotal {C aInv : ℝ}
    (hC : C ∈ Icc (-0.00018090765750579526) (-0.00018090733591129143))
    (ha : aInv ∈ Icc 137.035999156 137.035999198) :
    (1 / (aInv * π)) ^ 4 * C ∈ Ioo (-5.266460e-15) (-5.266450e-15) := by
  have ha0 : 0 < aInv := lt_of_lt_of_le (by norm_num) ha.1
  have hden : 0 < aInv * π := mul_pos ha0 pi_pos
  have hdl : (137.035999156 : ℝ) * 3.14159265358979323846 ≤ aInv * π := by
    exact mul_le_mul ha.1 pi_gt_d20.le (by norm_num) ha0.le
  have hdu : aInv * π ≤ (137.035999198 : ℝ) * 3.14159265358979323847 := by
    exact mul_le_mul ha.2 pi_lt_d20.le pi_pos.le (by norm_num)
  have hlo : (1 / ((137.035999198 : ℝ) * 3.14159265358979323847)) ^ 4 ≤
      (1 / (aInv * π)) ^ 4 := by
    gcongr
  have hhi : (1 / (aInv * π)) ^ 4 ≤
      (1 / ((137.035999156 : ℝ) * 3.14159265358979323846)) ^ 4 := by
    gcongr
  have hCneg : C ≤ 0 := hC.2.trans (by norm_num)
  have hp : 0 ≤ (1 / (aInv * π)) ^ 4 := by positivity
  constructor
  · calc (-5.266460e-15 : ℝ) <
        (1 / ((137.035999156 : ℝ) * 3.14159265358979323846)) ^ 4 *
          (-0.00018090765750579526) := by norm_num
      _ ≤ (1 / (aInv * π)) ^ 4 * (-0.00018090765750579526) :=
        mul_le_mul_of_nonpos_right hhi (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hC.1 hp
  · calc (1 / (aInv * π)) ^ 4 * C ≤
        (1 / ((137.035999198 : ℝ) * 3.14159265358979323847)) ^ 4 * C :=
          mul_le_mul_of_nonpos_right hlo hCneg
      _ ≤ (1 / ((137.035999198 : ℝ) * 3.14159265358979323847)) ^ 4 *
          (-0.00018090733591129143) := mul_le_mul_of_nonneg_left hC.2 (by positivity)
      _ < _ := by norm_num

/-- Independent tight coefficient enclosures for the eleven nonzero rows suffice for the
approved signed subtotal, even without a common-corner estimate of the sum. -/
theorem subtotal_of_row_bounds {y z aInv : ℝ}
    (ha : aInv ∈ Icc 137.035999156 137.035999198)
    (hIaμ : singleIa y ∈ Icc 2.26447434826e-7 2.26447455396e-7)
    (hIaτ : singleIa z ∈ Icc 8.02321456e-10 8.02533510e-10)
    (hIam : mixedIa y z ∈ Icc 1.19934294e-12 1.19965801e-12)
    (hIbμ : singleIb y ∈ Icc 1.704153182207e-6 1.704153337179e-6)
    (hIbτ : singleIb z ∈ Icc 6.028222181e-9 6.029815462e-9)
    (hIbm : mixedIb y z ∈ Icc 1.40972180e-12 1.41009356e-12)
    (hIIaμ : singleIIa y ∈ Icc (-8.645051960841e-5) (-8.645051243152e-5))
    (hIIaτ : singleIIa z ∈ Icc (-4.567151129e-7) (-4.566015000e-7))
    (hIIcμ : singleIIc y ∈ Icc (-9.510125069372e-5) (-9.510124343907e-5))
    (hIIcτ : singleIIc z ∈ Icc (-7.177570544e-7) (-7.175887542e-7))
    (hIIcm : mixedIIc y z ∈ Icc (-1.188488061e-7) (-1.188255378e-7)) :
    subtotal y z aInv ∈ Ioo (-5.266460e-15) (-5.266450e-15) := by
  unfold subtotal
  rw [mixed_zero, add_zero]
  apply convert_subtotal _ ha
  exact ⟨by linarith [hIaμ.1, hIaτ.1, hIam.1, hIbμ.1, hIbτ.1, hIbm.1,
      hIIaμ.1, hIIaτ.1, hIIcμ.1, hIIcτ.1, hIIcm.1],
    by linarith [hIaμ.2, hIaτ.2, hIam.2, hIbμ.2, hIbτ.2, hIbm.2,
      hIIaμ.2, hIIaτ.2, hIIcμ.2, hIIcτ.2, hIIcm.2]⟩

end QED.FourLoop.MuonTau
end
