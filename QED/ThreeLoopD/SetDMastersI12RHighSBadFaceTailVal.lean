/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTailMellin
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTailPower

/-!
# Set (d), master I₁₂: a single integral for the fixed-scale face

After interchanging the two half-lines, integration in (s) leaves a
power difference at (1+h(0)r) multiplied by the homogeneous kernel.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The factor left by exact integration over the scale variable. -/
@[expose] noncomputable def i12HSFaceTailMoment (ε : ℂ) (r : ℝ) : ℂ :=
  let y := i12H 0 * r
  (((1 + y : ℝ) : ℂ) ^ (ε - 1) -
    (1 - ((1 + y : ℝ) : ℂ) ^ (ε - 1)) / (y : ℂ)) / ((1 - ε) * ε)

/-- The fixed-scale face as an absolutely convergent integral of the homogeneous kernel. -/
theorem i12HSFaceTail_value {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ ε * i12Phi0 ε r 1 * i12HSFaceTailMoment ε r)
      (Ioi 0) ∧
    (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ ε * i12Phi0 ε r 1 * i12HSFaceTailMoment ε r := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := i12HSFaceTailMellinKernel ε
  obtain ⟨hi, hv⟩ := i12HSFaceTailMellin_integral hε h0
  have hF : Integrable F (μ.prod ν) := by
    change Integrable F ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have hL : ε.re < 1 :=
    (Complex.re_le_norm ε).trans_lt (hε.trans (by norm_num))
  have hK : EqOn (fun r => ∫ s, F (s, r) ∂μ)
      (fun r => (r : ℂ) ^ ε * i12Phi0 ε r 1 * i12HSFaceTailMoment ε r) (Ioi 0) := by
    intro r hr
    have hh : 0 < i12H 0 := by norm_num [i12H]
    have hy := mul_pos hh (mem_Ioi.mp hr)
    have he (s : ℝ) :
        F (s, r) = ((r : ℂ) ^ ε * i12Phi0 ε r 1) *
          (((s + i12H 0 * r : ℝ) : ℂ) ^ (ε - 2) * ((1 - (s : ℂ) ^ (-ε)) / ε)) := by
      unfold F i12HSFaceTailMellinKernel
      dsimp only
      ring
    simp_rw [he]
    rw [integral_const_mul]
    exact congrArg (((r : ℂ) ^ ε * i12Phi0 ε r 1) * ·)
      (integral_i12HSFaceTailPower h0 hL hy).2
  have hI : IntegrableOn (fun r => ∫ s, F (s, r) ∂μ) (Ioi 0) := hF.integral_prod_right
  refine ⟨hI.congr_fun hK measurableSet_Ioi, hv.trans ?_⟩
  have hf := integral_prod_symm F hF
  dsimp only [μ, ν] at hf
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
  exact hf.trans (setIntegral_congr_fun measurableSet_Ioi hK)

end QED.ThreeLoopD
