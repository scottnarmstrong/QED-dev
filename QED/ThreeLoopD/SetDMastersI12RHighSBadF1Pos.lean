/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1PosFibre
public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1Sub
import QED.ThreeLoopD.SetDMastersI12RHighSMel
import QED.DimReg.BetaPrimeNested

/-!
# Set (d), master I₁₂: exact subtracted positive Mellin value

In the positive strip, the power subtraction is made before either
integration. Absolute Fubini yields two Euler beta factors. Restoring
the smooth compensator adds a third beta term.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The subtracted Mellin integrand before adding the smooth compensator. -/
@[expose] noncomputable def i12HSF1PosMellin (ε : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (-ε - 1) * (i12HSUParam ε (i12HSWofZ z) - 1 / (1 - ε))

/-- The Mellin transform of the difference from the value at zero. -/
theorem integral_i12HSF1PosMellin {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    IntegrableOn (i12HSF1PosMellin ε) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), i12HSF1PosMellin ε z) =
      i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F := i12HSF1PosKernel ε
  let C : ℝ → ℂ := fun x => (x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε
  obtain ⟨hg, hv⟩ := integral_i12HSF1PosPower h0 h1
  have ha : 0 < (1 - ε).re := by simp; linarith
  have hb : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨hiC, hvC⟩ := i12HS_beta_sub_one ha hb
  rw [show 1 - ε - 1 = -ε by ring, add_sub_cancel_left] at hiC hvC
  have hiC' : Integrable C ν := hiC
  have hm : Measurable F := by
    unfold F i12HSF1PosKernel i12HSF1PosDensity i12HSF1PosT i12HSWofZ
    fun_prop
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact (i12HSF1PosKernel_fibre ε hx hg).1
    · refine (hiC'.norm.mul_const (∫ t, ‖i12HSF1PosPower ε t‖ ∂ν)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact (i12HSF1PosKernel_fibre ε hx hg).2.2.symm
  have hval : (∫ p, F p ∂(μ.prod ν)) =
      i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε) := by
    rw [integral_prod_symm F hF]
    have he : (fun x => ∫ z, F (z, x) ∂μ) =ᵐ[ν]
        fun x => C x * (∫ t, i12HSF1PosPower ε t ∂ν) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact (i12HSF1PosKernel_fibre ε hx hg).2.1
    rw [integral_congr_ae he, integral_mul_const]
    change (∫ x in Ioo (0 : ℝ) 1, C x) * (∫ t in Ioo (0 : ℝ) 1, i12HSF1PosPower ε t) = _
    rw [hvC, hv]
  obtain ⟨hxi, hxv⟩ := i12HS_cpow_unit (r := -ε) (by simp; linarith)
  have he : (fun z => ∫ x, F (z, x) ∂ν) =ᵐ[μ] i12HSF1PosMellin ε := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hF.prod_right_ae] with z hz hi
    have hz' : 0 < z := hz
    let a := (z : ℂ) ^ (-ε - 1)
    have hna : a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hz'.ne'))
    let k : ℝ → ℂ := fun x => i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε)
    have hik : Integrable k ν := by
      apply (hi.const_mul a⁻¹).congr
      filter_upwards with x
      change a⁻¹ * (a * k x) = k x
      rw [← mul_assoc, inv_mul_cancel₀ hna, one_mul]
    have hiD : IntegrableOn (i12HSF1PosDensity ε z) (Ioo 0 1) := by
      apply (hik.add hxi).congr
      filter_upwards with x
      change i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε) + (x : ℂ) ^ (-ε) = _
      exact sub_add_cancel _ _
    change (∫ x in Ioo (0 : ℝ) 1, a * (i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε))) =
      i12HSF1PosMellin ε z
    rw [integral_const_mul, integral_sub hiD hxi, ← i12HSUParam_eq_positive_density ε hz'.le,
      hxv, neg_add_eq_sub]
    rfl
  refine ⟨hF.integral_prod_left.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_prod F hF]
  exact hval

/-- The compensator on the positive strip is an absolutely convergent beta-prime term. -/
theorem integral_i12HSF1Pos_compensation {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    let f : ℝ → ℂ := fun z => (z : ℂ) ^ (-ε - 1) * ((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)
    IntegrableOn f (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), f z) = i12HSBeta (1 - 2 * ε) ε := by
  dsimp only
  have ha : 0 < (1 - 2 * ε).re := by simp; linarith
  have hi := DimReg.integrableOn_betaPrime ha h0 (by norm_num : (0 : ℝ) < 1)
  have hv := DimReg.integral_betaPrime ha h0 (by norm_num : (0 : ℝ) < 1)
  have he : EqOn
      (fun z : ℝ => (z : ℂ) ^ (-ε - 1) * ((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε))
      (DimReg.betaPrimeIntegrand (1 - 2 * ε) ε 1) (Ioi 0) := by
    intro z hz
    have hz' : 0 < z := hz
    have hp : 0 < 1 + z := by positivity
    unfold DimReg.betaPrimeIntegrand
    dsimp only
    rw [div_eq_mul_inv, DimReg.cpow_ofReal_mul hz'.le (inv_nonneg.mpr hp.le),
      DimReg.ofReal_inv_cpow hp, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hz'.ne'),
      one_mul, show -ε - 1 + (1 - ε) = 1 - 2 * ε - 1 by ring,
      show 1 - 2 * ε + ε = 1 - ε by ring]
  refine ⟨hi.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, hv, ofReal_one, one_cpow, one_mul, i12HSBeta]

/-- Beta evaluation of the fully compensated integral on the positive strip. -/
theorem i12HSF1_reg_of_re_pos {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    i12HSF1Reg ε = (2 - 3 * ε) *
      (i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε) +
        i12HSBeta (1 - 2 * ε) ε / (1 - ε)) := by
  obtain ⟨hi, hv⟩ := integral_i12HSF1PosMellin h0 h1
  obtain ⟨hj, hw⟩ := integral_i12HSF1Pos_compensation h0 h1
  have e (z : ℝ) : (z : ℂ) ^ (-ε - 1) *
      (i12HSUParam ε (i12HSWofZ z) + ((((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)) - 1) / (1 - ε)) =
        i12HSF1PosMellin ε z +
          ((z : ℂ) ^ (-ε - 1) * ((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)) / (1 - ε) := by
    unfold i12HSF1PosMellin
    ring
  unfold i12HSF1Reg
  simp_rw [e]
  rw [integral_add hi (hj.div_const _), integral_div, hv, hw]

end QED.ThreeLoopD
