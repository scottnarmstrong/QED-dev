/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Analytic
public import QED.ThreeLoopE.SetEMastersI1Photon
public import QED.Integration.ChengWu
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduction of the triple-cross period by one integration

Use the Cheng–Wu section `y₀ + y₇ = 1`. Its middle-photon coordinate ranges over
the full positive ray. Homogeneity and absolute integrability justify the chart
and the application of Fubini.
-/

public section

open MeasureTheory Set Complex
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.ChengWu (chengWuSet mem_chengWuSet measurableSet_chengWuSet)

namespace QED.ThreeLoopE

private noncomputable def i1ZeroDensity (y : Fin 8 → ℝ) : ℝ :=
  i1Q y / (i1U y * i1F y ^ 2)

private theorem i1ZeroIntegrand_eq (y : Fin 8 → ℝ) :
    -(i1Q y : ℂ) * (i1U y : ℂ) ^ (-1 : ℂ) * (i1F y : ℂ) ^ (-2 : ℂ) =
      -(i1ZeroDensity y : ℂ) := by
  rw [cpow_neg_one, show (-2 : ℂ) = -(2 : ℕ) by norm_num, cpow_neg, cpow_natCast]
  rw [i1ZeroDensity, ofReal_div, ofReal_mul, ofReal_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem i1ZeroDensity_smul (y : Fin 8 → ℝ) (hy : ∀ i, 0 < y i) (t : ℝ) (ht : 0 < t) :
    i1ZeroDensity (t • y) = (t ^ 8)⁻¹ • i1ZeroDensity y := by
  have hU : i1U (t • y) = t ^ 3 * i1U y := by
    simp only [i1U, Pi.smul_apply, smul_eq_mul]
    ring
  have hF : i1F (t • y) = t ^ 4 * i1F y := by
    simp only [i1F, Pi.smul_apply, smul_eq_mul]
    ring
  have hQ : i1Q (t • y) = t ^ 3 * i1Q y := by
    simp only [i1Q, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hu, hf⟩ := i1UF_pos hy
  rw [i1ZeroDensity, i1ZeroDensity, hU, hF, hQ, smul_eq_mul]
  field_simp [hu.ne', hf.ne', ht.ne']

private theorem i1ZeroDensity_integrable :
    IntegrableOn (fun x : Fin 7 → ℝ => i1ZeroDensity (simplexPoint x)) (simplexSet 7) := by
  have h := integrableOn_i1PIntIntegrand (ε := 0) (by norm_num)
  simp only [mul_zero, add_zero, sub_zero, i1ZeroIntegrand_eq] at h
  have hr := (Complex.reCLM.integrable_comp h).neg
  change Integrable (fun x => - (-(i1ZeroDensity (simplexPoint x) : ℂ)).re)
    (volume.restrict (simplexSet 7)) at hr
  rw [IntegrableOn]
  simpa only [neg_re, ofReal_re, neg_neg] using hr

private theorem i1PInt_zero_eq_real :
    i1PInt 0 = -((∫ x in simplexSet 7, i1ZeroDensity (simplexPoint x) : ℝ) : ℂ) := by
  simp only [i1PInt, mul_zero, add_zero, sub_zero, i1ZeroIntegrand_eq, integral_neg,
    integral_complex_ofReal]

private def i1SliceEquiv : ((Fin 6 → ℝ) × ℝ) ≃ᵐ (Fin 7 → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last 6)).symm

private theorem i1SliceEquiv_apply (v : (Fin 6 → ℝ) × ℝ) :
    i1SliceEquiv v = Fin.snoc v.1 v.2 := by
  rw [i1SliceEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change @Fin.insertNth 6 (fun _ => ℝ) (Fin.last 6) v.2 v.1 = _
  exact Fin.insertNth_last' _ _

private theorem measurePreserving_i1SliceEquiv : MeasurePreserving i1SliceEquiv :=
  ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last 6)).symm _).comp
    Measure.measurePreserving_swap

private theorem preimage_i1SliceEquiv :
    i1SliceEquiv ⁻¹' chengWuSet (0 : Fin 7) = chengWuSet (0 : Fin 6) ×ˢ Ioi (0 : ℝ) := by
  ext v
  obtain ⟨w, t⟩ := v
  simp only [mem_preimage, i1SliceEquiv_apply, mem_prod, mem_Ioi, mem_chengWuSet,
    Fin.forall_iff_succAbove (Fin.last 6), Fin.succAbove_last, Fin.snoc_castSucc,
    Fin.snoc_last, show (0 : Fin 7) = (0 : Fin 6).castSucc by decide]
  tauto

private theorem i1Slice_update (w : Fin 6 → ℝ) (t : ℝ) :
    (Function.update (Fin.snoc (Fin.snoc w 0) (1 - w 0)) 6 t : Fin 8 → ℝ) =
      Fin.snoc (Fin.snoc w t) (1 - w 0) := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [Function.update_of_ne (by decide : Fin.last 7 ≠ 6),
      Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      calc
        _ = t := by
          rw [show (Fin.last 6).castSucc = (6 : Fin 8) by decide, Function.update_self]
        _ = _ := by rw [Fin.snoc_castSucc, Fin.snoc_last]
    | cast j =>
      have hne : (j.castSucc.castSucc : Fin 8) ≠ 6 := by
        intro h
        have hval := congrArg Fin.val h
        exact (Nat.not_lt_of_ge (Nat.le_of_eq hval.symm)) j.isLt
      simp only [Function.update_of_ne hne, Fin.snoc_castSucc]

private theorem i1Slice_positive {w : Fin 6 → ℝ} (hw : w ∈ chengWuSet (0 : Fin 6))
    (i : Fin 8) (hi : i ≠ 6) : 0 < (Fin.snoc (Fin.snoc w 0) (1 - w 0) : Fin 8 → ℝ) i := by
  obtain ⟨hw1, hw2⟩ := mem_chengWuSet.mp hw
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using sub_pos.mpr hw2
  | cast j =>
    induction j using Fin.lastCases with
    | last => exact (hi (by decide)).elim
    | cast j => simpa only [Fin.snoc_castSucc] using hw1 j

/-- The remaining integrand on the Cheng–Wu section after the middle photon is integrated. -/
@[expose] noncomputable def i1PhotonPeriodKernel (w : Fin 6 → ℝ) : ℝ :=
  let y := Fin.snoc (Fin.snoc w 0) (1 - w 0)
  let b := i1U (Function.update y 6 0)
  let d := i1F (Function.update y 6 0)
  let a := i1U (Function.update y 6 1) - b
  let c := i1F (Function.update y 6 1) - d
  let q := i1Q (Function.update y 6 0)
  q * (a / (a * d - b * c) ^ 2 * Real.log (a * d / (b * c)) -
    1 / (d * (a * d - b * c)))

private theorem i1ZeroDensity_integral_chengWu :
    (∫ x in simplexSet 7, i1ZeroDensity (simplexPoint x)) =
      ∫ w in chengWuSet (0 : Fin 6), i1PhotonPeriodKernel w := by
  let f : (Fin 7 → ℝ) → ℝ := fun w => i1ZeroDensity (Fin.snoc w (1 - w 0))
  have hproj := QED.Integration.ChengWu.integral_simplex_chengWu (0 : Fin 7)
    i1ZeroDensity i1ZeroDensity_smul
  have hfi : IntegrableOn f (chengWuSet (0 : Fin 7)) :=
    (QED.Integration.ChengWu.integrableOn_simplex_chengWu_iff (0 : Fin 7)
      i1ZeroDensity i1ZeroDensity_smul).mp i1ZeroDensity_integrable
  have hprod := (measurePreserving_i1SliceEquiv.integrableOn_comp_preimage
    i1SliceEquiv.measurableEmbedding).mpr hfi
  have hchange := measurePreserving_i1SliceEquiv.setIntegral_preimage_emb
    i1SliceEquiv.measurableEmbedding f (chengWuSet (0 : Fin 7))
  rw [preimage_i1SliceEquiv, Measure.volume_eq_prod] at hchange hprod
  refine hproj.trans (hchange.symm.trans ((setIntegral_prod _ hprod).trans ?_))
  refine setIntegral_congr_fun (measurableSet_chengWuSet _) fun w hw => ?_
  have hslice := integral_Ioi_i1Photon (i1Slice_positive hw)
  change _ = i1PhotonPeriodKernel w
  simp only [i1SliceEquiv_apply, Function.comp_apply, f, Fin.snoc_castSucc,
    show (0 : Fin 7) = (0 : Fin 6).castSucc by decide]
  simpa only [i1ZeroDensity, i1Slice_update, i1PhotonPeriodKernel] using hslice

/-- The value at zero is the negative of a six-dimensional real period. -/
theorem i1PInt_zero_eq_photonPeriod :
    i1PInt 0 = -((∫ w in chengWuSet (0 : Fin 6), i1PhotonPeriodKernel w : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_real, i1ZeroDensity_integral_chengWu]

end QED.ThreeLoopE
