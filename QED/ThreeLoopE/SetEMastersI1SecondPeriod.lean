/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Analytic
public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.Integration.ChengWu
import QED.Integration.SymanzikIntegrability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projective triple-cross integral after two photon integrations

On the section y₀ + y₄ = 1 each photon can range independently over the
positive ray. The zero-regulator majorant justifies the projective and
product-measure changes of variables.
-/

public section

open MeasureTheory Set Complex
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.ChengWu (chengWuSet mem_chengWuSet measurableSet_chengWuSet)
open QED.Integration.TwoLoop (simplexSwap simplexPoint_simplexSwap simplexSwapEquiv
  measurePreserving_simplexSwap preimage_simplexSwap integrableOn_comp_simplexSwap_iff)

namespace QED.ThreeLoopE

/-- Real homogeneous projective density at zero regulator. -/
@[expose] noncomputable def i1ProjectedZeroDensity (y : Fin 8 → ℝ) : ℝ :=
  i1Q y / (i1U y * i1F y ^ 2)

private theorem i1ProjectedZeroIntegrand_eq (y : Fin 8 → ℝ) :
    -(i1Q y : ℂ) * (i1U y : ℂ) ^ (-1 : ℂ) * (i1F y : ℂ) ^ (-2 : ℂ) =
      -(i1ProjectedZeroDensity y : ℂ) := by
  rw [cpow_neg_one, show (-2 : ℂ) = -(2 : ℕ) by norm_num, cpow_neg, cpow_natCast]
  rw [i1ProjectedZeroDensity, ofReal_div, ofReal_mul, ofReal_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The zero-regulator density has degree minus eight. -/
theorem i1ProjectedZeroDensity_smul (y : Fin 8 → ℝ) (hy : ∀ i, 0 < y i)
    (t : ℝ) (ht : 0 < t) :
    i1ProjectedZeroDensity (t • y) = (t ^ 8)⁻¹ • i1ProjectedZeroDensity y := by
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
  rw [i1ProjectedZeroDensity, i1ProjectedZeroDensity, hU, hF, hQ, smul_eq_mul]
  field_simp [hu.ne', hf.ne', ht.ne']

/-- The real projective density is absolutely integrable on the simplex. -/
theorem i1ProjectedZeroDensity_integrable :
    IntegrableOn (fun x : Fin 7 → ℝ => i1ProjectedZeroDensity (simplexPoint x)) (simplexSet 7) := by
  have h := integrableOn_i1PIntIntegrand (ε := 0) (by norm_num)
  simp only [mul_zero, add_zero, sub_zero, i1ProjectedZeroIntegrand_eq] at h
  have hr := (Complex.reCLM.integrable_comp h).neg
  change Integrable (fun x => - (-(i1ProjectedZeroDensity (simplexPoint x) : ℂ)).re)
    (volume.restrict (simplexSet 7)) at hr
  rw [IntegrableOn]
  simpa only [neg_re, ofReal_re, neg_neg] using hr

/-- The complex parametric integral at zero is the negative real projective integral. -/
theorem i1PInt_zero_eq_projectedReal :
    i1PInt 0 = -((∫ x in simplexSet 7, i1ProjectedZeroDensity (simplexPoint x) : ℝ) : ℂ) := by
  simp only [i1PInt, mul_zero, add_zero, sub_zero, i1ProjectedZeroIntegrand_eq, integral_neg,
    integral_complex_ofReal]

private def i1ElectronSwap : Fin 8 ≃ Fin 8 := Equiv.swap 4 7

private noncomputable def i1ElectronChartDensity (y : Fin 8 → ℝ) : ℝ :=
  i1ProjectedZeroDensity (y ∘ i1ElectronSwap)

private theorem i1ElectronChartDensity_smul (y : Fin 8 → ℝ) (hy : ∀ i, 0 < y i) {t : ℝ}
    (ht : 0 < t) : i1ElectronChartDensity (t • y) = (t ^ 8)⁻¹ • i1ElectronChartDensity y :=
  i1ProjectedZeroDensity_smul (y ∘ i1ElectronSwap) (fun i => hy (i1ElectronSwap i)) t ht

private theorem i1ElectronChartDensity_comp (x : Fin 7 → ℝ) :
    i1ElectronChartDensity (simplexPoint x) =
      i1ProjectedZeroDensity (simplexPoint (simplexSwap (4 : Fin 7) x)) := by
  apply congrArg i1ProjectedZeroDensity
  funext i
  exact (simplexPoint_simplexSwap (4 : Fin 7) x i).symm

/-- Split a finite real coordinate space into its first coordinates and its last coordinate. -/
@[expose] def i1SplitLast (n : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) ≃ᵐ (Fin (n + 2) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm

/-- The product-coordinate map appends the last coordinate. -/
theorem i1SplitLast_apply (n : ℕ) (v : (Fin (n + 1) → ℝ) × ℝ) :
    i1SplitLast n v = Fin.snoc v.1 v.2 := by
  rw [i1SplitLast, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change @Fin.insertNth (n + 1) (fun _ => ℝ) (Fin.last (n + 1)) v.2 v.1 = _
  exact Fin.insertNth_last' _ _

/-- Splitting off one coordinate preserves the product volume. -/
theorem measurePreserving_i1SplitLast (n : ℕ) : MeasurePreserving (i1SplitLast n) :=
  ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm _).comp
    Measure.measurePreserving_swap

private theorem preimage_i1SplitLast (n : ℕ) :
    i1SplitLast n ⁻¹' chengWuSet (0 : Fin (n + 2)) =
      chengWuSet (0 : Fin (n + 1)) ×ˢ Ioi (0 : ℝ) := by
  ext v
  obtain ⟨w, t⟩ := v
  simp only [mem_preimage, i1SplitLast_apply, mem_prod, mem_Ioi, mem_chengWuSet,
    Fin.forall_iff_succAbove (Fin.last (n + 1)), Fin.succAbove_last, Fin.snoc_castSucc,
    Fin.snoc_last, show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc by simp]
  tauto

private theorem i1LastFubini {n : ℕ} (f : (Fin (n + 2) → ℝ) → ℝ)
    (hf : IntegrableOn f (chengWuSet (0 : Fin (n + 2)))) :
    IntegrableOn (fun w => ∫ t in Ioi (0 : ℝ), f (Fin.snoc w t))
      (chengWuSet (0 : Fin (n + 1))) ∧
    (∫ w in chengWuSet (0 : Fin (n + 2)), f w) =
      ∫ w in chengWuSet (0 : Fin (n + 1)), ∫ t in Ioi (0 : ℝ), f (Fin.snoc w t) := by
  have hp := measurePreserving_i1SplitLast n
  have hprod := (hp.integrableOn_comp_preimage (i1SplitLast n).measurableEmbedding).mpr hf
  have hchange := hp.setIntegral_preimage_emb (i1SplitLast n).measurableEmbedding f
    (chengWuSet (0 : Fin (n + 2)))
  rw [preimage_i1SplitLast, Measure.volume_eq_prod] at hchange hprod
  have hint := hprod
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  have hg := hint.integral_prod_left
  constructor
  · rw [IntegrableOn]
    simpa only [i1SplitLast_apply, Function.comp_apply] using hg
  · refine hchange.symm.trans ((setIntegral_prod _ hprod).trans ?_)
    simp only [i1SplitLast_apply, Function.comp_apply]

private def i1ElectronChart (w : Fin 7 → ℝ) : Fin 8 → ℝ :=
  Fin.snoc w (1 - w 0) ∘ i1ElectronSwap

/-- The projective gauge y₀ + y₄ = 1, with the last photon still free. -/
@[expose] def i1ElectronGauge (w : Fin 5 → ℝ) : Fin 8 → ℝ :=
  ![w 0, w 1, w 2, w 3, 1 - w 0, 0, 0, w 4]

private theorem i1ElectronChart_update (w : Fin 5 → ℝ) (u t : ℝ) :
    i1ElectronChart (Fin.snoc (Fin.snoc w u) t) =
      Function.update (Function.update (i1ElectronGauge w) 5 u) 6 t := by
  funext i
  fin_cases i <;> rfl

private theorem i1ElectronTwoSlice (w : Fin 5 → ℝ) (hw : w ∈ chengWuSet (0 : Fin 5)) :
    (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      i1ProjectedZeroDensity (i1ElectronChart (Fin.snoc (Fin.snoc w u) t))) =
      i1TwoPhotonKernel (i1ElectronGauge w) := by
  obtain ⟨hp, hlt⟩ := mem_chengWuSet.mp hw
  simp_rw [i1ElectronChart_update, i1ProjectedZeroDensity]
  exact integral_Ioi_i1TwoPhoton (hp 0) (hp 1) (hp 2) (hp 3) (sub_pos.mpr hlt) (hp 4)

private theorem i1ElectronProjectiveIntegral :
    IntegrableOn (fun w => i1TwoPhotonKernel (i1ElectronGauge w)) (chengWuSet (0 : Fin 5)) ∧
    (∫ x in simplexSet 7, i1ProjectedZeroDensity (simplexPoint x)) =
      ∫ w in chengWuSet (0 : Fin 5), i1TwoPhotonKernel (i1ElectronGauge w) := by
  have hp := measurePreserving_simplexSwap (4 : Fin 7)
  have he := (simplexSwapEquiv (4 : Fin 7)).measurableEmbedding
  have hswap := hp.setIntegral_preimage_emb he
    (fun x => i1ProjectedZeroDensity (simplexPoint x)) (simplexSet 7)
  rw [preimage_simplexSwap] at hswap
  have hproj := QED.Integration.ChengWu.integral_simplex_chengWu (0 : Fin 7)
    i1ElectronChartDensity (fun y hy t ht => i1ElectronChartDensity_smul y hy ht)
  have hi := (integrableOn_comp_simplexSwap_iff (4 : Fin 7)).mpr i1ProjectedZeroDensity_integrable
  have hk : IntegrableOn (fun x => i1ElectronChartDensity (simplexPoint x)) (simplexSet 7) := by
    change IntegrableOn (fun x => i1ProjectedZeroDensity (simplexPoint (simplexSwap 4 x)))
      (simplexSet 7) at hi
    simpa only [i1ElectronChartDensity_comp] using hi
  let f : (Fin 7 → ℝ) → ℝ := fun w => i1ProjectedZeroDensity (i1ElectronChart w)
  have hf : IntegrableOn f (chengWuSet (0 : Fin 7)) :=
    (QED.Integration.ChengWu.integrableOn_simplex_chengWu_iff (0 : Fin 7)
      i1ElectronChartDensity (fun y hy t ht => i1ElectronChartDensity_smul y hy ht)).mp hk
  obtain ⟨h6, hv6⟩ := i1LastFubini (n := 5) f hf
  obtain ⟨h5, hv5⟩ := i1LastFubini (n := 4) _ h6
  refine ⟨?_, ?_⟩
  · exact h5.congr_fun i1ElectronTwoSlice (measurableSet_chengWuSet _)
  rw [← hswap, ← show (fun x => i1ElectronChartDensity (simplexPoint x)) =
    (fun x => i1ProjectedZeroDensity (simplexPoint (simplexSwap (4 : Fin 7) x))) from
      funext i1ElectronChartDensity_comp]
  refine hproj.trans (hv6.trans (hv5.trans ?_))
  exact setIntegral_congr_fun (measurableSet_chengWuSet _) i1ElectronTwoSlice

/-- The projective real integral at zero regulator after two photon integrations. -/
theorem i1PInt_zero_eq_twoPhotonPeriod :
    i1PInt 0 =
      -((∫ w in chengWuSet (0 : Fin 5), i1TwoPhotonKernel (i1ElectronGauge w) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_projectedReal, i1ElectronProjectiveIntegral.2]

/-- The absolutely integrable density after the first two photon integrations. -/
theorem integrableOn_i1TwoPhotonPeriod :
    IntegrableOn (fun w => i1TwoPhotonKernel (i1ElectronGauge w)) (chengWuSet (0 : Fin 5)) :=
  i1ElectronProjectiveIntegral.1

/-- Gauge representative of the electron parameters, prior to inserting the last photon. -/
@[expose] def i1ElectronSection (z : Fin 4 → ℝ) : Fin 8 → ℝ :=
  i1ElectronGauge (Fin.snoc z 0)

private theorem i1ElectronGauge_snoc (z : Fin 4 → ℝ) (t : ℝ) :
    i1ElectronGauge (Fin.snoc z t) = Function.update (i1ElectronSection z) 7 t := by
  funext i
  fin_cases i <;> rfl

/-- Separate the last photon from the four independent electron coordinates. -/
theorem i1PInt_zero_eq_lastPhotonIntegral :
    i1PInt 0 =
      -((∫ z in chengWuSet (0 : Fin 4), ∫ t in Ioi (0 : ℝ),
        i1TwoPhotonKernel (Function.update (i1ElectronSection z) 7 t) : ℝ) : ℂ) := by
  have h := (i1LastFubini (n := 3) _ integrableOn_i1TwoPhotonPeriod).2
  simp only [i1ElectronGauge_snoc] at h
  rw [i1PInt_zero_eq_twoPhotonPeriod, h]

/-- Almost every fixed electron point has an integrable last-photon slice. -/
theorem ae_integrableOn_i1LastPhotonSlice :
    ∀ᵐ z ∂volume.restrict (chengWuSet (0 : Fin 4)),
      IntegrableOn (fun t => i1TwoPhotonKernel (Function.update (i1ElectronSection z) 7 t))
        (Ioi (0 : ℝ)) := by
  have he := measurePreserving_i1SplitLast 3
  have hg := (he.integrableOn_comp_preimage (i1SplitLast 3).measurableEmbedding).mpr
    integrableOn_i1TwoPhotonPeriod
  rw [preimage_i1SplitLast, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hg
  simpa only [Function.comp_apply, i1SplitLast_apply, i1ElectronGauge_snoc, IntegrableOn]
    using hg.prod_right_ae

/-- Integrating the last photon leaves an absolutely integrable electron density. -/
theorem integrableOn_i1LastPhotonIntegral :
    IntegrableOn (fun z => ∫ t in Ioi (0 : ℝ),
      i1TwoPhotonKernel (Function.update (i1ElectronSection z) 7 t))
      (chengWuSet (0 : Fin 4)) := by
  simpa only [i1ElectronGauge_snoc] using
    (i1LastFubini (n := 3) _ integrableOn_i1TwoPhotonPeriod).1

end QED.ThreeLoopE
