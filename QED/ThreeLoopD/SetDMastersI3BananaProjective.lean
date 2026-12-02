/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaDensity
import QED.DimReg.ThreeLoopFaceConv

/-!
# The angular integrals of the absolutely convergent banana faces

The paired cone substitutions isolate a final positive radius. Its
Beta integral gives the Gamma factor converting the Lee–Pomeransky
integrals to angular integrals.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

theorem bananaTriple_ae :
    ∀ᵐ z : (ℝ × ℝ) × ℝ ∂bananaAngles.prod bananaAngle,
      z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 := by
  have ha := (Measure.quasiMeasurePreserving_fst (μ := bananaAngles)
    (ν := bananaAngle)).ae bananaAngles_ae
  have hb : ∀ᵐ u : ℝ ∂bananaAngle, u ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha, Measure.quasiMeasurePreserving_snd.ae hb] with z h1 h2
  exact ⟨h1.1,h1.2,h2⟩

private theorem bananaConePull_measurable {f : (Fin 4 → ℝ) → ℂ} (hm : Measurable f) :
    Measurable (bananaConePull f) := by
  unfold bananaConePull
  refine Measurable.smul (by fun_prop : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    z.2.1 * z.2.2) (hm.comp ?_)
  rw [measurable_pi_iff]
  intro j
  fin_cases j
  · change Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 * z.1.1)
    fun_prop
  · change Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 * (1 - z.1.1))
    fun_prop
  · change Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2 * z.1.2)
    fun_prop
  · change Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2 * (1 - z.1.2))
    fun_prop

private noncomputable def bananaRadialReorder : ((ℝ × ℝ) × ℝ) × ℝ ≃ᵐ
    (ℝ × ℝ) × (ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm)

private theorem bananaRadialReorder_mp :
    MeasurePreserving bananaRadialReorder ((bananaAngles.prod bananaAngle).prod bananaRadius)
      (bananaAngles.prod pairConeMeasure) := by
  have he : pairConeMeasure = bananaRadius.prod bananaAngle :=
    (Measure.prod_restrict _ _).symm
  rw [he]
  exact ((MeasurePreserving.id bananaAngles).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc bananaAngles bananaAngle bananaRadius)

private theorem bananaRadial_beta (vac : Bool) {ε : ℂ} (ha : 0 < (3 * ε - 2).re)
    (hb : 0 < (4 - 4 * ε).re) {z : (ℝ × ℝ) × ℝ}
    (hx : z.1.1 ∈ Ioo (0 : ℝ) 1) (hy : z.1.2 ∈ Ioo (0 : ℝ) 1)
    (hu : z.2 ∈ Ioo (0 : ℝ) 1) :
    (∫ r, bananaRawDensity vac ε (bananaRadialReorder (z,r)) ∂bananaRadius) =
      bananaAngularDensity vac ε z *
        (Gamma (3 * ε - 2) * Gamma (4 - 4 * ε) / Gamma (2 - ε)) := by
  have hK := bananaCombine_pos vac hx hy hu
  have hin : (∫ r in Ioi (0 : ℝ), betaPrimeIntegrand (3 * ε - 2) (4 - 4 * ε)
      (bananaCombine vac z.1.1 z.1.2 z.2) r) =
      (bananaCombine vac z.1.1 z.1.2 z.2 : ℂ) ^ (-(3 * ε - 2)) *
        (Gamma (3 * ε - 2) * Gamma (4 - 4 * ε) / Gamma (2 - ε)) := by
    rw [integral_betaPrime ha hb hK, show 3 * ε - 2 + (4 - 4 * ε) = 2 - ε by ring]
  change (∫ r in Ioi (0 : ℝ),
    ((bananaFractionProduct z.1.1 * bananaFractionProduct z.1.2 : ℝ) : ℂ) ^ (-ε) *
    (bananaFractionProduct z.2 : ℂ) ^ (ε - 1) *
    betaPrimeIntegrand (3 * ε - 2) (4 - 4 * ε) (bananaCombine vac z.1.1 z.1.2 z.2) r) = _
  rw [integral_const_mul, hin, show -(3 * ε - 2) = 2 - 3 * ε by ring,
    bananaAngularDensity]
  simp only [mul_assoc]

/-- On the absolute convergence strip, I₁₂ and I₁₃ both reduce to angular integrals. -/
theorem bananaLP_eq_angular (vac : Bool) {ε : ℂ} (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    Integrable (bananaAngularDensity vac ε) (bananaAngles.prod bananaAngle) ∧
    bananaLP vac ε = bananaAngular vac ε *
      (Gamma (3 * ε - 2) * Gamma (4 - 4 * ε) / Gamma (2 - ε)) := by
  let f := lpIntegrand (fun x : Fin 4 → ℝ => (bananaPoly vac).eval x) (fun _ => 1) (i3PhysDim ε)
  have hm : Measurable f := measurable_lpIntegrand (continuous_npolyEval _).measurable _ _
  obtain ⟨hi,hLP⟩ := bananaLP_eq_integral vac hε hε'
  obtain ⟨hiP,hP⟩ := integral_bananaConePull hm hi
  obtain ⟨hiR,hR⟩ := integral_bananaRadialPull (bananaConePull_measurable hm) hiP
  have hc : ∀ᵐ q : ℝ × ℝ ∂pairConeMeasure,
      0 < q.1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
  have he : bananaRadialPull (bananaConePull f) =ᵐ[bananaAngles.prod pairConeMeasure]
      bananaRawDensity vac ε := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae bananaAngles_ae,
      Measure.quasiMeasurePreserving_snd.ae hc] with z h1 h2
    exact bananaRadialPull_eq vac ε h1.1 h1.2 h2.1 h2.2
  have hI := hiR.congr he
  have hV := integral_congr_ae he
  have hIR := (bananaRadialReorder_mp.integrable_comp_emb
    bananaRadialReorder.measurableEmbedding).mpr hI
  have hVR := bananaRadialReorder_mp.integral_comp' (bananaRawDensity vac ε)
  have ha : 0 < (3 * ε - 2).re := by norm_num [mul_re,sub_re]; linarith
  have hb : 0 < (4 - 4 * ε).re := by norm_num [mul_re,sub_re]; linarith
  have hd : 0 < (2 - ε).re := by norm_num [sub_re]; linarith
  let B := Gamma (3 * ε - 2) * Gamma (4 - 4 * ε) / Gamma (2 - ε)
  have hB : B ≠ 0 := div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos ha)
    (Gamma_ne_zero_of_re_pos hb)) (Gamma_ne_zero_of_re_pos hd)
  have hβ : (fun z => ∫ r, bananaRawDensity vac ε (bananaRadialReorder (z,r)) ∂bananaRadius)
      =ᵐ[bananaAngles.prod bananaAngle] fun z => bananaAngularDensity vac ε z * B := by
    filter_upwards [bananaTriple_ae] with z hz
    exact bananaRadial_beta vac ha hb hz.1 hz.2.1 hz.2.2
  have hC := hIR.integral_prod_left.congr hβ
  refine ⟨(hC.mul_const B⁻¹).congr (Filter.Eventually.of_forall fun z => by
    change bananaAngularDensity vac ε z * B * B⁻¹ = bananaAngularDensity vac ε z
    rw [mul_assoc, mul_inv_cancel₀ hB, mul_one]), ?_⟩
  rw [hLP, lpIntegral, hP, hR, hV, ← hVR]
  change (∫ z, (bananaRawDensity vac ε ∘ bananaRadialReorder) z
    ∂((bananaAngles.prod bananaAngle).prod bananaRadius)) = bananaAngular vac ε * B
  rw [integral_prod _ hIR]
  simp only [Function.comp_apply]
  rw [integral_congr_ae hβ, integral_mul_const, bananaAngular]

end QED.ThreeLoopD
