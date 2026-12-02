/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3DotIntegrand
import QED.DimReg.ThreeLoopVal8FiberScale
public import QED.DimReg.VacuumTwoMass

/-!
# Integrating the common radial scale of the dotted I₃

Split the two outside pair sums into their common radius and ratio.
Rescale the bubble sum at fixed radius. The resulting radius integral
has the two beta-prime parameters `1 + 3ε` and `1 - 4ε`.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

/-- Lebesgue measure on the positive half-line. -/
noncomputable def i3RadiusMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- Lebesgue measure on the open unit interval. -/
noncomputable def i3RatioMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The three independent positive pair sums. -/
noncomputable def i3RadiiMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => i3RadiusMeasure)

private theorem i3RadiiMeasure_eq : i3RadiiMeasure = volume.restrict (posOrthant 3) := by
  change Measure.pi (fun _ : Fin 3 => volume.restrict (Ioi (0 : ℝ))) =
    (Measure.pi (fun _ : Fin 3 => volume)).restrict (posOrthant 3)
  rw [show posOrthant 3 = Set.univ.pi (fun _ => Ioi (0 : ℝ)) by
    ext x; simp [mem_posOrthant]]
  exact (Measure.restrict_pi_pi _ _).symm

theorem i3Radii_mp :
    MeasurePreserving vacuumTwoMassEquiv i3RadiiMeasure
      (i3RadiusMeasure.prod pairOrthantMeasure) := by
  have H := measurePreserving_vacuumTwoMassEquiv.restrict_preimage
    (s := Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  rw [preimage_vacuumTwoMassEquiv, ← i3RadiiMeasure_eq] at H
  change MeasurePreserving vacuumTwoMassEquiv i3RadiiMeasure
    (((volume : Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0))) at H
  rw [← Measure.prod_restrict] at H
  exact H

theorem i3PairConeMeasure_eq : pairConeMeasure = i3RadiusMeasure.prod i3RatioMeasure :=
  (Measure.prod_restrict _ _).symm

instance i3RadiusMeasure_sigmaFinite : SigmaFinite i3RadiusMeasure := by
  unfold i3RadiusMeasure
  infer_instance

instance i3RatioMeasure_sigmaFinite : SigmaFinite i3RatioMeasure := by
  unfold i3RatioMeasure
  infer_instance

private noncomputable def i3RadialSwap : (ℝ × ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodAssoc.symm.trans <| MeasurableEquiv.prodComm.trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

private theorem i3RadialSwap_mp :
    MeasurePreserving i3RadialSwap
      (i3RadiusMeasure.prod (i3RadiusMeasure.prod i3RatioMeasure))
      (i3RatioMeasure.prod (i3RadiusMeasure.prod i3RadiusMeasure)) := by
  have h₁ := (measurePreserving_prodAssoc i3RadiusMeasure i3RadiusMeasure i3RatioMeasure).symm
  have h₂ := Measure.measurePreserving_swap (μ := i3RadiusMeasure.prod i3RadiusMeasure)
    (ν := i3RatioMeasure)
  have h₃ := (MeasurePreserving.id i3RatioMeasure).prod
    (Measure.measurePreserving_swap (μ := i3RadiusMeasure) (ν := i3RadiusMeasure))
  exact h₃.comp (h₂.comp h₁)

private noncomputable def i3RadiusIntegrand (ε : ℂ) (x s u v : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * i3DotPairIntegrand ε x u v (p.1 * s) (p.1 * (1 - s)) p.2

private theorem integral_i3RadiusIntegrand (ε : ℂ) {x s u v : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hε : |ε.re| < 1 / 40)
    (hi : Integrable (i3RadiusIntegrand ε x s u v) (i3RadiusMeasure.prod i3RadiusMeasure)) :
    (∫ p, i3RadiusIntegrand ε x s u v p ∂(i3RadiusMeasure.prod i3RadiusMeasure)) =
      (∫ t in Ioi (0 : ℝ), (x : ℂ) * i3FIntegrand ε (x,s,u,v,t)) *
        (Gamma (1 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (2 - ε)) := by
  let c (ρ : ℝ) := ρ * (i3RatioProduct s / i3RatioProduct x)
  have hcm : Measurable c := by unfold c; fun_prop
  have hc : ∀ᵐ ρ ∂i3RadiusMeasure, 0 < c ρ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with ρ hρ
    exact mul_pos hρ (div_pos (i3RatioProduct_pos hs) (i3RatioProduct_pos hx))
  have hm : Measurable (i3RadiusIntegrand ε x s u v) := by
    unfold i3RadiusIntegrand i3DotPairIntegrand i3DotPairPoly i3RatioProduct
    fun_prop
  obtain ⟨hI, he⟩ := integral_prod_scalePositiveFiber hcm hc hm hi
  change (∫ z, i3RadiusIntegrand ε x s u v z ∂(i3RadiusMeasure.prod i3RadiusMeasure)) = _ at he
  rw [he, integral_prod_symm _ hI, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hρ (ρ : ℝ) (hρ' : ρ ∈ Ioi (0 : ℝ)) :
      scalePositiveFiber c (i3RadiusIntegrand ε x s u v) (ρ,t) =
        i3DotRadialWeight ε x s t *
          betaPrimeIntegrand (1 + 3 * ε) (1 - 4 * ε) (i3DotRadialScale x s u v t) ρ := by
    rw [scalePositiveFiber, i3RadiusIntegrand, Complex.real_smul, ← mul_assoc,
      ← ofReal_mul, mul_comm (c ρ) ρ]
    exact i3DotPairIntegrand_radial ε hx hs ht hρ'
  change (∫ ρ in Ioi (0 : ℝ), scalePositiveFiber c (i3RadiusIntegrand ε x s u v) (ρ,t)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hρ, integral_const_mul]
  have hA : 0 < (1 + 3 * ε).re := by
    have H := abs_lt.mp hε
    simp [add_re, mul_re]
    linarith
  have hB : 0 < (1 - 4 * ε).re := by
    have H := abs_lt.mp hε
    simp [sub_re, mul_re]
    linarith
  rw [integral_betaPrime hA hB (i3DotRadialScale_pos hx hs ht), ← mul_assoc,
    i3DotRadialWeight_eq ε hx hs ht, show 1 + 3 * ε + (1 - 4 * ε) = 2 - ε by ring]

/-- At fixed fractions, integrating the three pair sums gives a beta-prime
factor times the two remaining source integrations. -/
theorem integral_i3DotPairIntegrand (ε : ℂ) {x u v : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hε : |ε.re| < 1 / 40)
    (hi : Integrable (fun r : Fin 3 → ℝ =>
      i3DotPairIntegrand ε x u v (r 0) (r 1) (r 2)) i3RadiiMeasure) :
    (∫ r : Fin 3 → ℝ, i3DotPairIntegrand ε x u v (r 0) (r 1) (r 2) ∂i3RadiiMeasure) =
      (∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ), (x : ℂ) * i3FIntegrand ε (x,s,u,v,t)) *
        (Gamma (1 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (2 - ε)) := by
  let f (z : ℝ × ℝ × ℝ) := i3DotPairIntegrand ε x u v z.2.1 z.2.2 z.1
  have H (z : ℝ × ℝ × ℝ) : vacuumTwoMassEquiv.symm z = ![z.2.1,z.2.2,z.1] := by
    apply vacuumTwoMassEquiv.injective
    simp [vacuumTwoMassEquiv_apply]
  have hF : Integrable f (i3RadiusMeasure.prod pairOrthantMeasure) := by
    have h := (i3Radii_mp.symm.integrable_comp_emb
      vacuumTwoMassEquiv.symm.measurableEmbedding).mpr hi
    simpa [Function.comp_def, H, f] using h
  have heF : (∫ r : Fin 3 → ℝ, i3DotPairIntegrand ε x u v (r 0) (r 1) (r 2) ∂i3RadiiMeasure) =
      ∫ z, f z ∂(i3RadiusMeasure.prod pairOrthantMeasure) := by
    have h := i3Radii_mp.symm.integral_comp' (fun r : Fin 3 → ℝ =>
      i3DotPairIntegrand ε x u v (r 0) (r 1) (r 2))
    simpa [H, f] using h.symm
  have hm : Measurable (fun z : ℝ × ℝ × ℝ => pairCone (fun p => f (z.1,p)) z.2) := by
    unfold pairCone f i3DotPairIntegrand i3DotPairPoly i3RatioProduct
    fun_prop
  obtain ⟨hC, heC⟩ := integral_prod_pairCone hF hm.aestronglyMeasurable
  change (∫ z, f z ∂(i3RadiusMeasure.prod pairOrthantMeasure)) =
    (∫ z : ℝ × ℝ × ℝ, pairCone (fun p => f (z.1,p)) z.2
      ∂(i3RadiusMeasure.prod pairConeMeasure)) at heC
  rw [heF, heC]
  change Integrable _ (i3RadiusMeasure.prod pairConeMeasure) at hC
  change (∫ z : ℝ × ℝ × ℝ, pairCone (fun p => f (z.1,p)) z.2
    ∂(i3RadiusMeasure.prod pairConeMeasure)) = _
  rw [i3PairConeMeasure_eq] at hC ⊢
  let g (z : ℝ × ℝ × ℝ) := i3RadiusIntegrand ε x z.1 u v z.2
  have eg (z : ℝ × ℝ × ℝ) :
      pairCone (fun p => f ((i3RadialSwap.symm z).1,p)) (i3RadialSwap.symm z).2 = g z := rfl
  have eg' : (fun z : ℝ × ℝ × ℝ => pairCone (fun p => f (z.1,p)) z.2) ∘
      i3RadialSwap.symm = g := funext eg
  have hiG : Integrable g (i3RatioMeasure.prod (i3RadiusMeasure.prod i3RadiusMeasure)) := by
    have H := (i3RadialSwap_mp.symm.integrable_comp_emb
      i3RadialSwap.symm.measurableEmbedding).mpr hC
    rw [eg'] at H
    exact H
  rw [← i3RadialSwap_mp.symm.integral_comp' (fun z : ℝ × ℝ × ℝ =>
    pairCone (fun p => f (z.1,p)) z.2)]
  change (∫ z, (((fun q : ℝ × ℝ × ℝ => pairCone (fun p => f (q.1,p)) q.2) ∘
    i3RadialSwap.symm) z) ∂(i3RatioMeasure.prod (i3RadiusMeasure.prod i3RadiusMeasure))) = _
  rw [eg', integral_prod _ hiG, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hiG.prod_right_ae, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with s hI hs
  exact integral_i3RadiusIntegrand ε hx hs hε hI

end QED.ThreeLoopD
