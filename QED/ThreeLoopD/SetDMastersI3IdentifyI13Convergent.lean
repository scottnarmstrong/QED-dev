/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaProjective
public import QED.ThreeLoopD.SetDMastersI3IdentifyI13Radial
import QED.DimReg.FeynmanJoin

/-!
# The angular and bubble integrals for the I₁₃ face

A common absolutely integrable density has two evaluations. The positive
radius gives Beta-prime and the projective angular expression. The
angle in the Feynman join gives two bubble factors at the same radius.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private def i13TripleCube : Set ((ℝ × ℝ) × ℝ) :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1

private noncomputable def i13TripleVolume : Measure ((ℝ × ℝ) × ℝ) :=
  ((volume : Measure ℝ).prod volume).prod volume

private instance : SigmaFinite i13TripleVolume := by
  unfold i13TripleVolume
  infer_instance

private theorem i13TripleCube_measurable : MeasurableSet i13TripleCube :=
  (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo

private theorem i13TripleVolume_restrict :
    i13TripleVolume.restrict i13TripleCube = bananaAngles.prod bananaAngle := by
  unfold i13TripleVolume i13TripleCube bananaAngles bananaAngle
  rw [Measure.prod_restrict, Measure.prod_restrict]

private noncomputable def i13Joined (ε : ℂ) (p : ℝ × ((ℝ × ℝ) × ℝ)) : ℂ :=
  let c := bananaFractionProduct p.2.1.1
  let b := bananaFractionProduct p.2.1.2
  ((c * b : ℝ) : ℂ) ^ (-ε) * (p.1 : ℂ) ^ (1 - ε) *
    feynmanJoin ε ε (p.1 + c⁻¹) (p.1 + b⁻¹) p.2.2

private theorem measurable_i13Joined (ε : ℂ) : Measurable (i13Joined ε) := by
  have H (f : ℝ × ((ℝ × ℝ) × ℝ) → ℝ) (hf : Measurable f) (w : ℂ) :
      Measurable (fun p => (f p : ℂ) ^ w) := (measurable_ofReal.comp hf).pow_const _
  unfold i13Joined feynmanJoin bananaFractionProduct
  dsimp only
  apply Measurable.mul (Measurable.mul (H _ (by fun_prop) _) (H _ (by fun_prop) _))
  exact Measurable.mul (Measurable.mul (H _ (by fun_prop) _) (H _ (by fun_prop) _))
    (H _ (by fun_prop) _)

private noncomputable def i13JoinedPref (ε : ℂ) (z : (ℝ × ℝ) × ℝ) : ℂ :=
  ((bananaFractionProduct z.1.1 * bananaFractionProduct z.1.2 : ℝ) : ℂ) ^ (-ε) *
    (bananaFractionProduct z.2 : ℂ) ^ (ε - 1) *
      (bananaCombine true z.1.1 z.1.2 z.2 : ℂ) ^ (-(2 * ε))

private theorem i13Joined_eq_beta (ε : ℂ) {t : ℝ}
    (ht : 0 < t) {z : (ℝ × ℝ) × ℝ} (hz : z ∈ i13TripleCube) :
    i13Joined ε (t,z) = i13JoinedPref ε z *
      betaPrimeIntegrand (2 - ε) (3 * ε - 2) (bananaCombine true z.1.1 z.1.2 z.2)⁻¹ t := by
  have hc := bananaCombine_pos true hz.1.1 hz.1.2 hz.2
  have hu : z.2 ∈ Ioo (0 : ℝ) 1 := hz.2
  unfold i13Joined i13JoinedPref betaPrimeIntegrand feynmanJoin
  dsimp only
  rw [show -(2 - ε + (3 * ε - 2)) = -(ε + ε) by ring,
    show 2 - ε - 1 = 1 - ε by ring]
  let k := bananaCombine true z.1.1 z.1.2 z.2
  have hK : z.2 * (t + (bananaFractionProduct z.1.1)⁻¹) +
      (1 - z.2) * (t + (bananaFractionProduct z.1.2)⁻¹) = k * (1 + k⁻¹ * t) := by
    have H : k * k⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    unfold k at H ⊢
    conv_rhs => rw [mul_add, mul_one, ← mul_assoc, H, one_mul]
    simp only [bananaCombine, ↓reduceIte, sub_zero, div_eq_mul_inv, one_mul]
    ring
  rw [hK, cpow_ofReal_mul hc.le (by positivity),
    show bananaFractionProduct z.2 = z.2 * (1 - z.2) from rfl,
    cpow_ofReal_mul hu.1.le (sub_nonneg.mpr hu.2.le), show -(ε + ε) = -(2 * ε) by ring]
  ring

private theorem i13JoinedPref_scale (ε : ℂ) {z : (ℝ × ℝ) × ℝ} (hz : z ∈ i13TripleCube) :
    i13JoinedPref ε z * (((bananaCombine true z.1.1 z.1.2 z.2)⁻¹ : ℝ) : ℂ) ^ (-(2 - ε)) =
      bananaAngularDensity true ε z := by
  let k := bananaCombine true z.1.1 z.1.2 z.2
  have hk : 0 < k := bananaCombine_pos true hz.1.1 hz.1.2 hz.2
  unfold i13JoinedPref bananaAngularDensity
  rw [ofReal_inv_cpow hk, mul_assoc _ ((k : ℂ) ^ (-(2 * ε))), ← cpow_add _ _
    (ofReal_ne_zero.mpr hk.ne'), show -(2 * ε) + -( -(2 - ε)) = 2 - 3 * ε by ring]

private theorem integral_i13Joined_radial {ε : ℂ} (ha : 0 < (2 - ε).re) (hb : 0 < (3 * ε - 2).re)
    (hA : Integrable (bananaAngularDensity true ε) (bananaAngles.prod bananaAngle)) :
    Integrable (i13Joined ε) (bananaRadius.prod (bananaAngles.prod bananaAngle)) ∧
    (∫ p, i13Joined ε p ∂(bananaRadius.prod (bananaAngles.prod bananaAngle))) =
      bananaAngular true ε * (Gamma (2 - ε) * Gamma (3 * ε - 2) / Gamma (2 * ε)) := by
  let k (z : (ℝ × ℝ) × ℝ) := (bananaCombine true z.1.1 z.1.2 z.2)⁻¹
  have hk (z : (ℝ × ℝ) × ℝ) (hz : z ∈ i13TripleCube) : 0 < k z :=
    inv_pos.mpr (bananaCombine_pos true hz.1.1 hz.1.2 hz.2)
  have he (t : ℝ) (ht : 0 < t) (z : (ℝ × ℝ) × ℝ) (hz : z ∈ i13TripleCube) :
      i13Joined ε (t,z) = i13JoinedPref ε z * betaPrimeIntegrand (2 - ε) (3 * ε - 2) (k z) t :=
    i13Joined_eq_beta ε ht hz
  have hpr : IntegrableOn (fun z => i13JoinedPref ε z * (k z : ℂ) ^ (-(2 - ε)))
      i13TripleCube i13TripleVolume := by
    rw [IntegrableOn, i13TripleVolume_restrict]
    refine hA.congr ?_
    filter_upwards [bananaTriple_ae] with z hz
    exact (i13JoinedPref_scale ε ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩).symm
  have hI := integrableOn_prod_betaPrime i13TripleCube_measurable ha hb
    (measurable_i13Joined ε).aestronglyMeasurable hk he hpr
  have hE := integral_prod_betaPrime i13TripleCube_measurable ha hb
    (measurable_i13Joined ε).aestronglyMeasurable hk he hpr
  rw [IntegrableOn, ← Measure.prod_restrict, i13TripleVolume_restrict] at hI
  rw [← Measure.prod_restrict, i13TripleVolume_restrict,
    show 2 - ε + (3 * ε - 2) = 2 * ε by ring] at hE
  refine ⟨hI, hE.trans ?_⟩
  congr 1
  unfold bananaAngular
  apply integral_congr_ae
  filter_upwards [bananaTriple_ae] with z hz
  exact i13JoinedPref_scale ε ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩

private noncomputable def i13BubbleAt (ε : ℂ) (t x : ℝ) : ℂ :=
  ((1 + bananaFractionProduct x * t : ℝ) : ℂ) ^ (-ε)

private theorem integral_i13Joined_angle {ε : ℂ} (hε : 0 < ε.re) {t : ℝ} (ht : 0 < t)
    {xy : ℝ × ℝ} (hx : xy.1 ∈ Ioo (0 : ℝ) 1) (hy : xy.2 ∈ Ioo (0 : ℝ) 1) :
    (∫ u, i13Joined ε (t,xy,u) ∂bananaAngle) =
      ((t : ℂ) ^ (1 - ε) * (Gamma ε ^ 2 / Gamma (2 * ε))) *
        (i13BubbleAt ε t xy.1 * i13BubbleAt ε t xy.2) := by
  let c := bananaFractionProduct xy.1
  let b := bananaFractionProduct xy.2
  have hc : 0 < c := bananaFractionProduct_pos hx
  have hb : 0 < b := bananaFractionProduct_pos hy
  have hct : 0 < t + c⁻¹ := by positivity
  have hbt : 0 < t + b⁻¹ := by positivity
  change (∫ u in Ioo (0 : ℝ) 1, ((c * b : ℝ) : ℂ) ^ (-ε) *
    (t : ℂ) ^ (1 - ε) * feynmanJoin ε ε (t + c⁻¹) (t + b⁻¹) u) = _
  rw [integral_const_mul, integral_feynmanJoin hε hε hct hbt, cpow_ofReal_mul hc.le hb.le]
  have h1 : c * (t + c⁻¹) = 1 + c * t := by
    rw [mul_add, mul_inv_cancel₀ hc.ne']
    ring
  have h2 : b * (t + b⁻¹) = 1 + b * t := by
    rw [mul_add, mul_inv_cancel₀ hb.ne']
    ring
  unfold i13BubbleAt
  change _ = _ * (((1 + c * t : ℝ) : ℂ) ^ (-ε) * ((1 + b * t : ℝ) : ℂ) ^ (-ε))
  rw [← h1, ← h2, cpow_ofReal_mul hc.le hct.le, cpow_ofReal_mul hb.le hbt.le,
    show ε + ε = 2 * ε by ring]
  ring

private theorem integral_i13Joined_bubbles {ε : ℂ} (hε : 0 < ε.re)
    (hI : Integrable (i13Joined ε) (bananaRadius.prod (bananaAngles.prod bananaAngle))) :
    (∫ p, i13Joined ε p ∂(bananaRadius.prod (bananaAngles.prod bananaAngle))) =
      (∫ t in Ioi (0 : ℝ), i13RemInt1 t ε) * (Gamma ε ^ 2 / Gamma (2 * ε)) := by
  rw [integral_prod _ hI, ← integral_mul_const]
  apply integral_congr_ae
  have H : ∀ᵐ t : ℝ ∂bananaRadius, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  filter_upwards [H, hI.prod_right_ae] with t ht htI
  rw [integral_prod _ htI]
  have he : (fun xy => ∫ u, i13Joined ε (t,xy,u) ∂bananaAngle) =ᵐ[bananaAngles]
      fun xy => ((t : ℂ) ^ (1 - ε) * (Gamma ε ^ 2 / Gamma (2 * ε))) *
        (i13BubbleAt ε t xy.1 * i13BubbleAt ε t xy.2) := by
    filter_upwards [bananaAngles_ae] with xy hxy
    exact integral_i13Joined_angle hε ht hxy.1 hxy.2
  rw [integral_congr_ae he, integral_const_mul]
  change ((t : ℂ) ^ (1 - ε) * (Gamma ε ^ 2 / Gamma (2 * ε))) *
    (∫ z, i13BubbleAt ε t z.1 * i13BubbleAt ε t z.2 ∂(bananaAngle.prod bananaAngle)) = _
  rw [integral_prod_mul]
  change ((t : ℂ) ^ (1 - ε) * (Gamma ε ^ 2 / Gamma (2 * ε))) *
      (i13Bub ε t * i13Bub ε t) = i13RemInt1 t ε * (Gamma ε ^ 2 / Gamma (2 * ε))
  unfold i13RemInt1
  ring

/-- On the common convergence strip, the vacuum angular integral equals the original bubble
radial integral with the expected Gamma factors. -/
theorem bananaAngular_vacuum_eq_i13Radial {ε : ℂ}
    (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    Gamma (3 * ε - 2) * bananaAngular true ε =
      Gamma ε ^ 2 / Gamma (2 - ε) * i13TStrip ε := by
  have he : 0 < ε.re := by linarith
  have ha : 0 < (2 - ε).re := by norm_num [sub_re]; linarith
  have hb : 0 < (3 * ε - 2).re := by norm_num [sub_re,mul_re]; linarith
  have hc : 0 < (2 * ε).re := by norm_num [mul_re]; linarith
  have hg := Gamma_ne_zero_of_re_pos hc
  have hg' := Gamma_ne_zero_of_re_pos ha
  obtain ⟨hI,hE⟩ := integral_i13Joined_radial ha hb (bananaLP_eq_angular true hε hε').1
  have hh := hE.symm.trans (integral_i13Joined_bubbles he hI)
  rw [← i13TStrip_eq_integral (by linarith) (by linarith)] at hh
  have H := congrArg (fun w : ℂ => w * Gamma (2 * ε)) hh
  field_simp [hg] at H
  field_simp [hg']
  rw [show 3 * ε - 2 = ε * 3 - 2 by ring]
  linear_combination H

end QED.ThreeLoopD
