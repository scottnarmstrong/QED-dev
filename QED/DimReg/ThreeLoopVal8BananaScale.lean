/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8BananaCone
import QED.DimReg.ThreeLoopVal8FiberScale

/-!
# Scaling the two sums in the four-line banana parameter integral

Scale each sum by the reciprocal of the two fractions' products,
and then split the scaled sums into a radius and a fraction.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.DimReg

/-- The product of a fraction with its complement. -/
def bananaFractionProduct (x : ℝ) : ℝ := x * (1 - x)

theorem bananaFractionProduct_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < bananaFractionProduct x :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

private theorem measurable_bananaFractionProduct : Measurable bananaFractionProduct := by
  unfold bananaFractionProduct
  fun_prop

theorem bananaAngles_ae :
    ∀ᵐ a : ℝ × ℝ ∂bananaAngles, a.1 ∈ Ioo (0 : ℝ) 1 ∧ a.2 ∈ Ioo (0 : ℝ) 1 := by
  unfold bananaAngles bananaAngle
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- The scaled density with the Jacobian of the two scalings. -/
noncomputable def bananaScaledPull (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  ((bananaFractionProduct z.1.1)⁻¹ * (bananaFractionProduct z.1.2)⁻¹) •
    f (z.1, ((bananaFractionProduct z.1.1)⁻¹ * z.2.1,
      (bananaFractionProduct z.1.2)⁻¹ * z.2.2))

private theorem measurable_bananaScaledPull {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}
    (hm : Measurable f) : Measurable (bananaScaledPull f) := by
  unfold bananaScaledPull
  have ha := measurable_bananaFractionProduct.comp
    (measurable_fst.comp measurable_fst : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1)
  have hb := measurable_bananaFractionProduct.comp
    (measurable_snd.comp measurable_fst : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2)
  exact (ha.inv.mul hb.inv).smul (hm.comp (measurable_fst.prodMk
    ((ha.inv.mul (measurable_fst.comp measurable_snd)).prodMk
      (hb.inv.mul (measurable_snd.comp measurable_snd)))))

private theorem integral_bananaScaledPull {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}
    (hm : Measurable f) (hf : Integrable f (bananaAngles.prod bananaRadii)) :
    Integrable (bananaScaledPull f) (bananaAngles.prod bananaRadii) ∧
    (∫ z, f z ∂(bananaAngles.prod bananaRadii)) =
      ∫ z, bananaScaledPull f z ∂(bananaAngles.prod bananaRadii) := by
  let e : ((ℝ × ℝ) × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  let s := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ))
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
  let ν := (bananaAngles.prod bananaRadius).prod bananaRadius
  have he : MeasurePreserving e ν (bananaAngles.prod bananaRadii) :=
    measurePreserving_prodAssoc bananaAngles bananaRadius bananaRadius
  have hs : MeasurePreserving s (bananaAngles.prod bananaRadii)
      (bananaAngles.prod bananaRadii) :=
    (MeasurePreserving.id bananaAngles).prod Measure.measurePreserving_swap
  let c (a : (ℝ × ℝ) × ℝ) := (bananaFractionProduct a.1.2)⁻¹
  let d (a : (ℝ × ℝ) × ℝ) := (bananaFractionProduct a.1.1)⁻¹
  have hc : Measurable c := (measurable_bananaFractionProduct.comp
    (measurable_snd.comp measurable_fst)).inv
  have hd : Measurable d := (measurable_bananaFractionProduct.comp
    (measurable_fst.comp measurable_fst)).inv
  have hA := bananaAngles_ae
  have hcpos : ∀ᵐ a ∂(bananaAngles.prod bananaRadius), 0 < c a :=
    (Measure.quasiMeasurePreserving_fst.ae hA).mono
      (fun _ ha => inv_pos.mpr (bananaFractionProduct_pos ha.2))
  have hdpos : ∀ᵐ a ∂(bananaAngles.prod bananaRadius), 0 < d a :=
    (Measure.quasiMeasurePreserving_fst.ae hA).mono
      (fun _ ha => inv_pos.mpr (bananaFractionProduct_pos ha.1))
  let f₀ := f ∘ e
  have hm₀ : Measurable f₀ := hm.comp e.measurable
  have hi₀ : Integrable f₀ ν := (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  obtain ⟨hi₁,he₁⟩ := integral_prod_scalePositiveFiber hc hcpos hm₀ hi₀
  let f₁ := scalePositiveFiber c f₀
  have hm₁ : Measurable f₁ := by
    unfold f₁ scalePositiveFiber
    have hc' : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ => c z.1) := hc.comp measurable_fst
    exact hc'.smul (hm₀.comp (measurable_fst.prodMk (hc'.mul measurable_snd)))
  let t := (e.trans s).trans e.symm
  have ht : MeasurePreserving t ν ν := he.symm.comp (hs.comp he)
  let f₂ := f₁ ∘ t
  have hm₂ := hm₁.comp t.measurable
  have hi₂ : Integrable f₂ ν := (ht.integrable_comp_emb t.measurableEmbedding).mpr hi₁
  obtain ⟨hi₃,he₃⟩ := integral_prod_scalePositiveFiber hd hdpos hm₂ hi₂
  have hE : scalePositiveFiber d f₂ = bananaScaledPull f ∘ s ∘ e := by
    funext z
    unfold f₂ f₁ f₀ bananaScaledPull
    unfold scalePositiveFiber c d
    simp only [Function.comp_apply, smul_smul]
    rfl
  rw [hE] at hi₃ he₃
  have hse : MeasurePreserving (s ∘ e) ν (bananaAngles.prod bananaRadii) := hs.comp he
  have hemb := s.measurableEmbedding.comp e.measurableEmbedding
  refine ⟨(hse.integrable_comp_emb hemb).mp hi₃, ?_⟩
  exact (he.integral_comp' f).symm.trans
    (he₁.trans ((ht.integral_comp' f₁).symm.trans
      (he₃.trans (hse.integral_comp hemb (bananaScaledPull f)))))

/-- The pulled-back density with the last radius as the first coordinate in its pair. -/
noncomputable def bananaRadialPull (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  pairCone (fun p => bananaScaledPull f (z.1,p)) z.2

/-- Scaling the sums and splitting the resulting pair into its sum and fraction. -/
theorem integral_bananaRadialPull {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}
    (hm : Measurable f) (hf : Integrable f (bananaAngles.prod bananaRadii)) :
    Integrable (bananaRadialPull f) (bananaAngles.prod pairConeMeasure) ∧
    (∫ z, f z ∂(bananaAngles.prod bananaRadii)) =
      ∫ z, bananaRadialPull f z ∂(bananaAngles.prod pairConeMeasure) := by
  obtain ⟨hi,he⟩ := integral_bananaScaledPull hm hf
  have hm' : Measurable (bananaRadialPull f) := by
    unfold bananaRadialPull pairCone
    exact (measurable_fst.comp measurable_snd).smul
      ((measurable_bananaScaledPull hm).comp (by fun_prop))
  have h : bananaRadii = pairOrthantMeasure := Measure.prod_restrict _ _
  rw [h] at hi he
  obtain ⟨hi',he'⟩ := integral_prod_pairCone hi hm'.aestronglyMeasurable
  refine ⟨hi', ?_⟩
  rw [h]
  exact he.trans he'

end QED.DimReg
