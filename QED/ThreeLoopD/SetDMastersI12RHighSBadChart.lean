/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadMellin
import QED.ThreeLoopD.SetDMastersI12RSecondTri
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Set (d), master `I₁₂`: the bulk chart `t=x*s`

The chart needed for the cancellation of the main `G₁` term is
`(x,s,u) ↦ (x,xs,u)`. On a positive-`x` set it is injective and its
Jacobian is `x`. We reuse the planar derivative for `(s,x)↦(sx,x)`,
extended by the identity in `u`.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The bulk chart taking `(x,s,u)` to `(x,t,u)`. -/
@[expose] def i12HSChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.1 * p.2.1, p.2.2)

private def i12HSChartEquiv : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)).trans
    MeasurableEquiv.prodAssoc

private theorem i12HSChartEquiv_apply (q : (ℝ × ℝ) × ℝ) :
    i12HSChartEquiv q = (q.1.2, q.1.1, q.2) := rfl

private theorem i12HSChartEquiv_preserving :
    MeasurePreserving i12HSChartEquiv volume volume := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ))
  have g : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) volume volume :=
    volume_preserving_prodAssoc
  exact g.comp h

private def i12HSChartAux (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((q.1.1 * q.1.2, q.1.2), q.2)

private noncomputable def i12HSChartDeriv (q : (ℝ × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
  (i12TriDeriv q.1).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem hasFDerivAt_i12HSChartAux (q : (ℝ × ℝ) × ℝ) :
    HasFDerivAt i12HSChartAux (i12HSChartDeriv q) q :=
  HasFDerivAt.prodMap q (hasFDerivAt_i12TriMap q.1) (hasFDerivAt_id q.2)

private theorem det_i12HSChartDeriv (q : (ℝ × ℝ) × ℝ) :
    (i12HSChartDeriv q).det = q.1.2 := by
  change (LinearMap.prodMap (i12TriDeriv q.1).toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact det_i12TriDeriv q.1

private theorem i12HSChart_comm (q : (ℝ × ℝ) × ℝ) :
    i12HSChartEquiv (i12HSChartAux q) = i12HSChart (i12HSChartEquiv q) := by
  simp only [i12HSChartEquiv_apply, i12HSChartAux, i12HSChart, mul_comm]

/-- Change of variable in the (s) coordinate, with absolute convergence transferred. -/
theorem i12HS_chart_scale {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hx : ∀ p ∈ S, 0 < p.1) (f : ℝ × ℝ × ℝ → ℂ) :
    (IntegrableOn f S ↔ IntegrableOn (fun p => (p.1 : ℂ) * f (i12HSChart p))
      (i12HSChart ⁻¹' S)) ∧
    (∫ p in S, f p) = ∫ p in i12HSChart ⁻¹' S, (p.1 : ℂ) * f (i12HSChart p) := by
  let e := i12HSChartEquiv
  let A := e ⁻¹' S
  let B := i12HSChartAux ⁻¹' A
  let D := i12HSChart ⁻¹' S
  let g : (ℝ × ℝ) × ℝ → ℂ := f ∘ e
  let F : ℝ × ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * f (i12HSChart p)
  have he : MeasurePreserving e volume volume := i12HSChartEquiv_preserving
  have hB : MeasurableSet B := by
    apply (he.measurable hS).preimage
    exact continuous_iff_continuousAt.2 (fun p => (hasFDerivAt_i12HSChartAux p).continuousAt)
      |>.measurable
  have hB' : B = e ⁻¹' D := by
    ext q
    change i12HSChartEquiv (i12HSChartAux q) ∈ S ↔ i12HSChart (i12HSChartEquiv q) ∈ S
    rw [i12HSChart_comm]
  have hpos : ∀ q ∈ B, 0 < q.1.2 := by
    intro q hq
    exact hx (e (i12HSChartAux q)) hq
  have hImg : i12HSChartAux '' B = A := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      have hqx : 0 < q.1.2 := hx (e q) hq
      let p : (ℝ × ℝ) × ℝ := ((q.1.1 / q.1.2, q.1.2), q.2)
      have hp : i12HSChartAux p = q := by
        dsimp [i12HSChartAux, p]
        rw [div_mul_cancel₀ _ hqx.ne']
      exact ⟨p, by rw [show p ∈ B ↔ i12HSChartAux p ∈ A from Iff.rfl, hp]; exact hq, hp⟩
  have hInj : InjOn i12HSChartAux B := by
    intro p hp q _ h
    have hh := congrArg Prod.fst h
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    have h₃ := congrArg Prod.snd h
    change p.1.1 * p.1.2 = q.1.1 * q.1.2 at h₁
    change p.1.2 = q.1.2 at h₂
    change p.2 = q.2 at h₃
    rw [← h₂] at h₁
    exact Prod.ext (Prod.ext (mul_right_cancel₀ (hpos p hp).ne' h₁) h₂) h₃
  have hD : ∀ p ∈ B, HasFDerivWithinAt i12HSChartAux (i12HSChartDeriv p) B p :=
    fun p _ => (hasFDerivAt_i12HSChartAux p).hasFDerivWithinAt
  let hH₂ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let hH₃ : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hp : ∀ p ∈ B, |(i12HSChartDeriv p).det| • g (i12HSChartAux p) = (F ∘ e) p := by
    intro p hp
    rw [det_i12HSChartDeriv, abs_of_pos (hpos p hp), Complex.real_smul]
    dsimp [g, F, e]
    rw [i12HSChart_comm]
    rfl
  have hI : IntegrableOn g A ↔ IntegrableOn (F ∘ e) B := by
    rw [← hImg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hB hD hInj]
    exact ⟨fun h => IntegrableOn.congr_fun h hp hB,
      fun h => IntegrableOn.congr_fun h (fun p hp' => (hp p hp').symm) hB⟩
  have hE : (∫ p in A, g p) = ∫ p in B, (F ∘ e) p := by
    rw [← hImg, integral_image_eq_integral_abs_det_fderiv_smul volume hB hD hInj]
    exact setIntegral_congr_fun hB hp
  constructor
  · have hL : IntegrableOn g A ↔ IntegrableOn f S :=
      he.integrableOn_comp_preimage e.measurableEmbedding
    have hR : IntegrableOn (F ∘ e) (e ⁻¹' D) ↔ IntegrableOn F D :=
      he.integrableOn_comp_preimage e.measurableEmbedding
    rw [hB'] at hI
    exact hL.symm.trans (hI.trans hR)
  · have hL := he.setIntegral_preimage_emb e.measurableEmbedding f S
    have hR := he.setIntegral_preimage_emb e.measurableEmbedding F D
    rw [hB'] at hE
    exact hL.symm.trans (hE.trans hR)

end QED.ThreeLoopD
