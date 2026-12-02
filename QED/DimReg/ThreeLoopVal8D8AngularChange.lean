/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Longitudinal and transverse coordinates for the radial angle

For squared radius `t` and angle coordinate `z`, the longitudinal
coordinate is `√t z` and the transverse squared radius is
`t (1 - z²)`. This maps the open radial-angle domain to a half-plane.
-/

public section

open MeasureTheory Set Matrix

namespace QED.DimReg

/-- Longitudinal coordinate and transverse squared radius. -/
@[expose]
noncomputable def d8AngularMap (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt q.1 * q.2, q.1 * (1 - q.2 ^ 2))

private abbrev d8RadialDom : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-1) 1

private abbrev d8TransverseDom : Set (ℝ × ℝ) := univ ×ˢ Ioi 0

private noncomputable def d8AngularOnFin (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (y 0) * y 1, y 0 * (1 - y 1 ^ 2)]

private noncomputable def d8AngularMatrix (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![y 1 / (2 * Real.sqrt (y 0)), Real.sqrt (y 0);
    1 - y 1 ^ 2, -2 * y 0 * y 1]

private noncomputable def d8AngularDeriv (y : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (d8AngularMatrix y))

private theorem d8Angular_hasFDerivAt {y : Fin 2 → ℝ} (hy : 0 < y 0) :
    HasFDerivAt d8AngularOnFin (d8AngularDeriv y) y := by
  have ha := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  have hb := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have H := (ha.sqrt hy.ne').mul hb
    convert H using 1
    · rfl
    · ext v
      norm_num [d8AngularDeriv, d8AngularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        div_eq_mul_inv]
      ring
  · have H := ha.mul ((hb.pow 2).const_sub 1)
    convert H using 1
    · rfl
    · ext v
      norm_num [d8AngularDeriv, d8AngularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

private theorem abs_det_d8AngularDeriv {y : Fin 2 → ℝ} (hy : 0 < y 0) :
    |(d8AngularDeriv y).det| = Real.sqrt (y 0) := by
  have h := Real.sqrt_pos.mpr hy
  rw [d8AngularDeriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin', Matrix.det_fin_two]
  norm_num [d8AngularMatrix]
  rw [show -(y 1 / (2 * Real.sqrt (y 0)) * (2 * y 0 * y 1)) -
        Real.sqrt (y 0) * (1 - y 1 ^ 2) = -Real.sqrt (y 0) by
      field_simp [h.ne']
      nlinarith [Real.sq_sqrt hy.le], abs_neg, abs_of_pos h]

private theorem d8Angular_image : d8AngularMap '' d8RadialDom = d8TransverseDom := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hz : |q.2| < 1 := abs_lt.mpr hq.2
    have hz' : 0 < 1 - q.2 ^ 2 := by
      have hh := sq_lt_sq.mpr (by simpa using hz : |q.2| < |(1 : ℝ)|)
      linarith
    exact ⟨mem_univ _, mul_pos hq.1 hz'⟩
  · intro hp
    let t := p.2 + p.1 ^ 2
    have hu : 0 < p.2 := hp.2
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' := Real.sqrt_pos.mpr ht
    have hs : p.1 ^ 2 < (Real.sqrt t) ^ 2 := by
      rw [Real.sq_sqrt ht.le]
      dsimp [t]
      linarith
    have hs' : |p.1| < Real.sqrt t := by simpa [abs_of_pos ht'] using sq_lt_sq.mp hs
    refine ⟨(t, p.1 / Real.sqrt t), ⟨ht, abs_lt.mp ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos ht', div_lt_one ht']
      exact hs'
    · unfold d8AngularMap
      congr 1
      · change Real.sqrt t * (p.1 / Real.sqrt t) = p.1
        field_simp [ht'.ne']
      · change t * (1 - (p.1 / Real.sqrt t) ^ 2) = p.2
        rw [div_pow, Real.sq_sqrt ht.le]
        field_simp [ht.ne']
        dsimp [t]
        ring

private theorem d8Angular_inj : InjOn d8AngularMap d8RadialDom := by
  have hs (q : ℝ × ℝ) (hq : q ∈ d8RadialDom) :
      (d8AngularMap q).2 + (d8AngularMap q).1 ^ 2 = q.1 := by
    unfold d8AngularMap
    rw [Prod.fst, Prod.snd, mul_pow, Real.sq_sqrt hq.1.le]
    ring
  intro q hq q' hq' he
  have ht : q.1 = q'.1 := by rw [← hs q hq, ← hs q' hq', he]
  have hz : q.2 = q'.2 := by
    have H := congrArg Prod.fst he
    change Real.sqrt q.1 * q.2 = Real.sqrt q'.1 * q'.2 at H
    rw [← ht] at H
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr hq.1).ne' H
  exact Prod.ext ht hz

/-- The angular variables carry the longitudinal-transverse measure with the Jacobian
`√t`. Both sides have the same absolute convergence. -/
theorem d8_angular_change (f : ℝ × ℝ → ℂ) :
    (IntegrableOn f (univ ×ˢ Ioi 0) ↔
      IntegrableOn (fun q => Real.sqrt q.1 • f (d8AngularMap q)) (Ioi 0 ×ˢ Ioo (-1) 1)) ∧
    (∫ p in univ ×ˢ Ioi 0, f p) =
      ∫ q in Ioi 0 ×ˢ Ioo (-1) 1, Real.sqrt q.1 • f (d8AngularMap q) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hm : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have he (y : Fin 2 → ℝ) : e y = (y 0, y 1) := rfl
  have hE (y : Fin 2 → ℝ) : e (d8AngularOnFin y) = d8AngularMap (e y) := rfl
  have hD : MeasurableSet (e ⁻¹' d8RadialDom) :=
    e.measurable (measurableSet_Ioi.prod measurableSet_Ioo)
  have hdiff : ∀ y ∈ e ⁻¹' d8RadialDom,
      HasFDerivWithinAt d8AngularOnFin (d8AngularDeriv y) (e ⁻¹' d8RadialDom) y :=
    fun y hy => (d8Angular_hasFDerivAt (show 0 < y 0 from hy.1)).hasFDerivWithinAt
  have hinj : InjOn d8AngularOnFin (e ⁻¹' d8RadialDom) := by
    intro x hx y hy h
    apply e.injective
    apply d8Angular_inj hx hy
    rw [← hE, ← hE, h]
  have himg : d8AngularOnFin '' (e ⁻¹' d8RadialDom) = e ⁻¹' d8TransverseDom := by
    ext x
    change _ ↔ e x ∈ d8TransverseDom
    rw [← d8Angular_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, hy, (hE y).symm⟩
    · rintro ⟨y, hy, h⟩
      refine ⟨e.symm y, by simpa, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, h]
  have hj (y : Fin 2 → ℝ) (hy : y ∈ e ⁻¹' d8RadialDom) :
      |(d8AngularDeriv y).det| • (f ∘ e) (d8AngularOnFin y) =
        (fun q => Real.sqrt q.1 • f (d8AngularMap q)) (e y) := by
    simp only [Function.comp_apply, abs_det_d8AngularDeriv (show 0 < y 0 from hy.1), hE, he]
  constructor
  · rw [← hm.integrableOn_comp_preimage e.measurableEmbedding,
      ← hm.integrableOn_comp_preimage e.measurableEmbedding, ← himg,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD hdiff hinj]
    exact integrableOn_congr_fun hj hD
  · rw [← hm.setIntegral_preimage_emb e.measurableEmbedding f d8TransverseDom, ← himg,
      integral_image_eq_integral_abs_det_fderiv_smul volume hD hdiff hinj]
    exact (setIntegral_congr_fun hD hj).trans
      (hm.setIntegral_preimage_emb e.measurableEmbedding
        (fun q : ℝ × ℝ => Real.sqrt q.1 • f (d8AngularMap q)) d8RadialDom)

end QED.DimReg
