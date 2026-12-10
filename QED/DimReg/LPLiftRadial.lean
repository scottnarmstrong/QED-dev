/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeSchwingerProj
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Radial integration with a homogeneous Schwinger insertion

The angular density and the orthant density have equivalent absolute convergence
when the real part of the full ray exponent is positive. For the scalar comparison,
the complementary ray exponent is also positive.
-/

public section

open MeasureTheory Set Complex MvPolynomial
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.ChengWu (openSimplex)
open QED.DimReg.LPChange QED.DimReg.SchwingerProj

namespace QED.DimReg.LPLift

variable {m : ℕ} (P : FeynmanFamily (m + 1)) (ν : Fin (m + 1) → ℂ) (d : ℂ)

private noncomputable def rayRatio (y : Fin (m + 1) → ℝ) : ℝ :=
  eval y P.F / eval y P.U

private noncomputable def rayWeight (φ : (Fin (m + 1) → ℝ) → ℂ)
    (y : Fin (m + 1) → ℝ) : ℂ :=
  (∏ i, (y i : ℂ) ^ (ν i - 1)) * (eval y P.U : ℂ) ^ (-(d / 2)) * φ y

/-- Angular density after integrating out the scale of a homogeneous insertion. -/
@[expose] noncomputable def radialProjectiveInsert (h : ℂ) (φ : (Fin (m + 1) → ℝ) → ℂ)
    (z : Fin m → ℝ) : ℂ :=
  ((∏ i, (simplexPoint z i : ℂ) ^ (ν i - 1)) *
    (eval (simplexPoint z) P.U : ℂ) ^ (-(d / 2)) * φ (simplexPoint z)) *
    ((eval (simplexPoint z) P.F / eval (simplexPoint z) P.U : ℝ) : ℂ) ^
      (-(P.projA ν d + h))

private theorem radialProjectiveInsert_eq (h : ℂ) (φ : (Fin (m + 1) → ℝ) → ℂ)
    (z : Fin m → ℝ) :
    radialProjectiveInsert P ν d h φ z =
      rayWeight P ν d φ (simplexPoint z) *
      (rayRatio P (simplexPoint z) : ℂ) ^ (-(P.projA ν d + h)) := rfl

private theorem cone_insert_step (hP : P.IsHomogeneous)
    {h : ℂ} {φ : (Fin (m + 1) → ℝ) → ℂ}
    {y : Fin (m + 1) → ℝ} (hy : ∀ i, 0 < y i)
    (hU : 0 < eval y P.U) (hF : 0 < eval y P.F)
    {s : ℝ} (hs : 0 < s) (hφ : φ (s • y) = (s : ℂ) ^ h * φ y) :
    s ^ m • (P.schwIntegrand ν d (s • y) * φ (s • y)) =
      rayWeight P ν d φ y * ((s : ℂ) ^ (P.projA ν d + h - 1) *
        exp (-((rayRatio P y * s : ℝ) : ℂ))) := by
  rw [hφ, ← smul_mul_assoc, cone_schwIntegrand_eq P ν d hP hy hU hF hs, rayWeight,
    rayRatio, show P.projA ν d + h - 1 = (P.projA ν d - 1) + h by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]
  ring

private theorem measurable_radialProjectiveInsert (h : ℂ)
    {φ : (Fin (m + 1) → ℝ) → ℂ} (hm : Measurable φ) :
    Measurable (radialProjectiveInsert P ν d h φ) := by
  have he (Q : MvPolynomial (Fin (m + 1)) ℝ) :
      Measurable fun z : Fin m → ℝ => eval (simplexPoint z) Q :=
    ((MvPolynomial.continuous_eval Q).comp continuous_simplexPoint).measurable
  unfold radialProjectiveInsert
  refine (((Finset.measurable_prod _ fun i _ =>
    (measurable_ofReal.comp (continuous_simplexPoint.measurable.eval)).pow_const _).mul
    ((measurable_ofReal.comp (he P.U)).pow_const _)).mul
    (hm.comp continuous_simplexPoint.measurable)).mul
    ((measurable_ofReal.comp ((he P.F).div (he P.U))).pow_const _)

private theorem measurable_radial_cone {φ : (Fin (m + 1) → ℝ) → ℂ} (hm : Measurable φ) :
    Measurable (coneIntegrand fun x => P.schwIntegrand ν d x * φ x) := by
  unfold coneIntegrand
  refine (measurable_fst.pow_const _).smul
    (((measurable_schwIntegrand P ν d).mul hm).comp ?_)
  exact (continuous_fst.smul (continuous_simplexPoint.comp continuous_snd)).measurable

/-- For a homogeneous insertion the projective and orthant integrals converge together.
In that domain the orthant value is the projective value times the radial Gamma factor. -/
theorem integral_schwinger_homogeneous_insert (hP : P.IsHomogeneous)
    (hU : ∀ y, (∀ i, 0 < y i) → 0 < eval y P.U)
    (hF : ∀ y, (∀ i, 0 < y i) → 0 < eval y P.F)
    {h : ℂ} {φ : (Fin (m + 1) → ℝ) → ℂ} (hm : Measurable φ)
    (hφ : ∀ y, (∀ i, 0 < y i) → ∀ s : ℝ, 0 < s → φ (s • y) = (s : ℂ) ^ h * φ y)
    (ha : 0 < (P.projA ν d + h).re) :
    (IntegrableOn (fun x => P.schwIntegrand ν d x * φ x) (posOrthant (m + 1)) ↔
      IntegrableOn (radialProjectiveInsert P ν d h φ) (openSimplex m)) ∧
    ((∫ x in posOrthant (m + 1), P.schwIntegrand ν d x * φ x) =
      Gamma (P.projA ν d + h) * ∫ z in openSimplex m, radialProjectiveInsert P ν d h φ z) := by
  let a := P.projA ν d + h
  let f := fun x => P.schwIntegrand ν d x * φ x
  let g := radialProjectiveInsert P ν d h φ
  have hc : ∀ z ∈ openSimplex m, 0 < rayRatio P (simplexPoint z) := fun z hz =>
    div_pos (hF _ (simplexPoint_pos hz)) (hU _ (simplexPoint_pos hz))
  have hray : ∀ z ∈ openSimplex m, ∀ s ∈ Ioi (0 : ℝ),
      coneIntegrand f (s, z) = rayWeight P ν d φ (simplexPoint z) *
        ((s : ℂ) ^ (a - 1) * exp (-((rayRatio P (simplexPoint z) * s : ℝ) : ℂ))) := by
    intro z hz s hs
    have hy := simplexPoint_pos hz
    exact cone_insert_step P ν d hP hy (hU _ hy) (hF _ hy) hs (hφ _ hy _ hs)
  have he : IntegrableOn f (posOrthant (m + 1)) ↔ IntegrableOn g (openSimplex m) := by
    rw [integrableOn_posOrthant_iff, IntegrableOn, ← Measure.prod_restrict,
      integrable_prod_iff' (measurable_radial_cone P ν d hm).aestronglyMeasurable]
    have h1 : ∀ᵐ z ∂(volume.restrict (openSimplex m)),
        Integrable (fun s => coneIntegrand f (s, z)) (volume.restrict (Ioi 0)) := by
      refine ae_restrict_of_forall_mem measurableSet_openSimplex fun z hz => ?_
      exact IntegrableOn.congr_fun ((integrableOn_ray ha (hc z hz)).const_mul _)
        (fun s hs => (hray z hz s hs).symm) measurableSet_Ioi
    rw [and_iff_right h1]
    have h2 : ∀ z ∈ openSimplex m,
        ∫ s in Ioi 0, ‖coneIntegrand f (s, z)‖ = Real.Gamma a.re * ‖g z‖ := by
      intro z hz
      simp only [g, radialProjectiveInsert_eq]
      rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hray z hz s hs, norm_mul],
        integral_const_mul, integral_norm_ray ha (hc z hz),
        norm_mul, norm_cpow_eq_rpow_re_of_pos (hc z hz), neg_re, one_div,
        Real.inv_rpow (hc z hz).le, Real.rpow_neg (hc z hz).le]
      ring
    rw [integrable_congr (ae_restrict_of_forall_mem measurableSet_openSimplex h2),
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'),
      integrable_norm_iff (measurable_radialProjectiveInsert P ν d h hm).aestronglyMeasurable]
    rfl
  refine ⟨he, ?_⟩
  change (∫ x in posOrthant (m + 1), f x) = Gamma a * ∫ z in openSimplex m, g z
  by_cases hf : IntegrableOn f (posOrthant (m + 1))
  · rw [integral_posOrthant_eq_cone _ hf, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_openSimplex fun z hz => ?_
    change (∫ s in Ioi 0, coneIntegrand f (s, z)) = Gamma a * g z
    simp only [g, radialProjectiveInsert_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi (hray z hz), integral_const_mul,
      integral_ray ha (hc z hz)]
    ring
  · rw [integral_undef hf, integral_undef (fun hg => hf (he.mpr hg)), mul_zero]

/-- The normalized scalar LP and Schwinger integrals have the same value and converge together
in the common radial convergence range. -/
theorem integral_schwinger_eq_normalized_lp (hP : P.IsHomogeneous)
    (hU : ∀ y, (∀ i, 0 < y i) → 0 < eval y P.U)
    (hF : ∀ y, (∀ i, 0 < y i) → 0 < eval y P.F)
    (ha : 0 < (P.projA ν d).re) (hb : 0 < (d / 2 - P.projA ν d).re) :
    (LPConvergent P.lpPoly ν d ↔
      IntegrableOn (P.schwIntegrand ν d) (posOrthant (m + 1))) ∧
    (Gamma (d / 2) / Gamma (d / 2 - P.projA ν d) * lpIntegral P.lpPoly ν d =
      ∫ x in posOrthant (m + 1), P.schwIntegrand ν d x) := by
  have hb' : d / 2 - P.projA ν d = P.projB ν d := by
    rw [← FeynmanFamily.projA_add_projB P ν d, add_sub_cancel_left]
  rw [hb'] at hb ⊢
  have he := (lpConvergent_iff_proj P ν d hP hU hF ha hb).trans
    (integrableOn_schwIntegrand_iff P ν d hP hU hF ha).symm
  refine ⟨he, ?_⟩
  by_cases hl : LPConvergent P.lpPoly ν d
  · rw [lpIntegral_eq_proj P ν d hP hU hF ha hb hl,
      integral_schwIntegrand_eq_proj P ν d hP hU hF ha (he.mp hl)]
    have hd : 0 < (d / 2).re := by
      rw [← FeynmanFamily.projA_add_projB P ν d, add_re]
      linarith
    field_simp [Gamma_ne_zero_of_re_pos hd, Gamma_ne_zero_of_re_pos hb]
  · rw [lpIntegral, integral_undef hl, mul_zero, integral_undef (fun hs => hl (he.mpr hs))]

end QED.DimReg.LPLift
