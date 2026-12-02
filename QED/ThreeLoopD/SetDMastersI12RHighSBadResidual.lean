/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryJet
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceJet
public import QED.ThreeLoopD.SetDMastersI12RHighSBadF

/-!
# Set (d), master I₁₂: reduction to two ratio-dependent Taylor coefficients

The elementary term supplies its derivatives explicitly. Equality on
the positive real strip transfers the regularized expression to the
analytic bulk germ used by the Laurent theorem.
-/

public section

open Complex Filter Metric QED.Polylog
open scoped Topology

namespace QED.ThreeLoopD

/-- Analytic ratio-dependent remainder after removing the elementary terms. -/
@[expose] noncomputable def i12HSBadResidual (ε : ℂ) : ℂ :=
  i12HSBadQreg ε + i12HSBadFaceHol ε

theorem analyticAt_i12HSBadResidual : AnalyticAt ℂ i12HSBadResidual 0 :=
  i12HSBadQreg_analytic_and_jet.1.add analyticAt_i12HSBadFaceHol

private theorem i12HSBadElementary_analytic_lift :
    ∃ (E : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ AnalyticAt ℂ E 0 ∧
      (∀ x : ℝ, 0 < x → x < δ → i12HSBadElementary (x : ℂ) = E x) ∧
      iteratedDeriv 2 E 0 = 2 * i12HSBadElementaryCoeffs 4 ∧
      iteratedDeriv 3 E 0 = 6 * i12HSBadElementaryCoeffs 5 := by
  obtain ⟨R, hR, he⟩ := i12HSBadElementaryScaled_quintic
  let a := i12HSBadElementaryCoeffs
  let E : ℂ → ℂ := fun ε => a 2 + a 3 * ε + a 4 * ε ^ 2 + a 5 * ε ^ 3 + ε ^ 4 * R ε
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 0 := rfl
  have hE : AnalyticAt ℂ E 0 := by unfold E; fun_prop
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨E, min δ (1 / 200), lt_min hδ (by norm_num), hE, ?_, ?_, ?_⟩
  · intro x hx hxs
    have hxδ : x < δ := hxs.trans_le (min_le_left _ _)
    have hε : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have h := hsmall (y := (x : ℂ)) (by
      rw [dist_zero_right, norm_real, Real.norm_of_nonneg hx.le]
      exact hxδ)
    change i12HSBadElementaryScaled (x : ℂ) =
      i12HSBadQPoly a (x : ℂ) + (x : ℂ) ^ 6 * R (x : ℂ) at h
    have hscale := i12HSBadElementary_scaled (ε := (x : ℂ))
      (by simpa using hx) (by
        rw [ofReal_re]
        exact hxs.trans_le ((min_le_right _ _).trans (by norm_num)))
    rw [h] at hscale
    apply mul_left_cancel₀ (pow_ne_zero 2 hε)
    rw [hscale]
    unfold i12HSBadQPoly E
    rw [ha0, ha1]
    ring
  all_goals
    have hp : (fun ε => a 2 + a 3 * ε + a 4 * ε ^ 2 + a 5 * ε ^ 3) =
        fun ε => a 2 + a 3 * ε ^ 1 + a 4 * ε ^ 2 + a 5 * ε ^ 3 := by
      funext ε
      rw [pow_one]
    have hR2 : ContDiffAt ℂ 2 R 0 := hR.contDiffAt
    have hR3 : ContDiffAt ℂ 3 R 0 := hR.contDiffAt
    unfold E
    rw [← Pi.add_def, ← Pi.mul_def, hp, Pi.add_def, Pi.mul_def,
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_mul (by fun_prop) hR.contDiffAt, Finset.sum_eq_zero, add_zero]
    · simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_pow_zero, iteratedDeriv_const]
      norm_num
      ring
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [iteratedDeriv_pow, zero_pow (show 4 - i ≠ 0 by omega), mul_zero, zero_mul]

/-- The order-two and order-three Taylor derivatives apart from the ratio-dependent part. -/
theorem i12HSBadF_derivatives_eq_residual :
    iteratedDeriv 2 i12HSBadF 0 =
      iteratedDeriv 2 i12HSBadResidual 0 + 2 * i12HSBadElementaryCoeffs 4 ∧
    iteratedDeriv 3 i12HSBadF 0 =
      iteratedDeriv 3 i12HSBadResidual 0 + 6 * i12HSBadElementaryCoeffs 5 := by
  obtain ⟨E, δ, hδ, hE, hEq, h2, h3⟩ := i12HSBadElementary_analytic_lift
  have he : i12HSBadF =ᶠ[𝓝 0] fun ε => i12HSBadResidual ε + E ε := by
    refine i12HSBadF_eventuallyEq_of_real (analyticAt_i12HSBadResidual.add hE)
      (δ := min δ (1 / 200)) (lt_min hδ (by norm_num)) ?_
    intro x hx hxs
    have hε : ‖(x : ℂ)‖ < 1 / 200 := by
      rw [norm_real, Real.norm_of_nonneg hx.le]
      exact hxs.trans_le (min_le_right _ _)
    have hε' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [i12HSBadF_eq_regular hε (by simpa using hx), i12HSBadFaceRegular_eq_hol hε',
      hEq x hx (hxs.trans_le (min_le_left _ _))]
    rfl
  exact ⟨by rw [he.iteratedDeriv_eq 2,
      iteratedDeriv_fun_add analyticAt_i12HSBadResidual.contDiffAt hE.contDiffAt, h2],
    by rw [he.iteratedDeriv_eq 3,
      iteratedDeriv_fun_add analyticAt_i12HSBadResidual.contDiffAt hE.contDiffAt, h3]⟩

/-- Required second Taylor coefficient of the regularized ratio-dependent part. -/
@[expose] noncomputable def i12HSBadResidualValue2 : ℂ :=
  let L : ℂ := Real.log 2
  let P : ℂ := Real.pi
  let Z : ℂ := zeta3
  (-L ^ 4) + 3 * L ^ 3 - 2 * L ^ 2 * P ^ 2 - 18 * L ^ 2 + 11 * L * P ^ 2 / 4 +
    18 * L * Z + 12 * L + P ^ 4 / 4 - 91 * P ^ 2 / 2 + 183 * Z / 4 + 957 / 4

/-- Required third Taylor coefficient of the regularized ratio-dependent part. -/
@[expose] noncomputable def i12HSBadResidualValue3 : ℂ :=
  let L : ℂ := Real.log 2
  let P : ℂ := Real.pi
  let Z : ℂ := zeta3
  let W : ℂ := zeta5
  L ^ 5 / 2 - 2 * L ^ 4 + 5 * L ^ 3 * P ^ 2 / 6 + 8 * L ^ 3 -
    15 * L ^ 2 * P ^ 2 / 8 + 3 * L ^ 2 * Z / 2 - 30 * L ^ 2 +
    5 * L * P ^ 4 / 24 + 1037 * L * P ^ 2 / 2 - 27 * L * Z / 4 + 18 * L +
    413 * P ^ 4 / 160 + 17 * P ^ 2 * Z / 4 - 1048 * P ^ 2 / 3 -
    2103 * Z / 2 - 651 * W / 4 + 10105 / 8

theorem i12Rest_coeff_three_of_badResidual
    (h : iteratedDeriv 2 i12HSBadResidual 0 = 2 * i12HSBadResidualValue2) :
    iteratedDeriv 3 i12Rest 0 / (3 : ℕ).factorial = i12RestR3 := by
  apply i12Rest_coeff_three_of_badF
  rw [i12HSBadF_derivatives_eq_residual.1, h]
  norm_num [i12HSBadResidualValue2, i12HSBadElementaryCoeffs, i12HSBad2, Matrix.cons_val_succ]
  ring

theorem i12Rest_coeff_four_of_badResidual
    (h : iteratedDeriv 3 i12HSBadResidual 0 = 6 * i12HSBadResidualValue3) :
    iteratedDeriv 4 i12Rest 0 / (4 : ℕ).factorial = i12RestR4 := by
  apply i12Rest_coeff_four_of_badF
  rw [i12HSBadF_derivatives_eq_residual.2, h]
  norm_num [i12HSBadResidualValue3, i12HSBadElementaryCoeffs, i12HSBad3, Matrix.cons_val_succ]
  ring

end QED.ThreeLoopD
