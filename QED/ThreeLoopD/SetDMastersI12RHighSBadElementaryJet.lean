/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryJetRat
import QED.ThreeLoopD.SetDMastersI12RHighSGoodVal

/-!
# Set (d), master I₁₂: Taylor expansion of the normalized elementary term

The elementary beta factors are expanded through order five, since
two regulator powers have been cleared. The existing (P) jet
supplies orders zero through four of the scale difference.
-/

public section

open Complex Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_quintic_replace {f : ℂ → ℂ} {a b : Fin 6 → ℂ}
    (hf : ∃ R, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * R ε)
    (h : ∀ i, a i = b i) :
    ∃ R, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly b ε + ε ^ 6 * R ε := by
  rwa [← funext h]

/-- At each index this vector is the coefficient of the normalized elementary term. -/
@[expose] noncomputable def i12HSBadElementaryCoeffs : Fin 6 → ℂ :=
  let L : ℂ := Real.log 2
  let P : ℂ := Real.pi
  let Z : ℂ := zeta3
  let W : ℂ := zeta5
  let A : ℂ := Li 4 (1 / 2)
  let B : ℂ := Li 5 (1 / 2)
  ![0, 0,
    -2 * L ^ 2 + P ^ 2 / 3 + 1 / 6,
    2 * L ^ 3 + L ^ 2 + 5 * L * P ^ 2 / 3 - 7 * P ^ 2 / 6 - 29 * Z / 2 + 341 / 36,
    36 * A + L ^ 4 / 3 - L ^ 3 - 10 * L ^ 2 * P ^ 2 / 3 + L ^ 2 -
      5 * L * P ^ 2 / 6 + 18 * L * Z + 2 * P ^ 4 / 15 - 17 * P ^ 2 / 12 -
      139 * Z / 4 + 13699 / 216,
    -144 * A * L - 18 * A - 108 * B - 23 * L ^ 5 / 5 - L ^ 4 / 6 +
      52 * L ^ 3 * P ^ 2 / 9 - L ^ 3 + 5 * L ^ 2 * P ^ 2 / 3 -
      76 * L ^ 2 * Z + L ^ 2 + 6 * L * P ^ 4 / 5 - 5 * L * P ^ 2 / 6 -
      9 * L * Z - 56 * P ^ 4 / 15 + 79 * P ^ 2 * Z / 6 + 259 * P ^ 2 / 24 -
      589 * Z / 12 - 723 * W / 4 + 407105 / 1296]

private theorem i12HSBadGamma_B0_poly :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaB0 =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 0, (Real.pi : ℂ) ^ 2 / 6,
        0, 7 * (Real.pi : ℂ) ^ 4 / 360,
        0] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_B0_quintic
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  simpa [i12HSBadQPoly] using hε

private theorem i12HSBadGamma_BB_poly :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaBB =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 0, -2 * (Real.pi : ℂ) ^ 2 / 3,
        16 * (zeta3 : ℂ), -2 * (Real.pi : ℂ) ^ 4 / 5,
        192 * (zeta5 : ℂ) - 32 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) / 3] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_BB_quintic
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  simpa [i12HSBadQPoly] using hε

private theorem i12HSBadGamma_E31_poly :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaE31 =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 0, (Real.pi : ℂ) ^ 2 / 2,
        -2 * (zeta3 : ℂ), 7 * (Real.pi : ℂ) ^ 4 / 40,
        -(Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) - 6 * (zeta5 : ℂ)] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_E31_quintic
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  simpa [i12HSBadQPoly] using hε

private theorem i12HSBadGamma_E32_poly :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaE32 =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 0, 3 * (Real.pi : ℂ) ^ 2 / 2,
        40 * (zeta3 : ℂ), 461 * (Real.pi : ℂ) ^ 4 / 120,
        60 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) + 1296 * (zeta5 : ℂ)] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_E32_quintic
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  simpa [i12HSBadQPoly] using hε

private theorem i12HSBadGamma_BW_poly :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaBW =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 0, (Real.pi : ℂ) ^ 2 / 3,
        2 * (zeta3 : ℂ), (Real.pi : ℂ) ^ 4 / 10,
        2 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) / 3 + 6 * (zeta5 : ℂ)] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_BW_quintic
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  simpa [i12HSBadQPoly] using hε

/-- Analytic quintic jet of the elementary contribution after clearing the double pole. -/
theorem i12HSBadElementaryScaled_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadElementaryScaled =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly i12HSBadElementaryCoeffs ε + ε ^ 6 * R ε := by
  have hB := i12HSBad_quintic_mul (i12HSBad_quintic_mul i12HSBadRat_quintic
    i12HSBadGamma_BB_poly) i12HSBadGamma_B0_poly
  have h0 := i12HSBad_quintic_sub (i12HSBad_quintic_const 0) hB
  have h1 := i12HSBad_quintic_shift (i12HSBad_quintic_mul i12HSBadRatE32_quintic
    i12HSBadGamma_E32_poly)
  have h2 := i12HSBad_quintic_shift (i12HSBad_quintic_mul i12HSBadRatE31_quintic
    i12HSBadGamma_E31_poly)
  have hP := i12HSBad_quintic_mul_e i12HSJ_P_two
  have h3 := i12HSBad_quintic_mul (i12HSBad_quintic_mul hP i12HSBadRat_quintic)
    i12HSBadGamma_BW_poly
  have hExp := i12HSBad_exp_linear_quintic (-2 * (Real.log 2 : ℂ))
  have hRest := i12HSBad_quintic_sub (i12HSBad_quintic_const 2) i12HSBadGamma_B0_poly
  have h4 := i12HSBad_quintic_mul (i12HSBad_quintic_mul
    (i12HSBad_quintic_mul hExp i12HSBadRat_quintic) i12HSBadGamma_BW_poly) hRest
  have H := i12HSBad_quintic_add (i12HSBad_quintic_add (i12HSBad_quintic_add
    (i12HSBad_quintic_add h0 h1) h2) h3) h4
  have hc := i12HSBad_quintic_replace (b := i12HSBadElementaryCoeffs) H (by
    intro i
    fin_cases i <;> norm_num [i12HSBadQMul, i12HSBadElementaryCoeffs, Matrix.cons_val_succ]
      <;> ring)
  obtain ⟨R, hR, he⟩ := hc
  exact ⟨R, hR, i12HSBadElementary_scaled_eq_factors.trans he⟩

theorem analyticAt_i12HSBadElementaryScaled : AnalyticAt ℂ i12HSBadElementaryScaled 0 :=
  i12HSBad_quintic_analytic i12HSBadElementaryScaled_quintic

theorem i12HSBadElementaryScaled_deriv_four_five :
    iteratedDeriv 4 i12HSBadElementaryScaled 0 = 24 * i12HSBadElementaryCoeffs 4 ∧
    iteratedDeriv 5 i12HSBadElementaryScaled 0 = 120 * i12HSBadElementaryCoeffs 5 :=
  i12HSBad_quintic_coeff_four_five i12HSBadElementaryScaled_quintic

end QED.ThreeLoopD
