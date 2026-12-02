/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryJetOps
public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryJetGamma
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: Taylor polynomials of the elementary prefactors

The rational jets follow by clearing the denominators at zero. The
fixed scale contributes the Taylor polynomial of a linear exponential.
-/

public section

open Complex Filter Metric
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_rational_expansion {N D T : ℂ → ℂ} {a : Fin 6 → ℂ}
    (hD : AnalyticAt ℂ D 0) (hT : AnalyticAt ℂ T 0) (h0 : D 0 ≠ 0)
    (h : ∀ ε : ℂ, N ε = D ε * i12HSBadQPoly a ε + ε ^ 6 * T ε) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => N ε / D ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly a ε + ε ^ 6 * R ε := by
  refine ⟨fun ε => T ε / D ε, hT.div hD h0, ?_⟩
  filter_upwards [hD.continuousAt.eventually_ne h0] with ε hε
  rw [h ε]
  field_simp

/-- Rational prefactor of the first beta terms and the angular factor. -/
@[expose] noncomputable def i12HSBadRat (ε : ℂ) : ℂ := (2 - 3 * ε) / (1 - ε)

/-- Rational prefactor of the second normalized gamma term from the third beta contribution. -/
@[expose] noncomputable def i12HSBadRatE32 (ε : ℂ) : ℂ :=
  (3 - 6 * ε) * (2 - 6 * ε) * (1 - 6 * ε) /
    ((3 - 4 * ε) * (2 - 4 * ε) * (1 - 4 * ε) * ((1 - 3 * ε) * (2 * ε - 1)))

/-- Rational prefactor of the first normalized gamma term from the third beta contribution. -/
@[expose] noncomputable def i12HSBadRatE31 (ε : ℂ) : ℂ :=
  (-(2 - ε) + (2 - 3 * ε) * (2 * ε - 1)) / (2 * (1 - ε) * (2 * ε - 1) * (2 - ε))

theorem i12HSBadRat_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadRat =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly ![2, -1, -1, -1, -1, -1] ε + ε ^ 6 * R ε := by
  unfold i12HSBadRat
  refine i12HSBad_rational_expansion (T := fun _ => -1) (by fun_prop) analyticAt_const
    (by norm_num) fun ε => ?_
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]
  ring

theorem i12HSBadRatE32_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadRatE32 =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![-1, -4 / 3, 56 / 9, 1520 / 27, 24224 / 81, 330176 / 243] ε +
        ε ^ 6 * R ε := by
  unfold i12HSBadRatE32
  refine i12HSBad_rational_expansion
    (T := fun ε => -42262528 / 81 * ε ^ 4 + 267931648 / 243 * ε ^ 3 -
      206921216 / 243 * ε ^ 2 + 69179648 / 243 * ε - 8426752 / 243)
    (by fun_prop) (by fun_prop) (by norm_num) fun ε => ?_
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]
  ring

theorem i12HSBadRatE31_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadRatE31 =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, 3 / 2, 13 / 4, 57 / 8, 241 / 16, 993 / 32] ε + ε ^ 6 * R ε := by
  unfold i12HSBadRatE31
  refine i12HSBad_rational_expansion (T := fun ε => -993 / 8 * ε ^ 2 + 5987 / 16 * ε - 4033 / 16)
    (by fun_prop) (by fun_prop) (by norm_num) fun ε => ?_
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]
  ring

private theorem i12HSBad_iteratedDeriv_exp_lin (a : ℂ) (n : ℕ) :
    ∀ ε : ℂ, iteratedDeriv n (fun e => exp (a * e)) ε = a ^ n * exp (a * ε) := by
  induction n with
  | zero => intro ε; simp
  | succ n ih =>
    intro ε
    rw [iteratedDeriv_succ, funext ih]
    have h := (((hasDerivAt_id ε).const_mul a).cexp).const_mul (a ^ n)
    change deriv (fun e => a ^ n * exp (a * id e)) ε = _
    rw [h.deriv]
    simp only [id_eq, mul_one, pow_succ]
    ring

theorem i12HSBad_exp_linear_quintic (a : ℂ) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => exp (a * ε)) =ᶠ[𝓝 0] fun ε =>
      i12HSBadQPoly ![1, a, a ^ 2 / 2, a ^ 3 / 6, a ^ 4 / 24, a ^ 5 / 120] ε +
        ε ^ 6 * R ε := by
  have ha : AnalyticAt ℂ (fun ε => exp (a * ε)) 0 := by fun_prop
  obtain ⟨R, hR, he⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 6
  refine ⟨R, hR, ?_⟩
  filter_upwards [he] with ε hε
  rw [hε]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul, Nat.factorial,
    i12HSBad_iteratedDeriv_exp_lin, mul_zero, exp_zero, mul_one]
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]
  ring

private theorem i12HSBad_scale_cpow (ε : ℂ) :
    ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) = 2 * exp (-2 * (Real.log 2 : ℂ) * ε) := by
  have hH : i12H 0 = (1 / 2 : ℝ) := by norm_num [i12H]
  rw [hH, i12_cpow_lin (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub]
  push_cast
  rw [show -(Real.log 2 : ℂ) * (2 * ε - 1) =
    (Real.log 2 : ℂ) + -2 * (Real.log 2 : ℂ) * ε by ring, exp_add,
    ← ofReal_exp, Real.exp_log (by norm_num), ofReal_ofNat]

/-- The normalized elementary term in a form compatible with quintic jet arithmetic. -/
theorem i12HSBadElementary_scaled_eq_factors :
    i12HSBadElementaryScaled =ᶠ[𝓝 0] fun ε =>
      0 - (i12HSBadRat ε * i12HSBadGammaBB ε * i12HSBadGammaB0 ε) +
        ε * (i12HSBadRatE32 ε * i12HSBadGammaE32 ε) +
        ε * (i12HSBadRatE31 ε * i12HSBadGammaE31 ε) +
        (ε * i12HSP (2 * ε - 1) ε) * i12HSBadRat ε * i12HSBadGammaBW ε +
        exp (-2 * (Real.log 2 : ℂ) * ε) * i12HSBadRat ε * i12HSBadGammaBW ε *
          (2 - i12HSBadGammaB0 ε) := by
  have hp (f : ℂ → ℂ) (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
      ∀ᶠ e in 𝓝 0, f e ≠ 0 := hf.eventually_ne h0
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8),
    hp (fun e => 1 - e) (by fun_prop) (by norm_num),
    hp (fun e => 2 - e) (by fun_prop) (by norm_num),
    hp (fun e => 2 * e - 1) (by fun_prop) (by norm_num)] with ε hε ha hb hc
  change _ ≠ 0 at ha hb hc
  have hs : ‖ε‖ < 1 / 8 := by simpa using hε
  have hA : i12HSBadRatE32 ε =
      i12HSBadGammaE3Rat ε / ((1 - 3 * ε) * (2 * ε - 1)) := by
    unfold i12HSBadRatE32 i12HSBadGammaE3Rat
    rw [div_div]
  have hB : i12HSBadRatE31 ε =
      (-1 / ((1 - ε) * (2 * ε - 1)) + (2 - 3 * ε) / ((1 - ε) * (2 - ε))) / 2 := by
    unfold i12HSBadRatE31
    field_simp
  rw [i12HSBadElementaryScaled, i12HSBad_scale_cpow, i12HSBadBw_eq_gamma hs, hA, hB]
  unfold i12HSBadRat
  ring

end QED.ThreeLoopD
