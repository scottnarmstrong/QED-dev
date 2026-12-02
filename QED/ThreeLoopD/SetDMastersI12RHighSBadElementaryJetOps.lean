/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSJet
public import Mathlib.Data.Fin.VecNotation

/-!
# Set (d), master I₁₂: arithmetic with quintic Taylor polynomials

An explicit six-entry coefficient vector makes the finite algebra of
the normalized beta expression independent of its analytic remainders.
-/

public section

open Complex Filter
open scoped Topology

namespace QED.ThreeLoopD

/-- Evaluation of a quintic polynomial from its six coefficients. -/
@[expose] def i12HSBadQPoly (a : Fin 6 → ℂ) (ε : ℂ) : ℂ :=
  a 0 + a 1 * ε + a 2 * ε ^ 2 + a 3 * ε ^ 3 + a 4 * ε ^ 4 + a 5 * ε ^ 5

/-- The first six coefficients of the product of two quintic polynomials. -/
@[expose] def i12HSBadQMul (a b : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![a 0 * b 0, a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0,
    a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0]

theorem i12HSBad_quintic_mul {f g : ℂ → ℂ} {a b : Fin 6 → ℂ}
    (hf : ∃ F, AnalyticAt ℂ F 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * F ε)
    (hg : ∃ G, AnalyticAt ℂ G 0 ∧ g =ᶠ[𝓝 0] fun ε => i12HSBadQPoly b ε + ε ^ 6 * G ε) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => f ε * g ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly (i12HSBadQMul a b) ε + ε ^ 6 * R ε := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun ε =>
    (a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1) +
    (a 2 * b 5 + a 3 * b 4 + a 4 * b 3 + a 5 * b 2) * ε +
    (a 3 * b 5 + a 4 * b 4 + a 5 * b 3) * ε ^ 2 +
    (a 4 * b 5 + a 5 * b 4) * ε ^ 3 + a 5 * b 5 * ε ^ 4 +
    F ε * i12HSBadQPoly b ε + i12HSBadQPoly a ε * G ε + ε ^ 6 * F ε * G ε, ?_, ?_⟩
  · unfold i12HSBadQPoly
    fun_prop
  · filter_upwards [hf, hg] with ε h1 h2
    rw [h1, h2]
    norm_num [i12HSBadQPoly, i12HSBadQMul, Matrix.cons_val_succ]
    ring

theorem i12HSBad_quintic_add {f g : ℂ → ℂ} {a b : Fin 6 → ℂ}
    (hf : ∃ F, AnalyticAt ℂ F 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * F ε)
    (hg : ∃ G, AnalyticAt ℂ G 0 ∧ g =ᶠ[𝓝 0] fun ε => i12HSBadQPoly b ε + ε ^ 6 * G ε) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => f ε + g ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly (fun i => a i + b i) ε + ε ^ 6 * R ε := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun ε => F ε + G ε, by fun_prop, ?_⟩
  filter_upwards [hf, hg] with ε h1 h2
  rw [h1, h2]
  unfold i12HSBadQPoly
  ring

theorem i12HSBad_quintic_sub {f g : ℂ → ℂ} {a b : Fin 6 → ℂ}
    (hf : ∃ F, AnalyticAt ℂ F 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * F ε)
    (hg : ∃ G, AnalyticAt ℂ G 0 ∧ g =ᶠ[𝓝 0] fun ε => i12HSBadQPoly b ε + ε ^ 6 * G ε) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => f ε - g ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly (fun i => a i - b i) ε + ε ^ 6 * R ε := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun ε => F ε - G ε, by fun_prop, ?_⟩
  filter_upwards [hf, hg] with ε h1 h2
  rw [h1, h2]
  unfold i12HSBadQPoly
  ring

theorem i12HSBad_quintic_const (c : ℂ) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun _ : ℂ => c) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly ![c, 0, 0, 0, 0, 0] ε + ε ^ 6 * R ε := by
  refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ε => ?_⟩
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]

theorem i12HSBad_quintic_mul_e {f : ℂ → ℂ} {a b c d e : ℂ} (h : i12HSJ f a b c d e) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => ε * f ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly ![0, a, b, c, d, e] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨R, hR, ?_⟩
  filter_upwards [h] with ε hε
  rw [hε]
  norm_num [i12HSBadQPoly, Matrix.cons_val_succ]
  ring

theorem i12HSBad_quintic_shift {f : ℂ → ℂ} {a : Fin 6 → ℂ}
    (h : ∃ R, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * R ε) :
    ∃ R, AnalyticAt ℂ R 0 ∧ (fun ε => ε * f ε) =ᶠ[𝓝 0]
      fun ε => i12HSBadQPoly ![0, a 0, a 1, a 2, a 3, a 4] ε + ε ^ 6 * R ε := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun ε => a 5 + ε * R ε, by fun_prop, ?_⟩
  filter_upwards [h] with ε hε
  rw [hε]
  simp [i12HSBadQPoly]
  ring

theorem i12HSBad_quintic_analytic {f : ℂ → ℂ} {a : Fin 6 → ℂ}
    (h : ∃ R, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * R ε) :
    AnalyticAt ℂ f 0 := by
  obtain ⟨R, hR, h⟩ := h
  refine AnalyticAt.congr ?_ h.symm
  unfold i12HSBadQPoly
  fun_prop

theorem i12HSBad_quintic_coeff_four_five {f : ℂ → ℂ} {a : Fin 6 → ℂ}
    (h : ∃ R, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun ε => i12HSBadQPoly a ε + ε ^ 6 * R ε) :
    iteratedDeriv 4 f 0 = 24 * a 4 ∧ iteratedDeriv 5 f 0 = 120 * a 5 := by
  obtain ⟨R, hR, h⟩ := h
  have hp : AnalyticAt ℂ (i12HSBadQPoly a) 0 := by unfold i12HSBadQPoly; fun_prop
  have he (n : ℕ) (hn : n < 6) :
      iteratedDeriv n f 0 = iteratedDeriv n (i12HSBadQPoly a) 0 := by
    have hC : ContDiffAt ℂ n R 0 := hR.contDiffAt
    have hp' : ContDiffAt ℂ n (i12HSBadQPoly a) 0 := hp.contDiffAt
    rw [h.iteratedDeriv_eq n, iteratedDeriv_fun_add hp' (by fun_prop),
      iteratedDeriv_fun_mul (by fun_prop) hC, Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [iteratedDeriv_pow, zero_pow (show 6 - i ≠ 0 by omega), mul_zero, zero_mul]
  constructor
  · rw [he 4 (by norm_num)]
    unfold i12HSBadQPoly
    simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_const]
    norm_num
    change iteratedDeriv 4 (fun x => a 1 * id x) 0 + _ = _
    rw [iteratedDeriv_const_mul_field (a 1) id, iteratedDeriv_id]
    norm_num
    ring
  · rw [he 5 (by norm_num)]
    unfold i12HSBadQPoly
    simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_const]
    norm_num
    change iteratedDeriv 5 (fun x => a 1 * id x) 0 + _ = _
    rw [iteratedDeriv_const_mul_field (a 1) id, iteratedDeriv_id]
    norm_num
    ring

end QED.ThreeLoopD
