/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartRepar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import QED.Polylog.FinitePartSwap

/-!
# Finite parts under the maps `a + b x` and `x (2 + x)`

* `hasFP_comp_affine`: `x ↦ a + b x` onto `(a, ∞)`, slope `1` at infinity;
* `hasFP_comp_quad`: `x ↦ x (2 + x)`, slope `1` at `0` and slope `2` at infinity;
* `HasIterFP.change_inner`: a change of the inner variable adds the finite part of the inner
  corrections.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {f : ℝ → ℝ} {P Q : ℝ[X]} {a b : ℝ}

theorem log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) : |log (1 + x)| ≤ x := by
  rw [abs_of_nonneg (log_nonneg (by linarith))]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

/-- A rate of order one. -/
theorem ReparNear.of_le {g : ℝ → ℝ} {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, 0 ≤ s → |g s - p.eval s| ≤ c * exp (-s)) : ReparNear g p :=
  ⟨1, c, one_pos, hc, fun s hs => by simpa using h s hs⟩

/-- The affine change of variable. The function vanishes on `(0, a)`. -/
theorem hasFP_comp_affine (ha : 0 < a) (hb : 0 < b)
    (hf : Integrable (fun x => f x - logTail 0 Q x) dlogMeasure)
    (hz : ∀ x, 0 < x → x < a → f x = 0) :
    HasFP (fun x => f (a + b * x) * (b * x / (a + b * x)))
      ((∫ x, (f x - logTail 0 Q x) ∂dlogMeasure) + ∫ u in (0)..log b, Q.eval u) := by
  rw [integrable_dlog_iff] at hf
  simp only [logTail_exp] at hf
  have hpos (s : ℝ) : 0 < a + b * exp s := by positivity
  have h := hasFPR_repar (H := fun s => f (exp s)) (σ := fun s => log (a + b * exp s))
    (σ' := fun s => b * exp s / (a + b * exp s)) (k := 1) (k' := 0) (α := log b) (β := log a)
    (P := 0) (Q := Q)
    (fun s => (((hasDerivAt_exp s).const_mul b).const_add a).log (hpos s).ne')
    (fun s => by positivity)
    (fun s t h => exp_injective (mul_left_cancel₀ hb.ne'
      (add_left_cancel (log_injOn_pos (hpos s) (hpos t) h))))
    ⟨zero_le_one, .of_le (c := a / b) (by positivity) fun s _ => ?_,
      .of_le (c := a / b) (by positivity) fun s _ => ?_⟩
    ⟨le_rfl, .of_le (c := b / a) (by positivity) fun s _ => ?_,
      .of_le (c := b / a) (by positivity) fun s _ => ?_⟩ hf (fun h => (one_ne_zero h).elim)
    (fun _ => ⟨rfl, fun x hx => hz _ (exp_pos x) ((lt_log_iff_exp_lt ha).1 hx)⟩)
  · refine hasFP_iff.2 ?_
    simp only [exp_log (hpos _), eval_zero, intervalIntegral.integral_zero, sub_zero] at h
    simpa only [integral_dlog, logTail_exp] using h
  · have e : log (a + b * exp s) - (C 1 * X + C (log b)).eval s = log (1 + a / b * exp (-s)) := by
      rw [show a + b * exp s = b * exp s * (1 + a / b * exp (-s)) by
        rw [exp_neg]; field_simp; ring, log_mul (by positivity) (by positivity),
        log_mul hb.ne' (exp_pos s).ne', log_exp]
      simp
      ring
    rw [e]
    exact log_one_add_bounds (by positivity)
  · have e : b * exp s / (a + b * exp s) - (C 1).eval s = -(a / (a + b * exp s)) := by
      simp only [eval_C]
      field_simp
      ring
    rw [e, abs_neg, abs_of_pos (by positivity), exp_neg, div_mul_eq_mul_div, ← div_eq_mul_inv,
      div_div, mul_comm (exp s)]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  · have e : -log (a + b * exp (-s)) - (C 0 * X + C (-log a)).eval s =
        -log (1 + b / a * exp (-s)) := by
      rw [show a + b * exp (-s) = a * (1 + b / a * exp (-s)) by field_simp,
        log_mul ha.ne' (by positivity)]
      simp
    rw [e, abs_neg]
    exact log_one_add_bounds (by positivity)
  · simp only [eval_C, sub_zero]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ha (by linarith [mul_pos hb (exp_pos (-s))])

/-- The change of variable `x (2 + x)`. -/
theorem hasFP_comp_quad (hf : Integrable (fun x => f x - logTail P Q x) dlogMeasure) :
    HasFP (fun x => f (x * (2 + x)) * ((2 + 2 * x) / (2 + x)))
      ((∫ x, (f x - logTail P Q x) ∂dlogMeasure) - ∫ u in (0)..log 2, P.eval u) := by
  rw [integrable_dlog_iff] at hf
  simp only [logTail_exp] at hf
  have hpos (s : ℝ) : 0 < exp s * (2 + exp s) := by positivity
  have hm (s t : ℝ) (h : exp s * (2 + exp s) = exp t * (2 + exp t)) : exp s = exp t := by
    have h1 : (exp s - exp t) * (2 + exp s + exp t) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by positivity))
  have el (s : ℝ) : log (exp s * (2 + exp s)) = s + log (2 + exp s) := by
    rw [log_mul (exp_pos s).ne' (by positivity), log_exp]
  have h := hasFPR_repar (H := fun s => f (exp s)) (σ := fun s => log (exp s * (2 + exp s)))
    (σ' := fun s => (2 + 2 * exp s) / (2 + exp s)) (k := 2) (k' := 1) (α := 0) (β := log 2)
    (P := P) (Q := Q)
    (fun s => ((hasDerivAt_exp s).mul ((hasDerivAt_exp s).const_add 2)).log (hpos s).ne'
      |>.congr_deriv (by simp only [Pi.mul_apply]; field_simp; ring))
    (fun s => by positivity) (fun s t h => exp_injective (hm s t (log_injOn_pos (hpos s) (hpos t) h)))
    ⟨zero_le_two, .of_le (c := 2) zero_le_two fun s _ => ?_,
      .of_le (c := 2) zero_le_two fun s _ => ?_⟩
    ⟨zero_le_one, .of_le (c := 1) zero_le_one fun s _ => ?_,
      .of_le (c := 1) zero_le_one fun s _ => ?_⟩ hf (fun h => (two_ne_zero h).elim)
    (fun h => (one_ne_zero h).elim)
  · refine hasFP_iff.2 ?_
    simp only [exp_log (hpos _), intervalIntegral.integral_same, zero_sub, ← sub_eq_add_neg] at h
    simpa only [integral_dlog, logTail_exp] using h
  · have e : log (exp s * (2 + exp s)) - (C (2 : ℝ) * X + C 0).eval s = log (1 + 2 * exp (-s)) := by
      rw [el, show 2 + exp s = exp s * (1 + 2 * exp (-s)) by
        rw [exp_neg]; field_simp; ring, log_mul (exp_pos s).ne' (by positivity), log_exp]
      simp
      ring
    rw [e]
    exact log_one_add_bounds (by positivity)
  · have e : (2 + 2 * exp s) / (2 + exp s) - (C 2).eval s = -(2 / (2 + exp s)) := by
      simp only [eval_C]
      field_simp
      ring
    rw [e, abs_neg, abs_of_pos (by positivity), exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left zero_le_two (exp_pos s) (by linarith)
  · have e : -log (exp (-s) * (2 + exp (-s))) - (C 1 * X + C (-log 2)).eval s =
        -log (1 + exp (-s) / 2) := by
      rw [el, show 2 + exp (-s) = 2 * (1 + exp (-s) / 2) by ring,
        log_mul two_ne_zero (by positivity)]
      simp
      ring
    rw [e, abs_neg]
    exact (log_one_add_bounds (by positivity)).trans (by linarith [exp_pos (-s)])
  · have e : (2 + 2 * exp (-s)) / (2 + exp (-s)) - (C 1).eval s = exp (-s) / (2 + exp (-s)) := by
      simp only [eval_C]
      field_simp
      ring
    rw [e, abs_of_pos (by positivity), one_mul]
    exact div_le_self (exp_pos _).le (by linarith [exp_pos (-s)])

/-- A change of the inner variable: if for almost every `y` the inner finite part changes by `c y`,
the iterated finite part changes by the finite part of `c`. -/
theorem HasIterFP.change_inner {F F' : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {A B : ℝ} (H : HasIterFP F A)
    (h : ∀ᵐ y ∂dlogMeasure, ∀ g, HasFP (fun x => F x y) g → HasFP (fun x => F' x y) (g + c y))
    (hc : HasFP c B) : HasIterFP F' (A + B) := by
  obtain ⟨G, h1, h2⟩ := H
  refine ⟨fun y => G y + c y, ?_, h2.add hc⟩
  filter_upwards [h1, h] with y hy hy' using hy' _ hy

end QED.Polylog
