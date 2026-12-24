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
# Finite parts under the maps `a + b x`, `a x / (b + x)` and `x (2 + x)`

* `hasFP_comp_affine`: `x ↦ a + b x` onto `(a, ∞)`, slope `1` at infinity;
* `hasFP_of_affine`: the converse, from `f (a + b x)` to `f`;
* `hasFP_of_mobius`: from `f (a x / (b + x))` to `f`, for `f` on `(0, a)`;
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

theorem reparEnd_affine_right (ha : 0 < a) (hb : 0 < b) :
    ReparEnd (fun s => log (a + b * exp s)) (fun s => b * exp s / (a + b * exp s)) 1 (log b) := by
  refine ⟨zero_le_one, .of_le (c := a / b) (by positivity) fun s _ => ?_,
    .of_le (c := a / b) (by positivity) fun s _ => ?_⟩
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

theorem reparEnd_affine_left (ha : 0 < a) (hb : 0 < b) :
    ReparEnd (fun s => -log (a + b * exp (-s))) (fun s => b * exp (-s) / (a + b * exp (-s))) 0
      (-log a) := by
  refine ⟨le_rfl, .of_le (c := b / a) (by positivity) fun s _ => ?_,
    .of_le (c := b / a) (by positivity) fun s _ => ?_⟩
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
    (reparEnd_affine_right ha hb) (reparEnd_affine_left ha hb) hf (fun h => (one_ne_zero h).elim)
    (fun _ => ⟨rfl, fun x hx => hz _ (exp_pos x) ((lt_log_iff_exp_lt ha).1 hx)⟩)
  refine hasFP_iff.2 ?_
  simp only [exp_log (hpos _), eval_zero, intervalIntegral.integral_zero, sub_zero] at h
  simpa only [integral_dlog, logTail_exp] using h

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

/-- Shifted tails. -/
theorem repar_shift_integral (Q : ℝ[X]) (c : ℝ) :
    ∫ u in (0)..c, (Q.comp (X - C c)).eval u = ∫ u in (-c)..0, Q.eval u := by
  simp only [eval_comp, eval_sub, eval_X, eval_C]
  rw [intervalIntegral.integral_comp_sub_right (fun u => Q.eval u)]
  simp

theorem repar_shift_comp (Q : ℝ[X]) (c : ℝ) :
    C 1 * (Q.comp (X - C c)).comp (C 1 * X + C c) = Q := by
  simp [comp_assoc]

/-- The affine change of variable, converse: `f` lives on `(a, ∞)` and `f (a + b x)` has a tail
only at infinity. -/
theorem hasFP_of_affine (ha : 0 < a) (hb : 0 < b) (hz : ∀ x, 0 < x → x ≤ a → f x = 0)
    (hf : Integrable (fun x => f (a + b * x) * (b * x / (a + b * x)) - logTail 0 Q x) dlogMeasure)
    {c : ℝ} (hc : HasFP (fun x => f (a + b * x) * (b * x / (a + b * x))) c) :
    HasFP f (c - ∫ u in (-log b)..0, Q.eval u) := by
  rw [integrable_dlog_iff] at hf
  simp only [logTail_exp] at hf
  rw [hasFP_iff] at hc
  have hpos (s : ℝ) : 0 < a + b * exp s := by positivity
  have hr (x : ℝ) (hx : x ∉ range fun s => log (a + b * exp s)) : f (exp x) = 0 := by
    refine hz _ (exp_pos x) (not_lt.1 fun h => hx ⟨log ((exp x - a) / b), ?_⟩)
    beta_reduce
    rw [exp_log (div_pos (sub_pos.2 h) hb), mul_div_cancel₀ _ hb.ne', add_sub_cancel, log_exp]
  have hs (x : ℝ) (hx : log (a + b * exp 0) < x) : x ∈ range fun s => log (a + b * exp s) := by
    have h : a < exp x := by
      have := (log_lt_iff_lt_exp (hpos 0)).1 hx
      have := mul_pos hb (exp_pos 0)
      linarith
    refine ⟨log ((exp x - a) / b), ?_⟩
    beta_reduce
    rw [exp_log (div_pos (sub_pos.2 h) hb), mul_div_cancel₀ _ hb.ne', add_sub_cancel, log_exp]
  have h := hasFPR_repar_symm (H := fun s => f (exp s)) (σ := fun s => log (a + b * exp s))
    (σ' := fun s => b * exp s / (a + b * exp s)) (k := 1) (k' := 0) (α := log b) (β := log a)
    (P := 0) (Q := Q.comp (X - C (log b))) (c := c)
    (fun s => (((hasDerivAt_exp s).const_mul b).const_add a).log (hpos s).ne')
    (fun s => by positivity)
    (fun s t h => exp_injective (mul_left_cancel₀ hb.ne'
      (add_left_cancel (log_injOn_pos (hpos s) (hpos t) h))))
    (reparEnd_affine_right ha hb) (reparEnd_affine_left ha hb)
    (by simpa only [exp_log (hpos _), repar_shift_comp, zero_comp, mul_zero] using hf)
    (fun x hx hn => (hn (hs x hx)).elim) (fun x _ hn => ⟨hr x hn, rfl⟩)
    (fun h => (one_ne_zero h).elim)
    (fun _ => ⟨rfl, fun x hx => hz _ (exp_pos x) ((lt_log_iff_exp_lt ha).1 hx).le⟩)
    (by simpa only [exp_log (hpos _)] using hc)
  rw [repar_shift_integral] at h
  simpa only [eval_zero, intervalIntegral.integral_zero, sub_zero] using hasFP_iff.2 h

/-- The map `x ↦ a x / (b + x)` onto `(0, a)`, converse: `f` lives on `(0, a)` and
`f (a x / (b + x))` has a tail only at `0`. -/
theorem hasFP_of_mobius (ha : 0 < a) (hb : 0 < b) (hz : ∀ x, a ≤ x → f x = 0)
    (hf : Integrable (fun x => f (a * x / (b + x)) * (b / (b + x)) - logTail P 0 x) dlogMeasure)
    {c : ℝ} (hc : HasFP (fun x => f (a * x / (b + x)) * (b / (b + x))) c) :
    HasFP f (c + ∫ u in (-log (a / b))..0, P.eval u) := by
  rw [integrable_dlog_iff] at hf
  simp only [logTail_exp] at hf
  rw [hasFP_iff] at hc
  have hpos (s : ℝ) : 0 < a * exp s / (b + exp s) := by positivity
  have hs (x : ℝ) (hx : x < log a) : x ∈ range fun s => log (a * exp s / (b + exp s)) := by
    have h : exp x < a := (lt_log_iff_exp_lt ha).1 hx
    have h' := exp_pos x
    have h2 : 0 < b * exp x / (a - exp x) := div_pos (by positivity) (sub_pos.2 h)
    refine ⟨log (b * exp x / (a - exp x)), ?_⟩
    beta_reduce
    rw [exp_log h2]
    have h3 : a - exp x ≠ 0 := (sub_pos.2 h).ne'
    have h4 : a * (b * exp x / (a - exp x)) / (b + b * exp x / (a - exp x)) = exp x := by
      have h5 : b + b * exp x / (a - exp x) = a * b / (a - exp x) := by field_simp; ring
      rw [h5]
      field_simp
    rw [h4, log_exp]
  have hlt (s : ℝ) : log (a * exp s / (b + exp s)) < log a := by
    refine log_lt_log (hpos s) ((div_lt_iff₀ (by positivity)).2 ?_)
    nlinarith [exp_pos s, mul_pos ha hb]
  have hr (x : ℝ) (hx : log a ≤ x) : f (exp x) = 0 := hz _ ((log_le_iff_le_exp ha).1 hx)
  have hd (s : ℝ) : HasDerivAt (fun s => log (a * exp s / (b + exp s))) (b / (b + exp s)) s :=
    ((((hasDerivAt_exp s).const_mul a).fun_div ((hasDerivAt_exp s).const_add b)
      (by positivity)).log (hpos s).ne').congr_deriv (by field_simp; ring)
  have h := hasFPR_repar_symm (H := fun s => f (exp s))
    (σ := fun s => log (a * exp s / (b + exp s))) (σ' := fun s => b / (b + exp s))
    (k := 0) (k' := 1) (α := log a) (β := log (a / b))
    (P := P.comp (X - C (log (a / b)))) (Q := 0) (c := c) hd (fun s => by positivity)
    (fun s t h => exp_injective (by
      have h1 := log_injOn_pos (hpos s) (hpos t) h
      rw [div_eq_div_iff (by positivity) (by positivity)] at h1
      have h2 : a * b * (exp s - exp t) = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by positivity))))
    ⟨le_rfl, .of_le (c := b) hb.le fun s _ => ?_, .of_le (c := b) hb.le fun s _ => ?_⟩
    ⟨zero_le_one, .of_le (c := 1 / b) (by positivity) fun s _ => ?_,
      .of_le (c := 1 / b) (by positivity) fun s _ => ?_⟩
    (by simpa only [exp_log (hpos _), repar_shift_comp, zero_comp, mul_zero] using hf)
    (fun x _ hn => ⟨hr x (not_lt.1 fun h => hn (hs x h)), rfl⟩)
    (fun x hx hn => (hn (hs x (hx.trans (hlt 0)))).elim)
    (fun _ => ⟨rfl, fun x hx => hr x hx.le⟩) (fun h => (one_ne_zero h).elim)
    (by simpa only [exp_log (hpos _)] using hc)
  · rw [repar_shift_integral] at h
    simp only [eval_zero, intervalIntegral.integral_zero, zero_sub, sub_neg_eq_add] at h
    exact hasFP_iff.2 h
  · have e : log (a * exp s / (b + exp s)) - (C 0 * X + C (log a)).eval s =
        -log (1 + b * exp (-s)) := by
      rw [show a * exp s / (b + exp s) = a / (1 + b * exp (-s)) by
        rw [exp_neg]; field_simp; ring, log_div ha.ne' (by positivity)]
      simp
    rw [e, abs_neg]
    exact log_one_add_bounds (by positivity)
  · simp only [eval_C, sub_zero]
    rw [abs_of_pos (by positivity), exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hb.le (exp_pos s) (by linarith)
  · have e : -log (a * exp (-s) / (b + exp (-s))) - (C 1 * X + C (-log (a / b))).eval s =
        log (1 + 1 / b * exp (-s)) := by
      rw [show a * exp (-s) / (b + exp (-s)) = a / b * exp (-s) / (1 + 1 / b * exp (-s)) by
        field_simp, log_div (by positivity) (by positivity),
        log_mul (by positivity) (exp_pos _).ne', log_exp]
      simp
      ring
    rw [e]
    exact log_one_add_bounds (by positivity)
  · have e : b / (b + exp (-s)) - (C 1).eval s = -(exp (-s) / (b + exp (-s))) := by
      simp only [eval_C]
      field_simp
      ring
    rw [e, abs_neg, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (exp_pos _).le hb (by linarith [exp_pos (-s)])

/-- A change of the inner variable: if for almost every `y` the inner finite part changes by `c y`,
the iterated finite part changes by the finite part of `c`. -/
theorem HasIterFP.change_inner {F F' : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {A B : ℝ} (H : HasIterFP F A)
    (h : ∀ᵐ y ∂dlogMeasure, ∀ g, HasFP (fun x => F x y) g → HasFP (fun x => F' x y) (g + c y))
    (hc : HasFP c B) : HasIterFP F' (A + B) := by
  obtain ⟨G, h1, h2⟩ := H
  refine ⟨fun y => G y + c y, ?_, h2.add hc⟩
  filter_upwards [h1, h] with y hy hy' using hy' _ hy

end QED.Polylog
