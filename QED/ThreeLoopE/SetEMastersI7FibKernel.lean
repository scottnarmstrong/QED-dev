/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
public meta import Lean.Parser.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Kernels for the fibrations of the I7 fiber
-/

@[expose] public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- Unfold the listed definitions and prove an identity of rational functions. -/
macro "i7fib_ratio" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ds,*, List.getD_cons_succ, List.getD_cons_zero]
             try simp only [zpow_zero, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg]
             first
               | done
               | ring1
               | (field_simp; done)
               | (field_simp; ring1)))

/-- Match a quotient with its numerator and denominator written as polynomials. -/
macro "i7fib_quot" "[" d:ident "]" : tactic =>
  `(tactic| (simp only [$d:ident]
             first
               | ring1
               | exact congrArg₂ (· / ·) (by ring) (by ring)))

/-- Compare two quotients through their numerators and denominators. -/
macro "i7fib_quot₂" "[" c:ident "," d:ident "]" : tactic =>
  `(tactic| (simp only [$c:ident, $d:ident]
             try exact congrArg₂ (· / ·) (by ring) (by ring)))

/-- Prove a relation between logarithms of positive limit letters. -/
macro "i7fib_atom" "[" d:ident "]" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil, MwordSum.value_cons, MwordSum.value_nil,
               MwordSum.keyValue, MwordSum.poly_cons, MwordSum.poly_nil, List.headD_cons,
               List.tail_cons, List.prod_cons, List.prod_nil, $d:ident]
             simp (disch := positivity) only [mwordInf_singleton, log_mul, log_div, log_pow,
               log_one]
             push_cast
             ring1))

/-- Kernels of the letters `R k` of the current variable. -/
noncomputable def i7FibKernel (R : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := (t + R k)⁻¹

theorem i7Fib_kernel_good {R : ℕ → ℝ} (h0 : R 0 = 0) (hR : ∀ k, 0 < R (k + 1)) (B : ℝ) (k : ℕ) :
    MwordGood (i7FibKernel R) 0 B k := by
  have h : 0 ≤ R k := by
    cases k with
    | zero => exact h0.ge
    | succ k => exact (hR k).le
  have hg := mwordGood_real (B := B) (Or.inl h)
  refine ⟨fun hk t => by simp [i7FibKernel, hk, h0], hg.cont, fun hk b hb => hg.bdd ?_ b hb⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact (hR k).ne'

/-- Kernels of the last fibration: the three harmonic letters and a quadratic letter. -/
noncomputable def i7FibKerB : ℕ → ℝ → ℝ
  | 0, t => t⁻¹
  | 1, t => (1 + t)⁻¹
  | 2, t => (1 - t)⁻¹
  | 3, t => (2 * t + 1) / (t ^ 2 + t + 1)
  | _, _ => 0

theorem i7FibKerB_good (k : ℕ) : MwordGood i7FibKerB 0 1 k := by
  match k with
  | 0 => exact ⟨fun _ _ => rfl, continuousOn_id.inv₀ fun t ht => ht.1.ne', fun h => absurd rfl h⟩
  | 1 =>
    refine ⟨fun h => absurd h one_ne_zero, ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_,
      fun _ b hb => ⟨1, fun t ht => ?_⟩⟩
    · linarith [ht.1]
    · have h : 1 ≤ 1 + t := by linarith [ht.1]
      rw [i7FibKerB, abs_of_pos (inv_pos.2 (by linarith))]
      exact inv_le_one_of_one_le₀ h
  | 2 =>
    refine ⟨fun h => absurd h two_ne_zero, ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_,
      fun _ b hb => ⟨(1 - b)⁻¹, fun t ht => ?_⟩⟩
    · linarith [ht.2]
    · have h : 0 < 1 - b := sub_pos.2 hb
      have h1 : 1 - b ≤ 1 - t := by linarith [ht.2]
      rw [i7FibKerB, abs_of_pos (inv_pos.2 (h.trans_le h1))]
      exact inv_anti₀ h h1
  | 3 =>
    refine ⟨fun h => absurd h three_ne_zero, ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t ht => ?_, fun _ b hb => ⟨3, fun t ht => ?_⟩⟩
    · nlinarith [ht.1]
    · have h0 := ht.1
      have h1 : t < 1 := ht.2.trans_lt hb
      rw [i7FibKerB, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
  | n + 4 => exact ⟨fun h => absurd h (by omega), continuousOn_const, fun _ _ _ => ⟨0, by simp
      [i7FibKerB]⟩⟩

private theorem i7Fib_deriv_quartic (e₀ e₁ e₂ e₃ e₄ y : ℝ) :
    HasDerivAt (fun t : ℝ => e₀ + e₁ * t + e₂ * t ^ 2 + e₃ * t ^ 3 + e₄ * t ^ 4)
      (e₁ + 2 * e₂ * y + 3 * e₃ * y ^ 2 + 4 * e₄ * y ^ 3) y := by
  have h1 := (((hasDerivAt_id' y).const_mul e₁).const_add e₀)
  have h2 := (hasDerivAt_pow 2 y).const_mul e₂
  have h3 := (hasDerivAt_pow 3 y).const_mul e₃
  have h4 := (hasDerivAt_pow 4 y).const_mul e₄
  refine HasDerivAt.congr_deriv
    (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add h1 h2) h3) h4) ?_
  push_cast
  ring

/-- The derivative of a quotient of quartic polynomials. -/
theorem i7Fib_deriv_ratio (n₀ n₁ n₂ n₃ n₄ d₀ d₁ d₂ d₃ d₄ : ℝ) {f : ℝ → ℝ} {f' y : ℝ}
    (hf : ∀ t, f t = (n₀ + n₁ * t + n₂ * t ^ 2 + n₃ * t ^ 3 + n₄ * t ^ 4) /
      (d₀ + d₁ * t + d₂ * t ^ 2 + d₃ * t ^ 3 + d₄ * t ^ 4))
    (hd : d₀ + d₁ * y + d₂ * y ^ 2 + d₃ * y ^ 3 + d₄ * y ^ 4 ≠ 0)
    (hf' : f' = ((n₁ + 2 * n₂ * y + 3 * n₃ * y ^ 2 + 4 * n₄ * y ^ 3) *
        (d₀ + d₁ * y + d₂ * y ^ 2 + d₃ * y ^ 3 + d₄ * y ^ 4) -
      (n₀ + n₁ * y + n₂ * y ^ 2 + n₃ * y ^ 3 + n₄ * y ^ 4) *
        (d₁ + 2 * d₂ * y + 3 * d₃ * y ^ 2 + 4 * d₄ * y ^ 3)) /
      (d₀ + d₁ * y + d₂ * y ^ 2 + d₃ * y ^ 3 + d₄ * y ^ 4) ^ 2) : HasDerivAt f f' y := by
  rw [funext hf, hf']
  exact (i7Fib_deriv_quartic n₀ n₁ n₂ n₃ n₄ y).div (i7Fib_deriv_quartic d₀ d₁ d₂ d₃ d₄ y) hd

/-- The leading behaviour at `0` of a power times a quotient of quartic polynomials. -/
theorem i7Fib_lead_ratio (e : ℤ) (n₀ n₁ n₂ n₃ n₄ d₀ d₁ d₂ d₃ d₄ : ℝ) {f : ℝ → ℝ} {ℓ : ℝ}
    (hd : d₀ ≠ 0) (hℓ : n₀ / d₀ = ℓ) (hf : ∀ y, 0 < y →
      f y = y ^ e * ((n₀ + n₁ * y + n₂ * y ^ 2 + n₃ * y ^ 3 + n₄ * y ^ 4) /
        (d₀ + d₁ * y + d₂ * y ^ 2 + d₃ * y ^ 3 + d₄ * y ^ 4))) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] (0 : ℝ), |f y - y ^ e * ℓ| ≤ C * y ^ (e + 1) := by
  refine mwordFamily_lead ((i7Fib_deriv_quartic n₀ n₁ n₂ n₃ n₄ 0).div
    (i7Fib_deriv_quartic d₀ d₁ d₂ d₃ d₄ 0) (by simpa using hd)) (by simpa using hℓ) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using hf y hy

end QED.ThreeLoopE
