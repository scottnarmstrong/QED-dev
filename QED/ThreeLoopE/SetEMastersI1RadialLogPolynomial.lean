/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Primitives of the radial endpoint coefficients

The local expansions have integer powers of the distance and polynomial
dependence on its logarithm. Integrating a term at exponent zero uses
ordinary polynomial integration in the logarithm. At nonzero exponent
the coefficient is obtained by a finite derivative recurrence.
-/

public section

open Polynomial Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The finite derivative recurrence for nonzero exponents. -/
@[expose] noncomputable def i1RadialLogRecurrence (a : ℝ) : ℕ → ℝ[X] → ℝ[X]
  | 0, _ => 0
  | k+1, P => C a⁻¹ * P - C a⁻¹ * i1RadialLogRecurrence a k P.derivative

private theorem i1RadialLogRecurrence_identity {a : ℝ} (ha : a ≠ 0) (k : ℕ) (P : ℝ[X])
    (hP : derivative^[k] P = 0) :
    C a * i1RadialLogRecurrence a k P + (i1RadialLogRecurrence a k P).derivative = P := by
  induction k generalizing P with
  | zero => simpa [i1RadialLogRecurrence] using hP.symm
  | succ k ih =>
    have hp : derivative^[k] P.derivative = 0 := by
      rwa [Function.iterate_succ_apply] at hP
    have H := ih P.derivative hp
    have hC : (C a : ℝ[X]) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    simp only [i1RadialLogRecurrence, derivative_sub, derivative_C_mul]
    calc
      _ = (C a * C a⁻¹) * P + C a⁻¹ *
          (P.derivative - (C a * i1RadialLogRecurrence a k P.derivative +
            (i1RadialLogRecurrence a k P.derivative).derivative)) := by ring
      _ = _ := by rw [hC, H, sub_self, mul_zero, add_zero, one_mul]

/-- The zero-exponent polynomial antiderivative with zero constant. -/
@[expose] noncomputable def i1RadialLogAntiderivative (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ P.support, C (P.coeff k/(k+1 : ℝ))*X^(k+1)

private theorem derivative_i1RadialLogAntiderivative (P : ℝ[X]) :
    (i1RadialLogAntiderivative P).derivative = P := by
  unfold i1RadialLogAntiderivative
  rw [derivative_sum]
  calc
    _ = ∑ k ∈ P.support, monomial k (P.coeff k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
      rw [← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
      rw [Nat.cast_add, Nat.cast_one]
      rw [div_mul_cancel₀ _ (by positivity : 0 < (k : ℝ)+1).ne']
    _ = P := P.sum_monomial_eq
/-- The coefficient of the logarithm in the primitive of a single endpoint term. -/
@[expose] noncomputable def i1RadialLogPrimitiveCoeff (n : ℤ) (P : ℝ[X]) : ℝ[X] :=
  if n = 0 then i1RadialLogAntiderivative P
  else i1RadialLogRecurrence (n : ℝ) (P.natDegree+1) P

private theorem i1RadialLogPrimitiveCoeff_identity (n : ℤ) (P : ℝ[X]) :
    C (n : ℝ) * i1RadialLogPrimitiveCoeff n P + (i1RadialLogPrimitiveCoeff n P).derivative = P := by
  by_cases hn : n = 0
  · subst n
    simp [i1RadialLogPrimitiveCoeff, derivative_i1RadialLogAntiderivative]
  · rw [i1RadialLogPrimitiveCoeff, ite_eq_right hn]
    exact i1RadialLogRecurrence_identity (by exact_mod_cast hn) _ _ <|
      iterate_derivative_eq_zero (Nat.lt_succ_self _)

/-- Differentiate the power-log primitive, with the exponent-one shift made explicit. -/
theorem hasDerivAt_i1RadialLogPrimitive (n : ℤ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^n * (i1RadialLogPrimitiveCoeff n P).eval (log t))
      (x^(n-1)*P.eval (log x)) x := by
  let Q := i1RadialLogPrimitiveCoeff n P
  have hd := (hasDerivAt_zpow n x (Or.inl hx.ne')).mul
    ((Q.hasDerivAt (log x)).comp x (Real.hasDerivAt_log hx.ne'))
  refine hd.congr_deriv ?_
  have h := congrArg (eval (log x)) (i1RadialLogPrimitiveCoeff_identity n P)
  simp only [eval_add, eval_mul, eval_C] at h
  have H : x^n * x⁻¹ = x^(n-1) := by
    rw [zpow_sub₀ hx.ne', zpow_one, div_eq_mul_inv]
  change ((n : ℝ)*x^(n-1))*Q.eval (log x) +
    x^n*(Q.derivative.eval (log x)*x⁻¹) = x^(n-1)*P.eval (log x)
  rw [← h]
  change _ = x^(n-1)*((n : ℝ)*Q.eval (log x) + Q.derivative.eval (log x))
  rw [show x^n*(Q.derivative.eval (log x)*x⁻¹) =
      (x^n*x⁻¹)*Q.derivative.eval (log x) by ring, H]
  ring

end QED.ThreeLoopE
