/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AffineLogPrimitive
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial numerators with an affine logarithm

Expanding the polynomial at the zero of the affine logarithm gives
an elementary primitive that vanishes continuously at that zero.
-/

public section

open Real Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Elementary primitive at the zero of an affine logarithm. -/
@[expose] noncomputable def i1ShiftedLogPower (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (x-a)^(n+1)*(log (x-a)-1/((n : ℝ)+1))/((n : ℝ)+1)

private theorem hasDerivAt_i1ShiftedLogPower {a x : ℝ} (n : ℕ) (hx : x ≠ a) :
    HasDerivAt (i1ShiftedLogPower a n) ((x-a)^n*log (x-a)) x := by
  have H := (hasDerivAt_id' x).sub_const a
  have hN : (n : ℝ)+1 ≠ 0 := by positivity
  have hX := sub_ne_zero.mpr hx
  have D := ((H.pow (n+1)).mul ((H.log hX).sub_const (1/((n : ℝ)+1)))).div_const
    ((n : ℝ)+1)
  refine D.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
  field_simp [hN,hX]
  ring

/-- Primitive of a monomial times the logarithm of an affine factor of slope one. -/
@[expose] noncomputable def i1AffineLogPolynomialPrimitive (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*a^(n-k)*i1ShiftedLogPower a k x

/-- Differentiate the finite binomial sum away from the zero of the log argument. -/
theorem hasDerivAt_i1AffineLogPolynomialPrimitive {a x : ℝ} (n : ℕ) (hx : x ≠ a) :
    HasDerivAt (i1AffineLogPolynomialPrimitive a n) (x^n*log (x-a)) x := by
  have H := HasDerivAt.fun_sum (u := Finset.range (n+1)) fun k _ =>
    (hasDerivAt_i1ShiftedLogPower k hx).const_mul ((n.choose k : ℝ)*a^(n-k))
  refine H.congr_deriv ?_
  calc
    _ = (∑ k ∈ Finset.range (n+1), (x-a)^k*a^(n-k)*(n.choose k : ℝ))*log (x-a) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← add_pow, sub_add_cancel]

end QED.ThreeLoopE
