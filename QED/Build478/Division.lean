/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.Ratio
import Mathlib.Tactic.Ring

/-!
# Soundness of a divided ordinary residual

Two exact divisions remove the common denominator before any estimate is made.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open Polynomial Finset QED.FourLoop.Passage.Leg

noncomputable section

private theorem intMul (x y : ℤ) : Int.mul x y = x * y := rfl
private theorem intSub (x y : ℤ) : Int.sub x y = x - y := rfl

/-- The residual times the chart variable, before removing the divisor. -/
def raw (Q R : ℕ) (p m : ℤ[X]) :=
  X * (C (Q : ℤ) * derivative p + C (R : ℤ) * m)

/-- The product is divisible by the chart polynomial. The divided residual is small. -/
def Good (s : Spec) (f p m : ℤ[X]) : Prop :=
  ∃ Z g : ℤ[X], p = Z * f ∧ Divide.Small s.n s.a Z ∧ Divide.Small s.n s.e g ∧
    C (s.Q : ℤ) * derivative Z * f + C (s.R : ℤ) * m = g * f

/-- Integer widths sufficient for both divisions. -/
structure Width (s : Spec) (f : ℤ[X]) (P H A D : ℕ) : Prop where
  positive : f ≠ 0
  value : s.f = f.eval (2 ^ s.w)
  slope : s.df = (derivative f).eval (2 ^ s.w)
  size : MulLe f A
  der : MulLe (derivative f) D
  narrow : s.a + 1 ≤ s.w
  loose : s.e + 1 ≤ s.w
  lead : P + 2 ^ s.a * A < 2 ^ s.w
  residual : H * A + P * (s.Q * D) + 2 ^ s.e * (A * A) < 2 ^ s.w

/-- A successful pair of signed divisions gives the two identities in the polynomial ring. -/
theorem finish_sound {s : Spec} {f p m : ℤ[X]} {P H A D : ℕ}
    (hw : Width s f P H A D) (hp : CfLe p P) (hr : CfLe (raw s.Q s.R p m) H)
    (h : finish s (p.eval (2 ^ s.w)) ((raw s.Q s.R p m).eval (2 ^ s.w)) = true) :
    Good s f p m := by
  rw [finish, Bool.and_eq_true, hw.value, hw.slope] at h
  obtain ⟨Z, hz, hz'⟩ := Divide.sound hp hw.size hw.lead hw.narrow h.1
  let r := raw s.Q s.R p m
  let t := C (s.Q : ℤ) * X * derivative f
  have ht : MulLe t (s.Q * D) := by
    simpa only [Int.natAbs_natCast, mul_one] using
      ((MulLe.C (s.Q : ℤ)).mul MulLe.X).mul hw.der
  have hb : CfLe (r * f - p * t) (H * A + P * (s.Q * D)) := by
    intro k
    rw [coeff_sub, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hw.size r H hr k) (ht p P hp k))
  have hq : MulLe (X * (f * f)) (A * A) := by
    simpa only [one_mul] using MulLe.X.mul (hw.size.mul hw.size)
  have hk : Divide.check s.w s.n s.e ((X * (f * f)).eval (2 ^ s.w)).natAbs
      ((r * f - p * t).eval (2 ^ s.w)).natAbs = true := by
    simpa only [r, t, eval_mul, eval_sub, eval_C, eval_X, Int.natAbs_mul, Int.natAbs_pow,
      Int.ofNat_eq_natCast, intMul, intSub, Nat.mul_eq, Nat.pow_eq, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, show (2 : ℤ).natAbs = 2 from rfl] using h.2
  obtain ⟨g, hg, hg'⟩ := Divide.sound hb hq hw.residual hw.loose hk
  refine ⟨Z, g, hz, hz', hg', ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℤ)) hw.positive)
  dsimp only [r, t, raw] at hg
  rw [hz, derivative_mul] at hg
  linear_combination hg

end

end QED.FourLoop.GroupV.LegsB.Ratio
