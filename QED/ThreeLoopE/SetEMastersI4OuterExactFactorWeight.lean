/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactFactor

/-!
# Set (e), master I₄: weighted factored dilogarithms

The logarithmic derivatives of the factored argument and complement
are finite sums over the affine roots. These sums give the finite
parts of the polynomial and simple-pole dilogarithm primitives.
-/

@[expose] public section

open Real Polynomial

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Sum finite-part expressions after checking each input term. -/
def i4ExactSum (f : α → Option I4ExactFiniteValue) : List α → Option I4ExactFiniteValue
  | [] => some (.constant 0)
  | a :: u => do
    let A ← f a
    let S ← i4ExactSum f u
    return .add A S

theorem i4_exact_sum_sound {y : ℝ} {f : α → Option I4ExactFiniteValue} {g : α → ℝ}
    (hfg : ∀ a F, f a = some F → g a = F.value y)
    {u : List α} {F : I4ExactFiniteValue} (h : i4ExactSum f u = some F) :
    (u.map g).sum = F.value y := by
  induction u generalizing F with
  | nil =>
    rw [← Option.some.inj h]
    simp only [List.map_nil, List.sum_nil, i4_exact_finite_value_constant, Rat.cast_zero]
  | cons a u ih =>
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h]
    simp only [I4ExactFiniteValue.value, List.map_cons, List.sum_cons, hfg a A hA, ih hS]

/-- Insert the integer exponent as a scalar in a finite-part expression. -/
def i4ExactWeight (n : ℤ) (F : I4ExactFiniteValue) : I4ExactFiniteValue :=
  .mul (.constant n) F

theorem i4_exact_weight_value (y : ℝ) (n : ℤ) (F : I4ExactFiniteValue) :
    (i4ExactWeight n F).value y = n * F.value y := by
  simp only [i4ExactWeight, I4ExactFiniteValue.value]
  rw [i4_exact_finite_value_constant]
  norm_cast

/-- Finite part of the complementary logarithm with a polynomial primitive over a pole. -/
def i4ExactLogSumPolyValue (n : Bool) (C : I4ExactRational) (u : List (ℤ × I4ExactRational))
    (k e s : I4ExactRational) : Option I4ExactFiniteValue := do
  let R ← i4ExactPolyOverPoleValue n k e
  let S ← i4ExactSum (fun (l, a) => (i4ExactLogPolyOverPoleValue n a k e s).map
    (i4ExactWeight l)) u
  return .add (.mul (.logarithm C) R) S

theorem i4_exact_log_sum_poly_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {C k e s : I4ExactRational} {u : List (ℤ × I4ExactRational)}
    {F : I4ExactFiniteValue} (hs : s.value y = 1 ∨ s.value y = -1)
    (h : i4ExactLogSumPolyValue n C u k e s = some F) :
    i4OuterLogSumPolyFinite n (log (C.value y)) (i4OuterFactorPowers (i4ExactRealFactors y u))
      (k.value y) (e.value y) (s.value y) = F.value y := by
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
  have hS' := i4_exact_sum_sound (y := y) (f := fun (l, a) =>
      (i4ExactLogPolyOverPoleValue n a k e s).map (i4ExactWeight l))
    (g := fun (l, a) => (l : ℝ) *
      (i4OuterLogPolyOverPolePolynomial n (a.value y) (k.value y) (e.value y) (s.value y)).coeff 0)
    (fun (l, a) T hT => by
      obtain ⟨A, hA, hT⟩ := Option.map_eq_some_iff.mp hT
      dsimp only
      rw [← hT, i4_exact_weight_value, i4_exact_log_poly_over_pole_value_sound hy hs hA]) hS
  rw [← Option.some.inj h]
  simp only [i4OuterLogSumPolyFinite, i4OuterFactorPowers, i4ExactRealFactors, List.map_map,
    i4_exact_poly_over_pole_value_sound hy hs hR, I4ExactFiniteValue.value]
  exact congrArg (_ + ·) hS'

/-- Finite part of the complementary logarithm times an affine log over a pole. -/
def i4ExactLogTimesValue (C : I4ExactRational) (u : List (ℤ × I4ExactRational))
    (a k e s : I4ExactRational) : Option I4ExactFiniteValue := do
  let R ← i4ExactLogPoleValue a k e s
  let S ← i4ExactSum (fun (l, b) => (i4ExactLogProductPoleValue a b k e s).map
    (i4ExactWeight l)) u
  return .add (.mul (.logarithm C) R) S

theorem i4_exact_log_times_value_sound {y : ℝ} (hy : 0 < y)
    {C a k e s : I4ExactRational} {u : List (ℤ × I4ExactRational)}
    {F : I4ExactFiniteValue} (hs : s.value y = 1 ∨ s.value y = -1)
    (h : i4ExactLogTimesValue C u a k e s = some F) :
    i4OuterLogTimesFinite (log (C.value y)) (i4OuterFactorPowers (i4ExactRealFactors y u))
      (a.value y) (k.value y) (e.value y) (s.value y) = F.value y := by
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
  have hS' := i4_exact_sum_sound (y := y) (f := fun (l, b) =>
      (i4ExactLogProductPoleValue a b k e s).map (i4ExactWeight l))
    (g := fun (l, b) => (l : ℝ) *
      i4OuterLogProductPoleFinite (a.value y) (b.value y) (k.value y) (e.value y) (s.value y))
    (fun (l, b) T hT => by
      obtain ⟨A, hA, hT⟩ := Option.map_eq_some_iff.mp hT
      dsimp only
      rw [← hT, i4_exact_weight_value, i4_exact_log_product_pole_value_sound hy hA]) hS
  rw [← Option.some.inj h]
  simp only [i4OuterLogTimesFinite, i4OuterFactorPowers, i4ExactRealFactors, List.map_map,
    i4_exact_log_pole_value_sound hy hs hR, I4ExactFiniteValue.value]
  exact congrArg (_ + ·) hS'

end QED.ThreeLoopE

end
