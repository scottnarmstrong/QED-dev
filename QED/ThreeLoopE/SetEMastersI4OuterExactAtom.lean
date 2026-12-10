/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactAlphabet

/-!
# Set (e), master I₄: checked evaluation of P1 atoms

The polynomial and simple-pole weights combine with each of the
four atom types. Checked affine data establish the correspondence
with the real scalar finite parts.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- Finite part of a factored P1 dilogarithm with polynomial weight. -/
def i4ExactDilogPolyValue (n : Bool) (a : I4OuterArg) (e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let (A, u) := i4ExactArgData a
  let (C, v) := i4ExactCompData a
  let D ← i4ExactFactorDilogValue A u e s
  let S ← i4ExactSum (fun (l, k) => (i4ExactLogSumPolyValue n C v k e s).map
    (i4ExactWeight l)) u
  return .add (.mul (i4ExactPolyPrimValue n e) D) S

private theorem i4_exact_argument_finite_sound {y : ℝ} (hy : 0 < y)
    {a : I4OuterArg} {e s : I4ExactRational} {F : I4ExactFiniteValue}
    (h : i4ExactFactorDilogValue (i4ExactArgData a).1 (i4ExactArgData a).2 e s = some F) :
    i4OuterArgumentFinite a (y / (1 + 2 * y)) (e.value y) (s.value y) = F.value y := by
  have H := i4_exact_factor_dilog_value_sound hy h
  have hA := i4_exact_arg_data_sound hy a
  have h₁ : (i4ExactArgData a).1.value y = (i4OuterArgData a (y / (1 + 2 * y))).1 :=
    congrArg Prod.fst hA
  have h₂ : i4ExactRealFactors y (i4ExactArgData a).2 =
      (i4OuterArgData a (y / (1 + 2 * y))).2 := congrArg Prod.snd hA
  rw [h₁, h₂] at H
  exact H

theorem i4_exact_dilog_poly_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {a : I4OuterArg} {e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactDilogPolyValue n a e s = some F) :
    i4OuterDilogPolyFinite n a (y / (1 + 2 * y)) (e.value y) (s.value y) = F.value y := by
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
  let C := (i4ExactCompData a).1
  let v := (i4ExactCompData a).2
  have hS' := i4_exact_sum_sound (y := y) (f := fun (l, k) =>
      (i4ExactLogSumPolyValue n C v k e s).map (i4ExactWeight l))
    (g := fun q => (q.1 : ℝ) *
      i4OuterLogSumPolyFinite n (log (C.value y)) (i4OuterFactorPowers (i4ExactRealFactors y v))
        (q.2.value y) (e.value y) (s.value y))
    (fun (l, k) T hT => by
      obtain ⟨A, hA, hT⟩ := Option.map_eq_some_iff.mp hT
      dsimp only
      rw [← hT, i4_exact_weight_value, i4_exact_log_sum_poly_value_sound hy hs hA]) hS
  have hA := congrArg Prod.snd (i4_exact_arg_data_sound hy a)
  have hC := i4_exact_comp_data_sound hy a
  rw [← Option.some.inj h]
  simp only [i4OuterDilogPolyFinite, ← hA, ← congrArg Prod.snd hC, ← congrArg Prod.fst hC,
    i4_exact_argument_finite_sound hy hD, i4_exact_poly_prim_value_sound, I4ExactFiniteValue.value]
  simp only [i4OuterFactorPowers, i4ExactRealFactors, List.map_map]
  congr 1
  simp only [C, v, i4ExactArgData, i4OuterFactorPowers, i4ExactRealFactors, List.map_map,
    Function.comp_def] at hS' ⊢
  exact hS'

/-- Finite part of a factored P1 dilogarithm over a simple pole. -/
def i4ExactDilogPoleValue (a : I4OuterArg) (k e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let (A, u) := i4ExactArgData a
  let (C, v) := i4ExactCompData a
  let D ← i4ExactFactorDilogValue A u e s
  let L ← i4ExactEndpointLog k e
  let S ← i4ExactSum (fun (l, b) => (i4ExactLogTimesValue C v k b e s).map
    (i4ExactWeight l)) u
  return .add (.mul L D) S

theorem i4_exact_dilog_pole_value_sound {y : ℝ} (hy : 0 < y)
    {a : I4OuterArg} {k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactDilogPoleValue a k e s = some F) :
    i4OuterDilogPoleFinite a (y / (1 + 2 * y)) (k.value y) (e.value y) (s.value y) =
      F.value y := by
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
  let C := (i4ExactCompData a).1
  let v := (i4ExactCompData a).2
  have hS' := i4_exact_sum_sound (y := y) (f := fun (l, b) =>
      (i4ExactLogTimesValue C v k b e s).map (i4ExactWeight l))
    (g := fun q => (q.1 : ℝ) *
      i4OuterLogTimesFinite (log (C.value y)) (i4OuterFactorPowers (i4ExactRealFactors y v))
        (k.value y) (q.2.value y) (e.value y) (s.value y))
    (fun (l, b) T hT => by
      obtain ⟨A, hA, hT⟩ := Option.map_eq_some_iff.mp hT
      dsimp only
      rw [← hT, i4_exact_weight_value, i4_exact_log_times_value_sound hy hs hA]) hS
  have hA := congrArg Prod.snd (i4_exact_arg_data_sound hy a)
  have hC := i4_exact_comp_data_sound hy a
  rw [← Option.some.inj h]
  simp only [i4OuterDilogPoleFinite, ← hA, ← congrArg Prod.snd hC, ← congrArg Prod.fst hC,
    i4_exact_argument_finite_sound hy hD, i4_exact_endpoint_log_sound hy hL,
    I4ExactFiniteValue.value, i4OuterFactorPowers, i4ExactRealFactors, List.map_map]
  congr 1
  simp only [C, v, i4ExactArgData, i4OuterFactorPowers, i4ExactRealFactors, List.map_map,
    Function.comp_def] at hS' ⊢
  exact hS'

/-- Checked finite part of a weighted P1 atom. -/
def i4ExactAtomValue (w : I4OuterWeight) (a : I4OuterAtom) (e s : I4ExactRational) :
    Option I4ExactFiniteValue :=
  match w, a with
  | .poly n, .unit => some (i4ExactPolyPrimValue n e)
  | .poly n, .log r => i4ExactLogPolyValue n (i4ExactOuterRoot r) e
  | .poly n, .logProduct r q =>
    i4ExactLogProductPolyValue n (i4ExactOuterRoot r) (i4ExactOuterRoot q) e s
  | .poly n, .dilog a => i4ExactDilogPolyValue n a e s
  | .pole p, .unit => i4ExactEndpointLog (i4ExactOuterRoot p) e
  | .pole p, .log r => i4ExactLogPoleValue (i4ExactOuterRoot r) (i4ExactOuterRoot p) e s
  | .pole p, .logProduct r q =>
    i4ExactLogProductPoleValue (i4ExactOuterRoot r) (i4ExactOuterRoot q) (i4ExactOuterRoot p) e s
  | .pole p, .dilog a => i4ExactDilogPoleValue a (i4ExactOuterRoot p) e s

theorem i4_exact_atom_value_sound {y : ℝ} (hy : 0 < y)
    {w : I4OuterWeight} {a : I4OuterAtom} {e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactAtomValue w a e s = some F) :
    i4OuterAtomFinite w a (y / (1 + 2 * y)) (e.value y) (s.value y) = F.value y := by
  cases w <;> cases a
  all_goals simp only [i4ExactAtomValue] at h
  all_goals simp only [i4OuterAtomFinite, ← i4_exact_outer_root_value hy]
  · rw [← Option.some.inj h, i4_exact_poly_prim_value_sound]
  · exact i4_exact_log_poly_value_sound hy hs h
  · exact i4_exact_log_product_poly_value_sound hy hs h
  · exact i4_exact_dilog_poly_value_sound hy hs h
  · exact i4_exact_endpoint_log_sound hy h
  · exact i4_exact_log_pole_value_sound hy hs h
  · exact i4_exact_log_product_pole_value_sound hy h
  · exact i4_exact_dilog_pole_value_sound hy hs h

end QED.ThreeLoopE

end
