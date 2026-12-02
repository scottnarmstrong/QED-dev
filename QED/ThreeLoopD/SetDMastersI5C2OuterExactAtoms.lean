/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterExact
public import QED.ThreeLoopD.SetDMastersI5C2OuterArguments

/-!
# Rational word expansions for outer logarithms

The constant from each factor is recorded separately as one scalar
monomial. The varying terms use single letters with integer weights.
-/

public section

open Set Real

namespace QED.ThreeLoopD.I5C2OuterFactor

open I5C2Pole I5C2OuterTerm

/-- Scalar monomial in each factor's constant term, if present. -/
@[expose] def scalarAtom : I5C2OuterFactor → Option I5C2OuterScalar
  | .p => some .logP
  | .y | .n => some .logY
  | .oneAddP => some .logOneAddP
  | _ => none

/-- The factor logarithm constants kept as rational symbolic terms. -/
@[expose] def exactConstants : List (I5C2OuterFactor × ℤ) → List I5C2OuterTerm
  | [] => []
  | (f, e) :: u =>
    (match scalarAtom f with
      | none => []
      | some a => const (e : ℚ) [a]) ++ exactConstants u

/-- The weighted letters in the logarithmic derivative. -/
@[expose] def exactLetters : List (I5C2OuterFactor × ℤ) →
    List (ℚ × List I5C2OuterScalar × I5C2Pole)
  | [] => []
  | (f, e) :: u => (logLetters f).map (fun a => ((e : ℚ), [], a)) ++ exactLetters u

/-- The complete rational symbolic logarithm. -/
@[expose] def exactLog (u : List (I5C2OuterFactor × ℤ)) : List I5C2OuterTerm :=
  exactConstants u ++ (exactLetters u).map (fun p => (p.1, p.2.1, [p.2.2]))

private theorem eval_exactConstants (s v : ℝ) (u : List (I5C2OuterFactor × ℤ)) :
    eval s v (exactConstants u) = factorLogConstant s u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨f,e⟩
    rw [exactConstants, eval_append, ih]
    cases f <;>
      simp [scalarAtom, eval_const, factorLogConstant, logConstant, I5C2OuterScalar.value]
    all_goals rfl

theorem specialize_exactLetters (s : ℝ) (u : List (I5C2OuterFactor × ℤ)) :
    specializeLetters s (exactLetters u) = factorLogWeights u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨f,e⟩
    simp only [exactLetters, specializeLetters, List.map_append,
      factorLogWeights, List.map_map, Function.comp_def, coefficient, List.map_nil,
      List.prod_nil, mul_one, Rat.cast_intCast]
    rw [← ih]
    rfl

private theorem specialize_exactLog_singletons (s : ℝ)
    (K : List (ℚ × List I5C2OuterScalar × I5C2Pole)) :
    specialize s (K.map fun p => (p.1, p.2.1, [p.2.2])) =
      (specializeLetters s K).map (fun p => (p.1, [p.2])) := by
  simp only [specialize, specializeLetters, List.map_map, Function.comp_def, coefficient]

theorem eval_exactLog (s v : ℝ) (u : List (I5C2OuterFactor × ℤ)) :
    eval s v (exactLog u) = evalDeletions s
      ((factorLogConstant s u, []) :: (factorLogWeights u).map fun p => (p.1, [p.2])) v := by
  rw [exactLog, eval_append, eval_exactConstants, eval, specialize_exactLog_singletons,
    specialize_exactLetters]
  simp only [evalDeletions, List.map_cons, List.sum_cons, iterated_nil, mul_one]

theorem exactLog_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (u : List (I5C2OuterFactor × ℤ)) : eval s v (exactLog u) = (log (factorProduct s v u) : ℂ) :=
  (eval_exactLog s v u).trans (log_factorProduct hs hv u).symm

end QED.ThreeLoopD.I5C2OuterFactor
