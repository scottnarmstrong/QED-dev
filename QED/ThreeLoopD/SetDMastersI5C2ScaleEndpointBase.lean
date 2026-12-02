/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleEndpointAbove
import QED.ThreeLoopD.SetDMastersI5C2MPLEscapeOne
import QED.Polylog.HPLValues4
import QED.Polylog.HPLLowWeight

/-!
# Finite constants at the radial base

Escaping pole words have limit zero. A convergent head-zero word
without escaping letters collapses to a real HPL at one. The
coalescing words use the separately proved logarithmic asymptotics.
-/

public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Rational period monomials for the radial base constants. -/
abbrev ScaleBaseTerm := ℚ × List I5C2OuterScalar

/-- The endpoint values of the head-zero HPLs used by the outer words. -/
@[expose] def hplZeroEndpointData : List Letter → Option (List ScaleBaseTerm)
  | [.zero] | [.zero, .zero] | [.zero, .zero, .zero] | [.zero, .zero, .zero, .zero] =>
    some []
  | [.zero, .one] => some [(1, [.zetaTwo])]
  | [.zero, .zero, .one] => some [(1, [.zetaThree])]
  | [.zero, .one, .zero] => some [(-2, [.zetaThree])]
  | [.zero, .one, .one] => some [(1, [.zetaThree])]
  | [.zero, .zero, .zero, .one] => some [(2 / 5, [.zetaTwo, .zetaTwo])]
  | [.zero, .zero, .one, .zero] => some [(-6 / 5, [.zetaTwo, .zetaTwo])]
  | [.zero, .zero, .one, .one] => some [(1 / 10, [.zetaTwo, .zetaTwo])]
  | [.zero, .one, .zero, .zero] => some [(6 / 5, [.zetaTwo, .zetaTwo])]
  | [.zero, .one, .zero, .one] => some [(3 / 10, [.zetaTwo, .zetaTwo])]
  | [.zero, .one, .one, .zero] => some [(-1 / 2, [.zetaTwo, .zetaTwo])]
  | [.zero, .one, .one, .one] => some [(2 / 5, [.zetaTwo, .zetaTwo])]
  | _ => none

/-- Interpret the period monomials at the radial base. -/
@[expose] noncomputable def evalScaleBase (L : List ScaleBaseTerm) : ℂ :=
  i5C2EvalSum (fun m => (m.map (I5C2OuterScalar.value 0)).prod) L

private theorem hpl_eq_hplZeroEndpointData {w : List Letter} {L : List ScaleBaseTerm}
    (hL : hplZeroEndpointData w = some L) :
    (hpl w 1 : ℂ) = evalScaleBase L := by
  fun_cases hplZeroEndpointData w
  all_goals simp only [hplZeroEndpointData, Option.some.injEq, reduceCtorEq] at hL
  all_goals subst L
  all_goals first
    | rw [hpl_zero_one_at_one]
    | rw [hpl_zero_zero_one_at_one]
    | rw [hpl_zero_one_zero_at_one]
    | rw [hpl_zero_one_one_at_one]
    | rw [hpl_zero_zero_zero_one_at_one]
    | rw [hpl_zero_zero_one_zero_at_one]
    | rw [hpl_zero_zero_one_one_at_one]
    | rw [hpl_zero_one_zero_zero_at_one]
    | rw [hpl_zero_one_zero_one_at_one]
    | rw [hpl_zero_one_one_zero_at_one]
    | rw [hpl_zero_one_one_one_at_one]
    | rw [hpl_of_allZero (by decide)]
  all_goals norm_num [evalScaleBase, i5C2EvalSum, I5C2OuterScalar.value]
  all_goals ring

/-- Tests whether the pole escapes at the radial base. -/
@[expose] def escapesBool : I5C2Pole → Bool
  | .negInv | .negSubInv | .posImag | .negImag => true
  | _ => false

private theorem escapesBool_iff (a : I5C2Pole) : escapesBool a = true ↔ Escapes a := by
  cases a <;> simp [escapesBool, Escapes]

/-- Sign from orienting the collapsed word's fixed kernels. -/
@[expose] def collapseSignInt : List I5C2Pole → ℤ
  | [] => 1
  | a :: w => (if a = .one ∨ a = .aboveOne then -1 else 1) * collapseSignInt w

private theorem cast_collapseSignInt (w : List I5C2Pole) :
    ((collapseSignInt w : ℤ) : ℂ) = (w.map collapseSign).prod := by
  induction w with
  | nil => simp [collapseSignInt]
  | cons a w ih => cases a <;> simp [collapseSignInt, collapseSign, ih]

/-- Base constant terms of the convergent words used in the deletion expansion. -/
@[expose] def scaleEndpointBase : List I5C2Pole → Option (List ScaleBaseTerm)
  | [] => some [(1, [])]
  | a :: w => if (a :: w).any escapesBool then some [] else
    match a with
    | .aboveOne => (aboveData (a :: w)).map aboveConstantTerms
    | .zero =>
      (hplZeroEndpointData ((a :: w).map shadow)).map
        (fun L => L.map (fun p => ((collapseSignInt (a :: w) : ℚ) * p.1, p.2)))
    | _ => none

private theorem evalScaleBase_scaleInt (k : ℤ) (L : List ScaleBaseTerm) :
    evalScaleBase (L.map (fun p => ((k : ℚ) * p.1, p.2))) = (k : ℂ) * evalScaleBase L := by
  simp only [evalScaleBase, i5C2EvalSum, List.map_map, Function.comp_def,
    Rat.cast_mul, Rat.cast_intCast, mul_assoc]
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- The radial logarithmic finite part for each admitted convergent outer word. -/
theorem exists_polynomial_iterated_scaleBase {w : List I5C2Pole} {L : List ScaleBaseTerm}
    (hc : ∀ u, w ≠ .one :: u) (hL : scaleEndpointBase w = some L) :
    ∃ P : Polynomial ℂ, P.eval 0 = evalScaleBase L ∧
      Tendsto (fun s => iterated s w 1 - P.eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil =>
    simp only [scaleEndpointBase, Option.some.injEq] at hL
    subst L
    refine ⟨C 1, ?_, ?_⟩
    · simp [evalScaleBase, i5C2EvalSum]
    · simp [iterated_nil]
  | cons a w =>
    by_cases he : (a :: w).any escapesBool
    · simp only [scaleEndpointBase, he, ite_true, Option.some.injEq] at hL
      subst L
      have hh := List.any_eq_true.mp he
      obtain ⟨b, hb, hB⟩ := hh
      have ht := tendsto_iterated_one_of_escaping (a :: w) hc ⟨b, hb, (escapesBool_iff b).1 hB⟩
      exact ⟨0, by simp [evalScaleBase, i5C2EvalSum], by simpa only [eval_zero, sub_zero] using ht⟩
    · simp only [scaleEndpointBase, he, Bool.false_eq_true, ite_false] at hL
      have hn : ∀ b ∈ a :: w, ¬ Escapes b := by
        intro b hb h
        exact he (List.any_eq_true.mpr ⟨b, hb, (escapesBool_iff b).2 h⟩)
      cases a with
      | zero =>
        cases hD : hplZeroEndpointData ((.zero :: w).map shadow) with
        | none =>
          simp only [hD, Option.map_none, reduceCtorEq] at hL
        | some M =>
          simp only [hD, Option.map_some, Option.some.injEq] at hL
          subst L
          have ht := tendsto_iterated_param_zero hn (x := 1) ⟨zero_lt_one, le_rfl⟩
            (by intro _ u; simp)
          have heval :
              collapsedHPL (.zero :: w) 1 =
                evalScaleBase (M.map fun p => ((collapseSignInt (.zero :: w) : ℚ) * p.1, p.2)) := by
            rw [collapsedHPL, hpl_eq_hplZeroEndpointData hD, evalScaleBase_scaleInt,
              cast_collapseSignInt]
          refine ⟨C (collapsedHPL (.zero :: w) 1), eval_C.trans heval, ?_⟩
          simpa only [eval_C, sub_self] using ht.sub_const (collapsedHPL (.zero :: w) 1)
      | aboveOne =>
        cases hD : aboveData (.aboveOne :: w) with
        | none =>
          simp only [hD, Option.map_none, reduceCtorEq] at hL
        | some M =>
          simp only [hD, Option.map_some, Option.some.injEq] at hL
          subst L
          exact exists_polynomial_iterated_above hD
      | one | negInv | negSubInv | posImag | negImag =>
        simp at hL

end QED.ThreeLoopD.I5C2Pole
