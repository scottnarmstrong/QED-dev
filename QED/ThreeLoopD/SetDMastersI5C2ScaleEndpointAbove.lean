/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLAboveThree
public import QED.ThreeLoopD.SetDMastersI5C2OuterExact
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import QED.ThreeLoopD.SetDMastersI5C2Normalize
import QED.Polylog.HPLLowWeight

/-!
# Base asymptotics for coalescing upper-endpoint words

The upper-endpoint words beginning with the pole above one have
explicit radial HPL formulas. Terms with only zero letters are
logarithmic monomials at the radial base, and the other terms
vanish there.
-/

public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Rational multiple of a period monomial times an HPL at the squared scale. -/
abbrev AboveTerm := ℚ × List I5C2OuterScalar × List Letter

/-- Verified coalescing words in the deletion closure of the outer expression. -/
@[expose] def aboveData : List I5C2Pole → Option (List AboveTerm)
  | [.aboveOne] => some [(1, [], [.zero])]
  | [.aboveOne, .aboveOne] => some [(1, [], [.zero, .zero])]
  | [.aboveOne, .zero] => some [(1, [.zetaTwo], []), (1, [], [.one, .zero])]
  | [.aboveOne, .one] =>
    some [(1, [.zetaTwo], []), (1, [], [.zero, .zero]), (1, [], [.one, .zero])]
  | [.aboveOne, .aboveOne, .aboveOne] => some [(1, [], [.zero, .zero, .zero])]
  | [.aboveOne, .one, .aboveOne] =>
    some [(2, [.zetaThree], []), (1, [.zetaTwo], [.zero]), (1, [], [.zero, .zero, .zero]),
      (1, [], [.zero, .one, .zero])]
  | [.aboveOne, .aboveOne, .one] =>
    some [(-1, [.zetaThree], []), (1, [], [.zero, .zero, .zero]), (1, [], [.one, .zero, .zero])]
  | [.aboveOne, .one, .zero] =>
    some [(1, [.zetaThree], []), (1, [.zetaTwo], [.zero]), (1, [], [.zero, .one, .zero]),
      (1, [], [.one, .one, .zero]), (1, [.zetaTwo], [.one])]
  | [.aboveOne, .zero, .one] =>
    some [(-2, [.zetaThree], []), (-1, [.zetaTwo], [.zero]), (1, [], [.one, .zero, .zero]),
      (1, [], [.one, .one, .zero]), (1, [.zetaTwo], [.one])]
  | [.aboveOne, .one, .one] =>
    some [(1, [.zetaTwo], [.zero]), (1, [], [.zero, .zero, .zero]), (1, [], [.one, .zero, .zero]),
      (1, [], [.zero, .one, .zero]), (1, [], [.one, .one, .zero]), (1, [.zetaTwo], [.one])]
  | _ => none

private noncomputable def evalAbove (s : ℝ) (L : List AboveTerm) : ℂ :=
  (L.map fun p => (p.1 : ℂ) * (p.2.1.map (I5C2OuterScalar.value 0)).prod *
    i5HplSq p.2.2 s).sum

private theorem iterated_eq_evalAbove {s : ℝ} (hs : s ∈ Ioo 0 1) (w : List I5C2Pole)
    (L : List AboveTerm) (hL : aboveData w = some L) :
    iterated s w 1 = evalAbove s L := by
  fun_cases aboveData w
  all_goals simp only [aboveData, Option.some.injEq, reduceCtorEq] at hL
  all_goals subst L
  all_goals
    simp only [evalAbove, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, mul_one, add_zero, I5C2OuterScalar.value]
  all_goals first
    | rw [iterated_aboveOne_one hs]
    | rw [iterated_aboveOne_aboveOne_one hs]
    | rw [iterated_aboveOne_zero_one hs]
    | rw [iterated_aboveOne_fixedOne_one hs]
    | rw [iterated_aboveOne_aboveOne_aboveOne_one hs]
    | rw [iterated_aboveOne_one_aboveOne_one hs]
    | rw [iterated_aboveOne_aboveOne_fixedOne_one hs]
    | rw [iterated_aboveOne_one_zero_one hs]
    | rw [iterated_aboveOne_zero_fixedOne_one hs]
    | rw [iterated_aboveOne_one_one_one hs]
  all_goals norm_num [i5HplSq, hpl_nil, i5ZetaTwo, i5ZetaThree, i5HplSq110Reg]
  all_goals ring

private noncomputable def sqMonomial (w : List Letter) : Polynomial ℂ :=
  if AllZero w then monomial w.length (2 ^ w.length / (w.length.factorial : ℂ)) else 0

private theorem tendsto_i5Sq_radial_zero : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : ContinuousAt (fun s : ℝ => s ^ 2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sq_pos_of_pos hs

private theorem tendsto_i5HplSq_sub_monomial (w : List Letter) :
    Tendsto (fun s => i5HplSq w s - (sqMonomial w).eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hw : AllZero w
  · have he (s : ℝ) : i5HplSq w s = (sqMonomial w).eval (log s : ℂ) := by
      rw [i5HplSq, hpl_of_allZero hw, log_pow, sqMonomial, ite_eq_left hw, eval_monomial]
      push_cast
      rw [mul_pow]
      ring
    simp only [he, sub_self]
    exact tendsto_const_nhds
  · simp only [sqMonomial, ite_eq_right hw, eval_zero, sub_zero, i5HplSq]
    exact Filter.tendsto_ofReal_iff.2 ((tendsto_hpl_zero hw).comp tendsto_i5Sq_radial_zero)

private theorem sqMonomial_eval_zero (w : List Letter) :
    (sqMonomial w).eval 0 = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [sqMonomial, allZero_nil]
  | cons a w =>
    by_cases hw : AllZero (a :: w)
    · simp only [sqMonomial, ite_eq_left hw]
      simp
    · simp only [sqMonomial, ite_eq_right hw]
      simp

/-- The base expansion of a radial HPL at the squared scale. -/
theorem exists_polynomial_i5HplSq (w : List Letter) :
    ∃ P : Polynomial ℂ, P.eval 0 = (if w = [] then 1 else 0) ∧
      Tendsto (fun s => i5HplSq w s - P.eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  ⟨sqMonomial w, sqMonomial_eval_zero w, tendsto_i5HplSq_sub_monomial w⟩

/-- The constant terms in a sum of radial HPL monomials. -/
@[expose] def aboveConstantTerms (L : List AboveTerm) : List (ℚ × List I5C2OuterScalar) :=
  (L.filter (fun p => p.2.2.isEmpty)).map (fun p => (p.1, p.2.1))

private noncomputable def abovePolynomial (L : List AboveTerm) : Polynomial ℂ :=
  (L.map fun p => C ((p.1 : ℂ) * (p.2.1.map (I5C2OuterScalar.value 0)).prod) *
    sqMonomial p.2.2).sum

private theorem tendsto_evalAbove_sub_polynomial (L : List AboveTerm) :
    Tendsto (fun s => evalAbove s L - (abovePolynomial L).eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  induction L with
  | nil =>
    change Tendsto (fun s => (0 : ℂ) - (0 : Polynomial ℂ).eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0)
    simp
  | cons p L ih =>
    have h := (tendsto_i5HplSq_sub_monomial p.2.2).const_mul
      ((p.1 : ℂ) * (p.2.1.map (I5C2OuterScalar.value 0)).prod) |>.add ih
    rw [mul_zero, zero_add] at h
    apply h.congr'
    exact Filter.Eventually.of_forall fun s => by
      simp only [evalAbove, abovePolynomial, List.map_cons, List.sum_cons, eval_add, eval_mul,
        eval_C]
      ring

private theorem abovePolynomial_eval_zero (L : List AboveTerm) :
    (abovePolynomial L).eval 0 = i5C2EvalSum (fun m => (m.map (I5C2OuterScalar.value 0)).prod)
      (aboveConstantTerms L) := by
  induction L with
  | nil => simp [abovePolynomial, aboveConstantTerms, i5C2EvalSum]
  | cons p L ih =>
    simp only [abovePolynomial, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
      sqMonomial_eval_zero, ih, aboveConstantTerms] at *
    rcases p with ⟨c,m,w⟩
    cases w <;> simp [i5C2EvalSum]

/-- The logarithmic finite part of a coalescing upper-endpoint word. -/
theorem exists_polynomial_iterated_above {w : List I5C2Pole} {L : List AboveTerm}
    (hL : aboveData w = some L) :
    ∃ P : Polynomial ℂ,
      P.eval 0 = i5C2EvalSum (fun m => (m.map (I5C2OuterScalar.value 0)).prod)
        (aboveConstantTerms L) ∧
      Tendsto (fun s => iterated s w 1 - P.eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨abovePolynomial L, abovePolynomial_eval_zero L, ?_⟩
  apply (tendsto_evalAbove_sub_polynomial L).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [iterated_eq_evalAbove hs w L hL]

end QED.ThreeLoopD.I5C2Pole
