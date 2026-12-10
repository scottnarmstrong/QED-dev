/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Resolve
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1TreeData

/-!
# Set (e), master I₄: indexed evaluation of P1 factors

The indexed checks certify the same elementary and
polylogarithmic factors on each selected rational argument.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- Check the factorization recorded for a positive logarithm argument. -/
def i4ExactP1LogTagCheck (p : I4ExactRational × List (ℕ × ℤ)) : Bool :=
  let q := i4ExactLogFactorProduct p.2
  p.1.denominatorTest && q.denominatorTest && p.1.equalTest q &&
    p.2.all fun s => decide (s.1 < 4)

private theorem fast_log_tags : i4ExactP1LogTree.entries.all i4ExactP1LogTagCheck = true := by
  decide +kernel

/-- Indexed lookup of the logarithm factors. -/
def i4ExactP1FastLog (r : I4ExactRational) : Option (List I4ExactMonomial) :=
  if r.zeroTest then some [] else
    (i4ExactP1LogTree.lookup (if r.negativeTest then r.neg else r)).map i4ExactLogFactorMonomials

private theorem i4_exact_p1_fast_log_sound {y : ℝ} (hy : 0 < y)
    {r : I4ExactRational} {P : List I4ExactMonomial} (h : i4ExactP1FastLog r = some P) :
    log (r.value y) = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  unfold i4ExactP1FastLog at h
  by_cases hz : r.zeroTest = true
  · rw [ite_eq_left hz] at h
    rw [← Option.some.inj h, i4_exact_rational_value_zero _ _ hz, log_zero]
    rfl
  · rw [ite_eq_right hz] at h
    obtain ⟨u, hu, hP⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q, hq, hv⟩ := i4_exact_search_tree_lookup_sound hy hu
    have H := List.all_eq_true.mp fast_log_tags _ hq
    have hs : log ((if r.negativeTest then r.neg else r).value y) = log (r.value y) := by
      split
      · rw [i4_exact_rational_value_neg, log_neg_eq_log]
      · rfl
    simp only [i4ExactP1LogTagCheck, Bool.and_eq_true] at H
    rw [← hP, ← hs, hv, i4_exact_rational_value_eq hy H.1.1.1 H.1.1.2 H.1.2]
    apply i4_exact_log_factor_monomials_sound hy
    intro s hs
    have hs' := decide_eq_true_eq.mp (List.all_eq_true.mp H.2 _ hs)
    exact ite_eq_left hs'

/-- Check a candidate polylogarithm index against its defining list. -/
def i4ExactP1PolylogTagCheck (u : List I4ExactRational) (k hi : ℕ)
    (p : I4ExactRational × ℕ) : Bool :=
  (decide (k ≤ p.2 ∧ p.2 < hi)) &&
    match u[p.2 - k]? with
    | none => false
    | some q => p.1.denominatorTest && q.denominatorTest && p.1.equalTest q

private theorem fast_dilog_tags :
    i4ExactP1DilogTree.entries.all (i4ExactP1PolylogTagCheck i4ExactP1DilogArgs 6 100) = true := by
  decide +kernel

private theorem fast_trilog_tags :
    i4ExactP1TrilogTree.entries.all
      (i4ExactP1PolylogTagCheck i4ExactP1TrilogArgs 100
        (100 + i4ExactP1TrilogArgs.length)) = true := by
  decide +kernel

private theorem fast_polylog_tag_value {y : ℝ} (hy : 0 < y) {u : List I4ExactRational}
    {k hi i : ℕ} {r : I4ExactRational} (h : i4ExactP1PolylogTagCheck u k hi (r, i) = true) :
    (k ≤ i ∧ i < hi) ∧ ∃ q, u[i - k]? = some q ∧ r.value y = q.value y := by
  simp only [i4ExactP1PolylogTagCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  generalize he : u[i - k]? = a at h
  cases a with
  | none => simp at h
  | some q =>
    simp only [Bool.and_eq_true] at h
    exact ⟨q, rfl, i4_exact_rational_value_eq hy h.2.1.1 h.2.1.2 h.2.2⟩

/-- Indexed lookup with a separate short list of special values. -/
def i4ExactP1FastPolylog (s : List (I4ExactRational × ℚ)) (tree : I4ExactSearchTree ℕ)
    (c : ℕ) (r : I4ExactRational) : Option (List I4ExactMonomial) :=
  match i4ExactLookup r s with
  | some q => some [(.constant q, [c])]
  | none => (tree.lookup r).map fun i => [(.constant 1, [i])]

/-- Resolve primitive P1 factors using the indexed candidates. -/
def i4ExactP1FastResolve : I4ExactFiniteValue → Option (List I4ExactMonomial)
  | .logarithm r => i4ExactP1FastLog r
  | .dilogarithm r => i4ExactP1FastPolylog i4ExactP1DilogSpecial i4ExactP1DilogTree 4 r
  | .trilogarithm r => i4ExactP1FastPolylog i4ExactP1TrilogSpecial i4ExactP1TrilogTree 5 r
  | A => i4ExactP1Resolve A

private theorem i4_exact_p1_fast_dilog_sound {y : ℝ} (hy : 0 < y)
    {r : I4ExactRational} {P : List I4ExactMonomial}
    (h : i4ExactP1FastPolylog i4ExactP1DilogSpecial i4ExactP1DilogTree 4 r = some P) :
    i4RealDilog (r.value y) = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  unfold i4ExactP1FastPolylog at h
  split at h
  next c hc =>
    change (I4ExactFiniteValue.dilogarithm r).value y = _
    apply i4_exact_p1_resolve_sound hy
    simp only [i4ExactP1Resolve, i4ExactP1PolylogResolve, hc]
    exact h
  next =>
    obtain ⟨i, hi, hP⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q, hq, hV⟩ := i4_exact_search_tree_lookup_sound hy hi
    obtain ⟨⟨hL, hR⟩, t, ht, htV⟩ := fast_polylog_tag_value hy
      (List.all_eq_true.mp fast_dilog_tags _ hq)
    rw [← hP, hV, htV]
    simp only [i4ExactMonomialValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, mul_one, add_zero, i4_exact_rational_value_constant,
      Rat.cast_one, one_mul, i4ExactP1Factor, ite_eq_right (by omega : ¬ i < 4),
      ite_eq_right (by omega : i ≠ 4), ite_eq_right (by omega : i ≠ 5), ite_eq_left hR,
      ht, Option.map_some, Option.getD_some]

private theorem i4_exact_p1_fast_trilog_sound {y : ℝ} (hy : 0 < y)
    {r : I4ExactRational} {P : List I4ExactMonomial}
    (h : i4ExactP1FastPolylog i4ExactP1TrilogSpecial i4ExactP1TrilogTree 5 r = some P) :
    i4Trilog (r.value y) = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  unfold i4ExactP1FastPolylog at h
  split at h
  next c hc =>
    change (I4ExactFiniteValue.trilogarithm r).value y = _
    apply i4_exact_p1_resolve_sound hy
    simp only [i4ExactP1Resolve, i4ExactP1PolylogResolve, hc]
    exact h
  next =>
    obtain ⟨i, hi, hP⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q, hq, hV⟩ := i4_exact_search_tree_lookup_sound hy hi
    obtain ⟨⟨hL, _⟩, t, ht, htV⟩ := fast_polylog_tag_value hy
      (List.all_eq_true.mp fast_trilog_tags _ hq)
    rw [← hP, hV, htV]
    simp only [i4ExactMonomialValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, mul_one, add_zero, i4_exact_rational_value_constant,
      Rat.cast_one, one_mul, i4ExactP1Factor, ite_eq_right (by omega : ¬ i < 4),
      ite_eq_right (by omega : i ≠ 4), ite_eq_right (by omega : i ≠ 5),
      ite_eq_right (by omega : ¬ i < 100), ht, Option.map_some, Option.getD_some]

theorem i4_exact_p1_fast_resolve_sound {y : ℝ} (hy : 0 < y) (A : I4ExactFiniteValue)
    (P : List I4ExactMonomial) (h : i4ExactP1FastResolve A = some P) :
    A.value y = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  cases A
  case logarithm => exact i4_exact_p1_fast_log_sound hy h
  case dilogarithm => exact i4_exact_p1_fast_dilog_sound hy h
  case trilogarithm => exact i4_exact_p1_fast_trilog_sound hy h
  all_goals exact i4_exact_p1_resolve_sound hy _ _ h

end QED.ThreeLoopE

end
