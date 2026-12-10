/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactLogBasis
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Data
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues
import Mathlib.Data.List.Enum

/-!
# Set (e), master I₄: interpretation of the endpoint factors

The logarithms reduce to the four positive polynomial factors.
Special dilogarithm and trilogarithm values are expressed in
terms of π² and ζ(3). All other polylogarithms are indexed by
their checked rational arguments.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- Values of the indexed factors in the P1 scalar expression. -/
noncomputable def i4ExactP1Factor (y : ℝ) (i : ℕ) : ℝ :=
  if i < 4 then log ((i4ExactLogBasis i).value y)
  else if i = 4 then π ^ 2
  else if i = 5 then zeta3
  else if i < 100 then
    ((i4ExactP1DilogArgs[i - 6]?).map (fun r => i4RealDilog (r.value y))).getD 0
  else ((i4ExactP1TrilogArgs[i - 100]?).map (fun r => i4Trilog (r.value y))).getD 0

/-- Explicit dilogarithm values, as multiples of π². -/
def i4ExactP1DilogSpecial : List (I4ExactRational × ℚ) :=
  [(.constant (-1), -1 / 12), (.constant 0, 0), (.constant 1, 1 / 6)]

/-- Explicit trilogarithm values, as multiples of ζ(3). -/
def i4ExactP1TrilogSpecial : List (I4ExactRational × ℚ) :=
  [(.constant (-1), -3 / 4), (.constant 0, 0), (.constant 1, 1)]

/-- Resolve a polylogarithm to either a special value or an indexed factor. -/
def i4ExactP1PolylogResolve (special : List (I4ExactRational × ℚ))
    (args : List I4ExactRational) (constId startId : ℕ) (r : I4ExactRational) :
    Option (List I4ExactMonomial) :=
  match i4ExactLookup r special with
  | some c => some [(.constant c, [constId])]
  | none => (i4ExactLookup r (args.zipIdx startId)).map fun i => [(.constant 1, [i])]

/-- Resolve the transcendental factors in the P1 finite expression. -/
def i4ExactP1Resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)
  | .piSquared => some [(.constant 1, [4])]
  | .zetaThree => some [(.constant 1, [5])]
  | .logarithm r => i4ExactLogResolve i4ExactP1LogTable r
  | .dilogarithm r => i4ExactP1PolylogResolve i4ExactP1DilogSpecial i4ExactP1DilogArgs 4 6 r
  | .trilogarithm r => i4ExactP1PolylogResolve i4ExactP1TrilogSpecial i4ExactP1TrilogArgs 5 100 r
  | _ => none

private theorem i4_exact_p1_singleton (q : ℚ) (y : ℝ) (i : ℕ) :
    i4ExactMonomialValue y (i4ExactP1Factor y) [(.constant q, [i])] =
      (q : ℝ) * i4ExactP1Factor y i := by
  simp [i4ExactMonomialValue, i4_exact_rational_value_constant]

private theorem i4_exact_p1_dilog_special_value (y : ℝ) {r : I4ExactRational} {c : ℚ}
    (h : (r, c) ∈ i4ExactP1DilogSpecial) : i4RealDilog (r.value y) = (c : ℝ) * π ^ 2 := by
  simp only [i4ExactP1DilogSpecial, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [i4_exact_rational_value_constant, i4_outer_real_dilog_at_zero,
      i4_outer_real_dilog_at_one, i4_outer_real_dilog_at_neg_one] <;> ring

private theorem i4_exact_p1_trilog_special_value (y : ℝ) {r : I4ExactRational} {c : ℚ}
    (h : (r, c) ∈ i4ExactP1TrilogSpecial) : i4Trilog (r.value y) = (c : ℝ) * zeta3 := by
  simp only [i4ExactP1TrilogSpecial, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [i4_exact_rational_value_constant, i4Trilog_zero, i4_outer_trilog_at_one,
      i4_outer_trilog_at_neg_one]

private theorem i4_exact_p1_dilog_factor (y : ℝ) {r : I4ExactRational} {i : ℕ}
    (h : (r, i) ∈ i4ExactP1DilogArgs.zipIdx 6) : i4ExactP1Factor y i = i4RealDilog (r.value y) := by
  obtain ⟨h₁, h₂⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp h
  have hc : i4ExactP1DilogArgs.length + 6 ≤ 100 := by decide
  have hi : i < 100 := (List.snd_lt_add_of_mem_zipIdx h).trans_le hc
  simp only [i4ExactP1Factor, ite_eq_right (by omega : ¬ i < 4),
    ite_eq_right (by omega : i ≠ 4), ite_eq_right (by omega : i ≠ 5), ite_eq_left hi,
    h₂, Option.map_some, Option.getD_some]

private theorem i4_exact_p1_trilog_factor (y : ℝ) {r : I4ExactRational} {i : ℕ}
    (h : (r, i) ∈ i4ExactP1TrilogArgs.zipIdx 100) : i4ExactP1Factor y i = i4Trilog (r.value y) := by
  obtain ⟨h₁, h₂⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp h
  simp only [i4ExactP1Factor, ite_eq_right (by omega : ¬ i < 4),
    ite_eq_right (by omega : i ≠ 4), ite_eq_right (by omega : i ≠ 5),
    ite_eq_right (by omega : ¬ i < 100), h₂, Option.map_some, Option.getD_some]

private theorem i4_exact_p1_polylog_resolve_sound {y : ℝ} (hy : 0 < y)
    {special : List (I4ExactRational × ℚ)} {args : List I4ExactRational}
    {constId startId : ℕ} (f : ℝ → ℝ)
    (hSpecial : ∀ r q, (r, q) ∈ special →
      f (r.value y) = (q : ℝ) * i4ExactP1Factor y constId)
    (hArg : ∀ r i, (r, i) ∈ args.zipIdx startId → i4ExactP1Factor y i = f (r.value y))
    {r : I4ExactRational} {P : List I4ExactMonomial}
    (h : i4ExactP1PolylogResolve special args constId startId r = some P) :
    f (r.value y) = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  unfold i4ExactP1PolylogResolve at h
  split at h
  next c hc =>
    obtain ⟨a, ha, he⟩ := i4_exact_lookup_sound hy hc
    rw [← Option.some.inj h, i4_exact_p1_singleton, he]
    exact hSpecial a c ha
  next =>
    obtain ⟨i, hi, hP⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, ha, he⟩ := i4_exact_lookup_sound hy hi
    rw [← hP, i4_exact_p1_singleton, Rat.cast_one, one_mul, he, hArg a i ha]

private theorem i4_exact_p1_log_tags :
    (i4ExactP1LogTable.all fun p => p.2.all fun q => decide (q.1 < 4)) = true := by
  decide +kernel

theorem i4_exact_p1_resolve_sound {y : ℝ} (hy : 0 < y) (A : I4ExactFiniteValue)
    (P : List I4ExactMonomial) (h : i4ExactP1Resolve A = some P) :
    A.value y = i4ExactMonomialValue y (i4ExactP1Factor y) P := by
  cases A
  case rational | add | sub | mul | pow => contradiction
  case piSquared =>
    rw [← Option.some.inj h, i4_exact_p1_singleton, Rat.cast_one, one_mul]
    norm_num [i4ExactP1Factor, I4ExactFiniteValue.value]
  case zetaThree =>
    rw [← Option.some.inj h, i4_exact_p1_singleton, Rat.cast_one, one_mul]
    norm_num [i4ExactP1Factor, I4ExactFiniteValue.value]
  case logarithm r =>
    change log (r.value y) = _
    apply i4_exact_log_resolve_sound hy _ h
    rintro u ⟨q, hq⟩ p hp
    have H := List.all_eq_true.mp (List.all_eq_true.mp i4_exact_p1_log_tags _ hq) _ hp
    rw [decide_eq_true_eq] at H
    exact ite_eq_left H
  case dilogarithm r =>
    apply i4_exact_p1_polylog_resolve_sound hy i4RealDilog _ _ h
    · intro a c hc
      simpa only [i4ExactP1Factor, show ¬ (4 : ℕ) < 4 by decide, ite_false, ite_true]
        using i4_exact_p1_dilog_special_value y hc
    · exact fun a i hi => i4_exact_p1_dilog_factor y hi
  case trilogarithm r =>
    apply i4_exact_p1_polylog_resolve_sound hy i4Trilog _ _ h
    · intro a c hc
      simpa only [i4ExactP1Factor, show ¬ (5 : ℕ) < 4 by decide, show (5 : ℕ) ≠ 4 by decide,
        ite_false, ite_true] using i4_exact_p1_trilog_special_value y hc
    · exact fun a i hi => i4_exact_p1_trilog_factor y hi

end QED.ThreeLoopE

end
