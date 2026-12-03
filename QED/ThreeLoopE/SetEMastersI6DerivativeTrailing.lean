/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
import QED.Polylog.HPLValues
import QED.Polylog.MZVHPL

/-!
# Removing trailing zero letters from the endpoint words

At the upper endpoint the zero-letter value vanishes. Shuffling that
letter into a word determines the term with one more trailing zero
from insertions before the trailing block.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter (zero one)

/-- Insert a zero immediately before each letter, in order. -/
@[expose] def i6InsertZero : List Letter → List (List Letter)
  | [] => []
  | a :: w => (zero :: a :: w) :: (i6InsertZero w).map (a :: ·)

private theorem i6_zero_shuffle_tail (w : List Letter) (n : ℕ) :
    shuffle [zero] (w ++ List.replicate n zero) =
      (i6InsertZero w).map (· ++ List.replicate n zero) ++
        List.replicate (n + 1) (w ++ List.replicate (n + 1) zero) := by
  induction w with
  | nil =>
    simp only [List.nil_append, i6InsertZero, List.map_nil]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, shuffle_cons_cons, shuffle_nil_left, ih, List.map_singleton,
        List.singleton_append, List.map_replicate]
      rfl
  | cons a w ih =>
    rw [List.cons_append, shuffle_cons_cons, shuffle_nil_left, ih, List.map_singleton,
      List.map_append, List.map_replicate]
    simp only [i6InsertZero, List.map_cons, List.map_map, List.cons_append,
      List.nil_append, Function.comp_def]

private theorem i6_insertZero_head {u w : List Letter} (hu : u ∈ i6InsertZero w)
    (hw : w.head? ≠ some one) : u.head? ≠ some one := by
  cases w with
  | nil => simp [i6InsertZero] at hu
  | cons a w =>
    simp only [i6InsertZero, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨v, _, rfl⟩
    · exact (by decide : some zero ≠ some one)
    · exact hw

private theorem i6_append_zeros_head {w : List Letter} (n : ℕ)
    (h : w.head? ≠ some one) : (w ++ List.replicate n zero).head? ≠ some one := by
  cases w with
  | nil =>
    cases n with
    | zero => exact (by decide : none ≠ some one)
    | succ n => exact (by decide : some zero ≠ some one)
  | cons a w => exact h

/-- Rational expansion for an endpoint word followed by a specified zero block. -/
@[expose] def i6TrailingExpand : ℕ → List Letter → List (ℚ × List Letter)
  | 0, w => [(1,w)]
  | n + 1, w => ((i6InsertZero w).flatMap (i6TrailingExpand n)).map
    fun p => (-p.1 / ((n : ℚ) + 1),p.2)

private theorem i6_hpl_trailing_expand (n : ℕ) (w : List Letter) (hw : w.head? ≠ some one) :
    ((i6TrailingExpand n w).map fun p => (p.1 : ℝ) * hpl p.2 1).sum =
      hpl (w ++ List.replicate n zero) 1 := by
  induction n generalizing w with
  | zero => simp [i6TrailingExpand]
  | succ n ih =>
    have h := hpl_one_mul_hpl_one (u := [zero]) (v := w ++ List.replicate n zero)
      (by decide) (i6_append_zeros_head _ hw)
    rw [hpl_zero_at_one, zero_mul, i6_zero_shuffle_tail, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
    have H (L : List (List Letter)) (hL : L ⊆ i6InsertZero w) :
        (((L.flatMap (i6TrailingExpand n)).map fun p => (p.1 : ℝ) * hpl p.2 1)).sum =
          (L.map fun u => hpl (u ++ List.replicate n zero) 1).sum := by
      induction L with
      | nil => rfl
      | cons a L ihL =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          ih a (i6_insertZero_head (hL List.mem_cons_self) hw)]
        rw [ihL (fun _ hx => hL (List.mem_cons_of_mem _ hx))]
    have hp : (↑n + 1 : ℝ) ≠ 0 := by positivity
    unfold i6TrailingExpand
    simp only [List.map_map, Function.comp_def, Rat.cast_div, Rat.cast_neg, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one]
    have e (p : ℚ × List Letter) :
        -(p.1 : ℝ) / (↑n + 1) * hpl p.2 1 =
          (-((n : ℝ) + 1)⁻¹) * ((p.1 : ℝ) * hpl p.2 1) := by ring
    simp only [e, List.sum_map_mul_left]
    rw [H _ (fun _ h => h)]
    simp only [List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_one] at h
    field_simp
    linarith only [h]

/-- Every endpoint word is split into its reverse zero prefix and the residual stem. -/
@[expose] def i6SplitTrailing : List Letter → ℕ × List Letter
  | w => ((w.reverse.takeWhile (· == zero)).length, (w.reverse.dropWhile (· == zero)).reverse)

private theorem i6_splitTrailing_spec (w : List Letter) :
    w = (i6SplitTrailing w).2 ++ List.replicate (i6SplitTrailing w).1 zero := by
  have H (u : List Letter) :
      u.takeWhile (· == zero) = List.replicate (u.takeWhile (· == zero)).length zero := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      by_cases ha : a = zero
      · subst a
        simpa only [List.takeWhile_cons, beq_self_eq_true, ite_true, List.length_cons,
          List.replicate_succ] using congrArg (zero :: ·) ih
      · simp [ha]
  have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· == zero))
    (l := w.reverse))
  rw [H, List.reverse_append, List.reverse_replicate, List.reverse_reverse] at h
  exact h.symm

/-- Remove the trailing zeros of an endpoint word. -/
@[expose] def i6TrailingWord (w : List Letter) : List (ℚ × List Letter) :=
  i6TrailingExpand (i6SplitTrailing w).1 (i6SplitTrailing w).2

theorem i6_hpl_trailing_word (w : List Letter) (hw : w.head? ≠ some one) :
    ((i6TrailingWord w).map fun p => (p.1 : ℝ) * hpl p.2 1).sum = hpl w 1 := by
  have h := i6_splitTrailing_spec w
  have H : (i6SplitTrailing w).2.head? ≠ some one := by
    have K (s t : List Letter) (hs : (s ++ t).head? ≠ some one) :
        s.head? ≠ some one := by
      cases s with
      | nil => simp
      | cons a s => exact hs
    exact K _ _ (by rwa [← h])
  unfold i6TrailingWord
  rw [i6_hpl_trailing_expand _ _ H, ← h]

end QED.ThreeLoopE
