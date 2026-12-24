/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRayVal
import Mathlib.Analysis.Polynomial.Basic

/-!
# Regularized words at infinity with the letters `0, 1, 1/2, 2`

A word in the letters `0, 1, 2` is a word in `0, 1/2, 1` with all letters doubled. The
regularization at infinity, and at `0` for zeros at the end of the word, gives powers of `log 2`.

* `mwordInf_scale`: the value at infinity of a word with all letters multiplied by `l`.
* `i1InfKL`, `i1InfKL_eq`: the value of a word in the letters `i1Lam`, that is `0, 1, 1/2, 2` for
  the numbers `0, 1, 2, 3`, if it does not contain both `1/2` and `2`, by kernel computation.
-/

@[expose] public section

open Real Set Filter Topology Polynomial
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- The limit in `S2Eq` is unique. -/
theorem S2Eq.unique {g f₁ f₂ : ℝ → ℝ} (h₁ : S2Eq g f₁) (h₂ : S2Eq g f₂) (Y : ℝ) :
    f₁ Y = f₂ Y := by
  have h := h₂.tendsto.sub h₁.tendsto
  obtain ⟨P, hP, -⟩ := h₁
  obtain ⟨Q, hQ, -⟩ := h₂
  have h0 : Tendsto (fun Y => (P - Q).eval Y) atTop (𝓝 0) := by
    rw [sub_zero] at h
    refine h.congr fun Y => ?_
    rw [eval_sub, hP, hQ]
    ring
  have := (P - Q).tendsto_nhds_iff.1 h0
  rw [leadingCoeff_eq_zero, sub_eq_zero] at this
  rw [← hP, ← hQ, this.1]

/-- **Scaling at infinity**: powers of `log l` from the zeros at the end and from the regularization
at infinity. -/
theorem mwordInf_scale {l : ℝ} (hl : 0 < l) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (w : List ℕ) :
    mwordInf (w.map fun i => l * r i) =
      mwordConv (fun u => (mwordAsym (u.map r)).eval (-log l)) (fun v => h6Pow (log l) (v.map r))
        w := by
  have r0 (b : ℝ) : ReparNear (fun Y => log (exp (Y + b))) (C 1 * X + C b) :=
    ⟨1, 0, one_pos, le_rfl, fun Y _ => by simp⟩
  have hw : ∀ s ∈ w.map r, 0 ≤ s := List.forall_mem_map.2 fun i _ => hr i
  have h1 := s2Eq_word_top one_pos (fun Y => exp_pos (Y + 0)) (r0 0)
    (v := w.map fun i => l * r i) (List.forall_mem_map.2 fun i _ => mul_nonneg hl.le (hr i))
  have h2 : S2Eq (fun Y => mword (w.map fun i => l * r i) (exp (Y + 0))) fun Y =>
      mwordConv (fun u => (mwordAsym (u.map r)).eval (1 * Y + -log l))
        (fun v => h6Pow (log l) (v.map r)) w := by
    refine (S2Eq.conv (w := w) (F := fun Y u => mword (u.map r) (exp (Y + -log l)))
      (F' := fun Y u => (mwordAsym (u.map r)).eval (1 * Y + -log l))
      (G := fun _ v => h6Pow (log l) (v.map r)) (G' := fun _ v => h6Pow (log l) (v.map r))
      (fun u => s2Eq_word_top one_pos (fun Y => exp_pos _) (r0 _)
        (List.forall_mem_map.2 fun i _ => hr i)) fun v => S2Eq.const _).congr
          (fun Y _ => ?_) fun _ => rfl
    have h3 := h6_scale hl hw (exp_pos (Y + -log l))
    rw [mwordConv_map, List.map_map] at h3
    rw [← h3, add_zero, exp_add, exp_neg, exp_log hl]
    congr 1
    field_simp
  have := h1.unique h2 0
  simpa [mwordInf, coeff_zero_eq_eval_zero] using this

/-- The letters `0, 1, 1/2, 2`. -/
noncomputable def i1Lam : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / 2
  | _ => 2

/-- The halves of the letters `0, 1, 2`, in the numbering of `i1WB2GGt`. -/
def i1LamHalf : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

theorem i1LamHalf_eq {k : ℕ} (hk : k ≠ 2) : i1Lam k = 2 * i1WB2GGt (i1LamHalf k) := by
  match k with
  | 0 | 1 | _ + 3 => simp [i1Lam, i1LamHalf, i1WB2GGt]
  | 2 => exact absurd rfl hk

/-- The terms of a word in the letters `0, 1, 2`: coefficient, power of `log 2`, word. -/
def i1InfTwo (w : List ℕ) : List (ℚ × ℕ × List ℕ) :=
  (splits w).flatMap fun p => if p.2.all fun i => i1LamHalf i == 0 then
    (splits p.1).map fun q => (1 / p.2.length.factorial * ((-1) ^ q.1.length /
      q.1.length.factorial), p.2.length + q.1.length, q.2.map i1LamHalf) else []

theorem i1InfTwo_eq {w : List ℕ} (hw : ∀ k ∈ w, k ≠ 2) : mwordInf (w.map i1Lam) =
    ((i1InfTwo w).map fun r => (r.1 : ℝ) *
      (log 2 ^ r.2.1 * mwordInf (r.2.2.map i1WB2GGt))).sum := by
  have e : w.map i1Lam = w.map fun k => 2 * i1WB2GGt (i1LamHalf k) :=
    List.map_congr_left fun k hk => i1LamHalf_eq (hw k hk)
  have h0 (k : ℕ) : 0 ≤ i1WB2GGt (i1LamHalf k) := by unfold i1WB2GGt; split <;> norm_num
  rw [e, mwordInf_scale two_pos h0, mwordConv_splits, i1InfTwo, ray_flatMap]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h1 := h6Pow_letters i1LamHalf 1 (log 2) p.2
  rw [Rat.cast_one, one_mul] at h1
  rw [h1]
  split_ifs
  · rw [mwordAsym_eval_conv, mwordConv_map, mwordConv_splits, ← List.sum_map_mul_right,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    simp only [Function.comp_def, List.length_map, List.map_map]
    rw [neg_pow]
    push_cast
    ring
  · simp

/-- The trie of the terms. -/
def i1InfTwoTrie (w : List ℕ) : WTrie :=
  WTrie.sum (fun r => WTrie.single r.1 (.d0 :: (.replicate r.2.1 .d3 ++ r.2.2.map rayDig)))
    (i1InfTwo w)

/-- The value of a word at infinity in the letters `i1Lam`, if it does not contain both `1/2` and
`2` and the necessary values are in the table. -/
def i1InfKL (w : List ℕ) : Option HplCertK :=
  if w.all fun k => decide (k < 3) then i1InfK w
  else if w.all fun k => decide (k ≠ 2) then trieVal (i1InfTwoTrie w) rayTailK else none

/-- **The value of a word at infinity**, letters `0, 1, 1/2, 2`. -/
theorem i1InfKL_eq {w : List ℕ} {V : HplCertK} (h : i1InfKL w = some V) :
    mwordInf (w.map i1Lam) = V.val := by
  unfold i1InfKL at h
  split_ifs at h with h1 h2
  · rw [← i1InfK_gt h]
    refine congrArg mwordInf (List.map_congr_left fun k hk => ?_)
    have : k < 3 := by simpa using List.all_eq_true.1 h1 k hk
    match k with
    | 0 | 1 | 2 => rfl
  · rw [← trieVal_sound _ rayTailK_sound h, i1InfTwo_eq fun k hk => by
      simpa using List.all_eq_true.1 h2 k hk]
    simp only [i1InfTwoTrie, WTrie.eval_sum, WTrie.eval_single, rayTail, rayInf_word]
    simp [i1CorrKap, i1WB2Const]

/-- All words of length `n` in the letters `0, 1, 2`. -/
def i1InfTwoWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (i1InfTwoWords n).flatMap fun w => [0 :: w, 1 :: w, 3 :: w]

/-- The value is known for all words of length at most `4` in the letters `0, 1, 2`. -/
theorem i1InfKL_isSome :
    ((List.range 5).all fun n => (i1InfTwoWords n).all fun w => (i1InfKL w).isSome) = true := by
  decide +kernel

end QED.ThreeLoopE

end
