/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1CorrTab

/-!
# Regularized words at infinity with the letters `0, 1, 1/2`

With `u = t / (1 + t)` a word at infinity in the letters `0, 1, 1/2` is a combination of regularized
words at `1` in the letters `0, 1, -1`, whose values are in the table `hplCertTable`, up to
length `5`. The kernel computes the value as an element of `HplCertK`.

## Main results

* `QED.ThreeLoopE.i1InfK`, `QED.ThreeLoopE.i1InfK_gt`, `QED.ThreeLoopE.i1InfK_lt`: the value of one
  word, for the letters `i1WB2GGt` and `i1WB2GLt`.
* `QED.ThreeLoopE.i1InfSum_eq`: the value of a sum of rational multiples of constants and words.
-/

@[expose] public section

open Real Set Filter Topology
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- The regularized word at infinity in convergent words at `1`. -/
theorem i1Inf_eq (w : List ℕ) : mwordInf (w.map i1WB2GGt) =
    ((wordImage i1CorrImage w).map fun s => (s.1 : ℝ) * hpl4Eval (hpl4Conv s.2) 1).sum := by
  have h0 : ∀ r ∈ w.map i1WB2GGt, 0 ≤ r := List.forall_mem_map.2 fun k _ => by
    unfold i1WB2GGt; split <;> norm_num
  have h := mwordReg_sum (l := atTop) (wordImage i1CorrImage w)
    (F := fun s g => (s.1 : ℝ) * hpl4 s.2 (gy g)) (A := fun s => (s.1 : ℝ) * hpl4Reg s.2)
    fun s _ => (hpl4Reg_spec s.2).const_mul _
  simp only [hpl4Reg_eq_hpl4Conv] at h
  refine (mword_reg_atTop h0).unique_atTop (h.congr ?_)
  filter_upwards [eventually_gt_atTop 0] with g hg
  rw [← i1CorrKer_word, mwordK_eq_wordImage i1CorrKer_good i1CorrKer_image w hg, hpl4Eval]

/-- A term of a sum: coefficient, constant, word. -/
abbrev I1InfTerm := ℚ × Dig × List ℕ

/-- The trie of a sum of words at infinity. -/
def i1InfTrie (T : List I1InfTerm) : WTrie :=
  WTrie.sum (fun r : I1InfTerm => WTrie.sum (fun s => WTrie.sum (fun t =>
    WTrie.single (r.1 * (s.1 : ℚ) * (t.1 : ℚ)) (r.2.1 :: codeWord t.2)) (hpl4Conv s.2))
    (wordImage i1CorrImage r.2.2)) T

/-- The value of a sum of words at infinity. -/
noncomputable def i1InfSum (T : List I1InfTerm) : ℝ :=
  (T.map fun r => (r.1 : ℝ) * i1CorrKap r.2.1 * mwordInf (r.2.2.map i1WB2GGt)).sum

theorem eval_i1InfTrie (T : List I1InfTerm) :
    (i1InfTrie T).eval (codeFun i1CorrKap) = i1InfSum T := by
  simp only [i1InfTrie, WTrie.eval_sum, WTrie.eval_single, codeFun, map_codeWord]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [i1Inf_eq, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [hpl4Eval, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

/-- **The value of a sum of words at infinity.** The hypothesis is decidable. -/
theorem i1InfSum_eq {T : List I1InfTerm} {V : HplCertK}
    (h : isVal (trieVal (i1InfTrie T) (codeVal i1CorrKapK)) V = true) : i1InfSum T = V.val := by
  obtain ⟨A, hA, hAV⟩ := isVal_sound h
  rw [← eval_i1InfTrie, trieVal_sound _ (codeVal_sound i1CorrKap_val) hA, hAV]

/-- The value of a word at infinity in the letters `0, 1, 1/2`, if it is in the table. -/
def i1InfK (w : List ℕ) : Option HplCertK :=
  trieVal (i1InfTrie [(1, .d0, w)]) (codeVal i1CorrKapK)

/-- **The value of a word at infinity**, letters `i1WB2GGt`. -/
theorem i1InfK_gt {w : List ℕ} {V : HplCertK} (h : i1InfK w = some V) :
    mwordInf (w.map i1WB2GGt) = V.val := by
  rw [← trieVal_sound _ (codeVal_sound i1CorrKap_val) h, eval_i1InfTrie]
  simp [i1InfSum, i1CorrKap, i1WB2Const]

/-- The letters of the chart `lt` in those of the chart `gt`. -/
def i1InfSwap : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

theorem i1InfSwap_eq (k : ℕ) : i1WB2GGt (i1InfSwap k) = i1WB2GLt k := by
  match k with
  | 0 | 1 | n + 2 => rfl

/-- **The value of a word at infinity**, letters `i1WB2GLt`. -/
theorem i1InfK_lt {w : List ℕ} {V : HplCertK} (h : i1InfK (w.map i1InfSwap) = some V) :
    mwordInf (w.map i1WB2GLt) = V.val := by
  rw [← i1InfK_gt h, List.map_map]
  exact congrArg _ (List.map_congr_left fun k _ => (i1InfSwap_eq k).symm)

/-- All words of length `n` in the letters `0, 1, 2`. -/
def i1InfWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (i1InfWords n).flatMap fun w => [0 :: w, 1 :: w, 2 :: w]

/-- The value is known for all words of length at most `4`. -/
theorem i1InfK_isSome :
    ((List.range 5).all fun n => (i1InfWords n).all fun w => (i1InfK w).isSome) = true := by
  decide +kernel

end QED.ThreeLoopE

end
