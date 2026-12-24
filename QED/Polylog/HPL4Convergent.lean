/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Infinity
public import QED.Polylog.ShuffleRegular

/-!
# Regularized values in convergent words

The regularized value at `1` of any word in the five letters is an explicit integral combination
of values `hpl4 w 1` of convergent words: the first letter is not `1` and the last letter is not
`0`. The leading letters `1` are removed by the shuffle product with `H(1; 1) = 0` (the
regularization), the trailing letters `0` by the shuffle product with `H(0; 1) = log 1 = 0`.

## Main results

* `QED.Polylog.HPL4.hpl4_one_eq_regTrail`: trailing zeros, for a word that does not start with `1`.
* `QED.Polylog.HPL4.hpl4Reg_eq_hpl4Conv`: the regularized value of any word.
-/

@[expose] public section

open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

theorem hpl4Reg_mul_shSum (u v : List Letter4) : hpl4Reg u * hpl4Reg v = shSum u v hpl4Reg :=
  hpl4Reg_mul u v

theorem hpl4Reg_eq_regTrail (w : List Letter4) :
    hpl4Reg w = ((regTrail zero w).map fun r => (r.1 : ℝ) * hpl4Reg r.2).sum :=
  (sum_regTrail hpl4Reg_mul_shSum hpl4Reg_zero w).symm

theorem hpl4Reg_eq_regLead (w : List Letter4) :
    hpl4Reg w = ((regLead one w).map fun r => (r.1 : ℝ) * hpl4Reg r.2).sum :=
  (sum_regLead hpl4Reg_mul_shSum hpl4Reg_one w).symm

/-- **Trailing zeros at `1`.** For a word that does not start with `1`, the value at `1` is the
combination `regTrail zero w` of values of words that neither start with `1` nor end with `0`
(`head_ne_of_mem_regTrail`, `getLast_ne_of_mem_regTrail`). -/
theorem hpl4_one_eq_regTrail {w : List Letter4} (hw : w.head? ≠ some one) :
    hpl4 w 1 = hpl4Eval (regTrail zero w) 1 := by
  rw [← hpl4Reg_eq_one hw, hpl4Reg_eq_regTrail, hpl4Eval]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [hpl4Reg_eq_one (head_ne_of_mem_regTrail (by decide) hw hr)]

/-- The combination of convergent words for the regularized value of a word. -/
def hpl4Conv (w : List Letter4) : List (ℤ × List Letter4) :=
  (regLead one w).flatMap fun r => (regTrail zero r.2).map fun t => (r.1 * t.1, t.2)

/-- The words of `hpl4Conv w` are convergent. -/
theorem conv_of_mem_hpl4Conv {w : List Letter4} {r : ℤ × List Letter4} (hr : r ∈ hpl4Conv w) :
    r.2.head? ≠ some one ∧ r.2.getLast? ≠ some zero := by
  simp only [hpl4Conv, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨s, hs, t, ht, rfl⟩ := hr
  exact ⟨head_ne_of_mem_regTrail (r := t) (s := zero) (by decide) (head_ne_of_mem_regLead hs) ht,
    getLast_ne_of_mem_regTrail (r := t) ht⟩

/-- **The regularized value in convergent words.** -/
theorem hpl4Reg_eq_hpl4Conv (w : List Letter4) : hpl4Reg w = hpl4Eval (hpl4Conv w) 1 := by
  rw [hpl4Reg_eq_regLead, hpl4Eval, hpl4Conv, List.map_flatMap, List.flatMap, List.sum_flatten,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [Function.comp_apply, hpl4Reg_eq_one (head_ne_of_mem_regLead hr),
    hpl4_one_eq_regTrail (head_ne_of_mem_regLead hr), hpl4Eval, List.map_map,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

end QED.Polylog.HPL4

end
