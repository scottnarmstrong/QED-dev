/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Dilog

/-!
# Glued words do not depend on extra roots

`h8_glues_more`: a word whose letters are allowed at the roots `L` has the same value when it is
continued through more roots `L'`.
-/

@[expose] public section

open Set Filter Topology QED.Polylog

namespace QED.ThreeLoopE

variable {L L' w : List ℝ} {u : ℝ}

/-- **Extra roots do not change a glued word.** -/
theorem h8_glues_more (hL : (0 :: L).Pairwise (· < ·)) (hL' : (0 :: L').Pairwise (· < ·))
    (hs : L ⊆ L') (hw : ∀ c ∈ w, H8Let L c) (hu : 0 < u) (huL : u ∉ L') :
    mwordGlues 0 L' w u = mwordGlues 0 L w u := by
  induction w generalizing u with
  | nil => rw [h8_glues_nil hL', h8_glues_nil hL]
  | cons c w ih =>
    have hw' : ∀ a ∈ c :: w, H8Let L' a := fun a ha => (hw a ha).imp id fun h => hs h
    have hd (x : ℝ) (hx : 0 < x) (hxL : x ∉ L) := h8_glues_deriv hL hw hx hxL
    refine h8_eq (L := L') (d := fun x => (x + c)⁻¹ * mwordGlues 0 L w x) (fun x hx hxL => ?_)
      (fun x hx hxL => hd x hx fun h => hxL (hs h)) (h8_glues_match hL' hw') (fun r hr => ?_)
      (h8_glues_reg hL' hw') (h8_glues_reg hL hw) hu huL
    · exact (h8_glues_deriv hL' hw' hx hxL).congr_deriv
        (by rw [ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hx hxL])
    · by_cases h : r ∈ L
      · exact h8_glues_match hL hw r h
      · exact mwordMatch_diff (hd r (List.rel_of_pairwise_cons hL' hr) h).differentiableAt

end QED.ThreeLoopE

end
