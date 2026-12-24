/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3cPQ
import QED.ChainProof.SetECrossDeduce

/-!
# The family f3c

`famC`: the hypothesis `FamC` of the deduction, with the values `cPQL ++ cPQL` of the two letters
`P` and `Q`. The electron integral of the subtracted density converges by `cSharp_dominated`; that
of the unsubtracted density is then the sum of this integral and those of the letters.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- **The family f3c**: the subtracted minus the unsubtracted density is the sum of the values of
the letters `P` and `Q`. -/
theorem famC {W : LetterVals} (hW : W.c = F3c.cPQL ++ F3c.cPQL) : FamC W := by
  rw [FamC, hW]
  have ho : {α : Fin 8 → ℝ | ∀ i, 0 < α i} = orth (Fin (3 + 5)) := by
    ext α; exact mem_orth.symm
  have hd := SetEF3c.cSharp_dominated
  rw [ho] at hd
  have h := FamEq.of_letters (q := 5) (c := 1) (f := SetEF3c.cSharp) (B := SetEF3c.cBare)
    one_ne_zero [(fun d α => -SetEF3c.cTermSharpP d α, F3c.cPQL),
      (fun d α => -SetEF3c.cTermSharpQ d α, F3c.cPQL)]
    (PhAll.of_sepDom (Metric.closedBall_mem_nhds _ (by norm_num)) hd SetEF3c.measurable_cSharp)
    (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      exacts [F3c.letter_P, F3c.letter_Q])
    fun d α _ => by simp [SetEF3c.cSharp]; ring
  simpa using h

end QED.ChainProof.SetECrossMaj
