/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemMain
import QED.TotalProof.LblRemAngle
import QED.TotalProof.LblRemMom
import QED.TotalProof.LblRemDir
import QED.TotalProof.LblRemLoopB

/-!
# The remainder estimate, with the finished parts put in

`targetRem_of_loop_coef`: `TargetRem` from the statements that are still open, which are `PartLoop`
for the terms 1 to 4 and 9 to 12 and `PartCoef`. The angle, the momentum integrals, the Dirichlet
integrals and the loop functions of the terms 5 to 8 are proved.
-/

@[expose] public section

namespace QED.TotalProof.Lbl

/-- `TargetRem` from the open parts. -/
theorem targetRem_of_loop_coef (l0 : PartLoop 0) (l1 : PartLoop 1) (l2 : PartLoop 2)
    (l3 : PartLoop 3) (l8 : PartLoop 8) (l9 : PartLoop 9) (l10 : PartLoop 10) (l11 : PartLoop 11)
    (hB : ∀ i, PartCoef i) : TargetRem := by
  refine targetRem_of_parts partPair partPairFree (fun i => ?_) partMomOne partMomThree hB
  fin_cases i
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact LoopB.partLoop_four partDirichlet
  · exact LoopB.partLoop_five partDirichlet
  · exact LoopB.partLoop_six partDirichlet
  · exact LoopB.partLoop_seven partDirichlet
  · exact l8
  · exact l9
  · exact l10
  · exact l11

end QED.TotalProof.Lbl

end
