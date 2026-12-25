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
import QED.TotalProof.LblRemLoopA
import QED.TotalProof.LblRemLoopB
import QED.TotalProof.LblRemLoopC
import QED.TotalProof.LblRemCoef

/-!
# The remainder estimate, with the finished parts put in

`targetRem_of_loop_two_three`: `TargetRem` from the loop bounds of the terms 3 and 4. All the other
parts of `targetRem_of_parts` are proved: the angle, the momentum integrals, the numerators and the
loop functions of the other ten terms.
-/

@[expose] public section

namespace QED.TotalProof.Lbl

/-- `TargetRem` from the loop bounds of the terms 3 and 4. -/
theorem targetRem_of_loop_two_three (l2 : PartLoop 2) (l3 : PartLoop 3) : TargetRem := by
  refine targetRem_of_parts partPair partPairFree (fun i => ?_) partMomOne partMomThree partCoef
  fin_cases i
  exacts [partLoop_zero, partLoop_one, l2, l3, LoopB.partLoop_four partDirichlet,
    LoopB.partLoop_five partDirichlet, LoopB.partLoop_six partDirichlet,
    LoopB.partLoop_seven partDirichlet, partLoop_eight, partLoop_nine, partLoop_ten,
    partLoop_eleven]

end QED.TotalProof.Lbl

end
