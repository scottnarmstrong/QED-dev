/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemMain
import QED.TotalProof.LblRemAngle
import QED.TotalProof.LblRemMom
import QED.TotalProof.LblRemLoopA
import QED.TotalProof.LblRemLoopB
import QED.TotalProof.LblRemLoopC
import QED.TotalProof.LblRemLoopD
import QED.TotalProof.LblRemCoef

/-!
# The remainder estimate of the light-by-light integral

`targetRem`: `|lblMaster y - lblLead y²| ≤ 0.028 y²` for `0 < y ≤ 1/200`. The parts of
`targetRem_of_parts` are the angle (`LblRemAngle`), the momentum integrals (`LblRemMom`), the
numerators (`LblRemCoef`) and the loop functions (`LblRemLoopA` to `LblRemLoopD`).
-/

@[expose] public section

namespace QED.TotalProof.Lbl

/-- The remainder of the light-by-light integral after its leading term `lblLead y²`. -/
theorem targetRem : TargetRem := by
  refine targetRem_of_parts partPair partPairFree (fun i => ?_) partMomOne partMomThree partCoef
  fin_cases i
  exacts [partLoop_zero, partLoop_one, LoopD.partLoopT3, LoopD.partLoopT4, LoopB.partLoopT5,
    LoopB.partLoopT6, LoopB.partLoopT7, LoopB.partLoopT8, partLoop_eight, partLoop_nine,
    partLoop_ten, partLoop_eleven]

end QED.TotalProof.Lbl

end
