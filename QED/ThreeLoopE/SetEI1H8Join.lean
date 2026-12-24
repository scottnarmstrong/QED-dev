/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8ValueGt
public import QED.ThreeLoopE.SetEI1H8ValueLt
public import QED.ThreeLoopE.SetEI1H8FamLt
public import QED.ThreeLoopE.SetEI1H8FamsGt
import QED.ThreeLoopE.SetEI1H8AnLt
import QED.ThreeLoopE.SetEI1H8Const
import QED.ThreeLoopE.SetEI1H8SecondProof

/-!
# The join of the piece `I1H8`

`i1H8_join`: `I1H8` from the parts that are still hypotheses, for each chart the link, and
for the chart `gt` analyticity in each variable. The identities at the second roots, the constants,
the families of letters and analyticity in the chart `lt` are proved.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

open H8

/-- **The piece `I1H8`** from the links and analyticity. -/
theorem i1H8_join (linkGt : LinkGt i1BUSgt.letL)
    (anGt : AnSep fun s g => inVal i1BUSgt.b1 unitsGt (fun n => i1BUSgt.letL n s g)
      (kWord (i1BUSgt.data.K g) s) s g)
    (anGt' : AnSep i1WB2Gt)
    (linkLt : LinkLt i1BUSlt.letL) : I1H8 i1TabWB1 i1TabWB2 :=
  i1H8_of h8SecondGt h8SecondLt (valueGt_of linkGt constGt famsGt kerSGt_data kerGGt_data anGt anGt')
    (valueLt_of linkLt constLt famsLt kerSLt_data kerGLt_data
      (anSep_inLt kerSLt_data fun _ hs _ hg n =>
        ⟨i1BUSlt.letL_an_s hs hg n, i1BUSlt.letL_an_g hs hg n⟩) anSep_wb2Lt)

end QED.ThreeLoopE

end
