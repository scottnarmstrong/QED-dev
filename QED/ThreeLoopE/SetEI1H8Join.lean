/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8ValueGt
public import QED.ThreeLoopE.SetEI1H8ValueLt
import QED.ThreeLoopE.SetEI1H8Const
import QED.ThreeLoopE.SetEI1H8SecondProof

/-!
# The join of the piece `I1H8`

`i1H8_join`: `I1H8` from the parts that are still hypotheses, for each chart the link, the families
of letters with their kernels, and analyticity in each variable. The identities at the second roots
and the constants are proved.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

open H8

/-- **The piece `I1H8`** from the links, the families of letters and analyticity. -/
theorem i1H8_join {c c' : ℕ → ℝ → ℝ → ℝ} {d d' : ℕ → ℝ → ℝ} {K K' : ℝ → ℕ → ℝ → ℝ}
    {L L' : ℕ → ℝ → ℝ}
    (linkGt : LinkGt c) (famGt : Fams i1BUSgt.tab i1BUGgt.tab (1 / 2) 1 i1Lam c d K L)
    (kerSGt : KerSGt K) (kerGGt : KerGGt L)
    (anGt : AnSep fun s g => inVal i1BUSgt.b1 unitsGt (fun n => c n s g) (kWord (K g) s) s g)
    (anGt' : AnSep i1WB2Gt)
    (linkLt : LinkLt c') (famLt : Fams i1BUSlt.tab i1BUGlt.tab 1 1 i1Lam c' d' K' L')
    (kerSLt : KerSLt K') (kerGLt : KerGLt L')
    (anLt : AnSep fun s g => inVal i1BUSlt.b1 unitsLt (fun n => c' n s g) (kWord (K' g) s) s g)
    (anLt' : AnSep i1WB2Lt) : I1H8 i1TabWB1 i1TabWB2 :=
  i1H8_of h8SecondGt h8SecondLt (valueGt_of linkGt constGt famGt kerSGt kerGGt anGt anGt')
    (valueLt_of linkLt constLt famLt kerSLt kerGLt anLt anLt')

end QED.ThreeLoopE

end
