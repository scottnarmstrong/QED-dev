/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Rows0
public import QED.FourLoop.LoopB.LabelHeadSet

/-!
# The certificates of derivatives whose leading polynomial has a negative coefficient

The zeros of these polynomials belong to the values of `x` which are left out, see `headsBad`.
-/

@[expose] public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System3

/-- The certificates of derivatives whose leading polynomial has a negative coefficient. -/
noncomputable def heads : List (SysTab × SysCert) :=
  [(tab, tab.d202)]

end QED.FourLoop.LoopC.NumC.System3
