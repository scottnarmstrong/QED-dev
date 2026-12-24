/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCls

/-!
# Check of the lists of monomials, part 2

The enumerations are evaluated by the kernel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

set_option maxRecDepth 4000 in
theorem cCls100_ok : ovClsOk 3 4 4 false false cCls100 = true := by
  decide +kernel

theorem cCls100_nn : ovClsNN cCls100 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls110_ok : ovClsOk 3 4 4 true false cCls110 = true := by
  decide +kernel

theorem cCls110_nn : ovClsNN cCls110 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls200_ok : ovClsOk 3 4 3 false false cCls200 = true := by
  decide +kernel

theorem cCls200_nn : ovClsNN cCls200 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3c
