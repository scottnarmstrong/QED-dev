/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCls

/-!
# Check of the lists of monomials, part 1

The enumerations are evaluated by the kernel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

set_option maxRecDepth 4000 in
theorem cCls000_ok : ovClsOk 4 4 4 false false cCls000 = true := by
  decide +kernel

theorem cCls000_nn : ovClsNN cCls000 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls010_ok : ovClsOk 4 4 4 true false cCls010 = true := by
  decide +kernel

theorem cCls010_nn : ovClsNN cCls010 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls011_ok : ovClsOk 4 4 4 true true cCls011 = true := by
  decide +kernel

theorem cCls011_nn : ovClsNN cCls011 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3c
