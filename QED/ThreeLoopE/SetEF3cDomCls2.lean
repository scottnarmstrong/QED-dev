/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCls

/-!
# Check of the lists of monomials, part 3

The enumerations are evaluated by the kernel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

set_option maxRecDepth 4000 in
theorem cCls210_ok : ovClsOk 3 4 3 true false cCls210 = true := by
  decide +kernel

theorem cCls210_nn : ovClsNN cCls210 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls300_ok : ovClsOk 4 4 3 false false cCls300 = true := by
  decide +kernel

theorem cCls300_nn : ovClsNN cCls300 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem cCls310_ok : ovClsOk 4 4 3 true false cCls310 = true := by
  decide +kernel

theorem cCls310_nn : ovClsNN cCls310 = true := by decide +kernel

theorem cLead0_ok : ovLeadOk 4 4 (cLead 0) = true := by decide +kernel

theorem cLead0_nn : ovClsNN (cLead 0) = true := by decide +kernel

theorem cLead1_ok : ovLeadOk 4 4 (cLead 1) = true := by decide +kernel

theorem cLead1_nn : ovClsNN (cLead 1) = true := by decide +kernel

theorem cLead2_ok : ovLeadOk 4 3 (cLead 2) = true := by decide +kernel

theorem cLead2_nn : ovClsNN (cLead 2) = true := by decide +kernel

theorem cLead3_ok : ovLeadOk 4 3 (cLead 3) = true := by decide +kernel

theorem cLead3_nn : ovClsNN (cLead 3) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3c
