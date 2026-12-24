/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3bData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3b, insertion 1 (generated)

Each theorem is a kernel evaluation of one job of insertion 1.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3bCheck_1_0 : checkJob f3bKin (jobA 1 1) f3bQ_1_0 = true := by
  decide +kernel

theorem f3bCheck_1_1 : checkJob f3bKin (jobB 1 1) f3bQ_1_1 = true := by
  decide +kernel

theorem f3bCheck_1_2 : checkJob f3bKin (jobS 1 1 0) f3bQ_1_2 = true := by
  decide +kernel

theorem f3bCheck_1_4 : checkJob f3bKin (jobS 1 1 2) f3bQ_1_4 = true := by
  decide +kernel

theorem f3bCheck_1_5 : checkJob f3bKin (jobS 1 1 3) f3bQ_1_5 = true := by
  decide +kernel

theorem f3bCheck_1_6 : checkJob f3bKin (jobS 1 1 4) f3bQ_1_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
