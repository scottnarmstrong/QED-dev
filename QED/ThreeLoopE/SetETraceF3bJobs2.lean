/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3bData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3b, insertion 2 (generated)

Each theorem is a kernel evaluation of one job of insertion 2.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3bCheck_2_0 : checkJob f3bKin (jobA 1 2) f3bQ_2_0 = true := by
  decide +kernel

theorem f3bCheck_2_1 : checkJob f3bKin (jobB 1 2) f3bQ_2_1 = true := by
  decide +kernel

theorem f3bCheck_2_2 : checkJob f3bKin (jobS 1 2 0) f3bQ_2_2 = true := by
  decide +kernel

theorem f3bCheck_2_3 : checkJob f3bKin (jobS 1 2 1) f3bQ_2_3 = true := by
  decide +kernel

theorem f3bCheck_2_5 : checkJob f3bKin (jobS 1 2 3) f3bQ_2_5 = true := by
  decide +kernel

theorem f3bCheck_2_6 : checkJob f3bKin (jobS 1 2 4) f3bQ_2_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
