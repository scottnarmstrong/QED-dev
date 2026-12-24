/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3gData1
public import QED.ThreeLoopE.SetETraceF3gData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3g, insertion 3 (generated)

Each theorem is a kernel evaluation of one job of insertion 3.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3gCheck_3_0 : checkJob f3gKin (jobA 6 3) f3gQ_3_0 = true := by
  decide +kernel

theorem f3gCheck_3_1 : checkJob f3gKin (jobB 6 3) f3gQ_3_1 = true := by
  decide +kernel

theorem f3gCheck_3_2 : checkJob f3gKin (jobS 6 3 0) f3gQ_3_2 = true := by
  decide +kernel

theorem f3gCheck_3_3 : checkJob f3gKin (jobS 6 3 1) f3gQ_3_3 = true := by
  decide +kernel

theorem f3gCheck_3_4 : checkJob f3gKin (jobS 6 3 2) f3gQ_3_4 = true := by
  decide +kernel

theorem f3gCheck_3_6 : checkJob f3gKin (jobS 6 3 4) f3gQ_3_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
