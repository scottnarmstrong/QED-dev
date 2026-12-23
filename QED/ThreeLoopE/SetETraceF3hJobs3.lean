/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3hData1
public import QED.ThreeLoopE.SetETraceF3hData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3h, insertion 3 (generated)

Each theorem is a kernel evaluation of one job of insertion 3.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3hCheck_3_0 : checkJob f3hKin (jobA 7 3) f3hQ_3_0 = true := by
  decide +kernel

theorem f3hCheck_3_1 : checkJob f3hKin (jobB 7 3) f3hQ_3_1 = true := by
  decide +kernel

theorem f3hCheck_3_2 : checkJob f3hKin (jobS 7 3 0) f3hQ_3_2 = true := by
  decide +kernel

theorem f3hCheck_3_3 : checkJob f3hKin (jobS 7 3 1) f3hQ_3_3 = true := by
  decide +kernel

theorem f3hCheck_3_4 : checkJob f3hKin (jobS 7 3 2) f3hQ_3_4 = true := by
  decide +kernel

theorem f3hCheck_3_6 : checkJob f3hKin (jobS 7 3 4) f3hQ_3_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
