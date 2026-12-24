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
# Trace checks of the family f3h, insertion 4 (generated)

Each theorem is a kernel evaluation of one job of insertion 4.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3hCheck_4_0 : checkJob f3hKin (jobA 7 4) f3hQ_4_0 = true := by
  decide +kernel

theorem f3hCheck_4_1 : checkJob f3hKin (jobB 7 4) f3hQ_4_1 = true := by
  decide +kernel

theorem f3hCheck_4_2 : checkJob f3hKin (jobS 7 4 0) f3hQ_4_2 = true := by
  decide +kernel

theorem f3hCheck_4_3 : checkJob f3hKin (jobS 7 4 1) f3hQ_4_3 = true := by
  decide +kernel

theorem f3hCheck_4_4 : checkJob f3hKin (jobS 7 4 2) f3hQ_4_4 = true := by
  decide +kernel

theorem f3hCheck_4_5 : checkJob f3hKin (jobS 7 4 3) f3hQ_4_5 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
