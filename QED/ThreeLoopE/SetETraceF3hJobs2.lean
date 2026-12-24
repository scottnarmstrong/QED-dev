/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3hData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3h, insertion 2 (generated)

Each theorem is a kernel evaluation of one job of insertion 2.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3hCheck_2_0 : checkJob f3hKin (jobA 7 2) f3hQ_2_0 = true := by
  decide +kernel

theorem f3hCheck_2_1 : checkJob f3hKin (jobB 7 2) f3hQ_2_1 = true := by
  decide +kernel

theorem f3hCheck_2_2 : checkJob f3hKin (jobS 7 2 0) f3hQ_2_2 = true := by
  decide +kernel

theorem f3hCheck_2_3 : checkJob f3hKin (jobS 7 2 1) f3hQ_2_3 = true := by
  decide +kernel

theorem f3hCheck_2_5 : checkJob f3hKin (jobS 7 2 3) f3hQ_2_5 = true := by
  decide +kernel

theorem f3hCheck_2_6 : checkJob f3hKin (jobS 7 2 4) f3hQ_2_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
