/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3fData1
public import QED.ThreeLoopE.SetETraceF3fData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3f, insertion 3 (generated)

Each theorem is a kernel evaluation of one job of insertion 3.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3fCheck_3_0 : checkJob f3fKin (jobA 5 3) f3fQ_3_0 = true := by
  decide +kernel

theorem f3fCheck_3_1 : checkJob f3fKin (jobB 5 3) f3fQ_3_1 = true := by
  decide +kernel

theorem f3fCheck_3_2 : checkJob f3fKin (jobS 5 3 0) f3fQ_3_2 = true := by
  decide +kernel

theorem f3fCheck_3_3 : checkJob f3fKin (jobS 5 3 1) f3fQ_3_3 = true := by
  decide +kernel

theorem f3fCheck_3_4 : checkJob f3fKin (jobS 5 3 2) f3fQ_3_4 = true := by
  decide +kernel

theorem f3fCheck_3_6 : checkJob f3fKin (jobS 5 3 4) f3fQ_3_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
