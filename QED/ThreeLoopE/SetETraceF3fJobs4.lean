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
# Trace checks of the family f3f, insertion 4 (generated)

Each theorem is a kernel evaluation of one job of insertion 4.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3fCheck_4_0 : checkJob f3fKin (jobA 5 4) f3fQ_4_0 = true := by
  decide +kernel

theorem f3fCheck_4_1 : checkJob f3fKin (jobB 5 4) f3fQ_4_1 = true := by
  decide +kernel

theorem f3fCheck_4_2 : checkJob f3fKin (jobS 5 4 0) f3fQ_4_2 = true := by
  decide +kernel

theorem f3fCheck_4_3 : checkJob f3fKin (jobS 5 4 1) f3fQ_4_3 = true := by
  decide +kernel

theorem f3fCheck_4_4 : checkJob f3fKin (jobS 5 4 2) f3fQ_4_4 = true := by
  decide +kernel

theorem f3fCheck_4_5 : checkJob f3fKin (jobS 5 4 3) f3fQ_4_5 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
