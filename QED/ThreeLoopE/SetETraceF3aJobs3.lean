/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3aData1
public import QED.ThreeLoopE.SetETraceF3aData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3a, insertion 3 (generated)

Each theorem is a kernel evaluation of one job of insertion 3.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3aCheck_3_0 : checkJob f3aKin (jobA 0 3) f3aQ_3_0 = true := by
  decide +kernel

theorem f3aCheck_3_1 : checkJob f3aKin (jobB 0 3) f3aQ_3_1 = true := by
  decide +kernel

theorem f3aCheck_3_2 : checkJob f3aKin (jobS 0 3 0) f3aQ_3_2 = true := by
  decide +kernel

theorem f3aCheck_3_3 : checkJob f3aKin (jobS 0 3 1) f3aQ_3_3 = true := by
  decide +kernel

theorem f3aCheck_3_4 : checkJob f3aKin (jobS 0 3 2) f3aQ_3_4 = true := by
  decide +kernel

theorem f3aCheck_3_6 : checkJob f3aKin (jobS 0 3 4) f3aQ_3_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
