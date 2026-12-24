/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3dData1
public import QED.ThreeLoopE.SetETraceF3dData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3d, insertion 4 (generated)

Each theorem is a kernel evaluation of one job of insertion 4.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3dCheck_4_0 : checkJob f3dKin (jobA 3 4) f3dQ_4_0 = true := by
  decide +kernel

theorem f3dCheck_4_1 : checkJob f3dKin (jobB 3 4) f3dQ_4_1 = true := by
  decide +kernel

theorem f3dCheck_4_2 : checkJob f3dKin (jobS 3 4 0) f3dQ_4_2 = true := by
  decide +kernel

theorem f3dCheck_4_3 : checkJob f3dKin (jobS 3 4 1) f3dQ_4_3 = true := by
  decide +kernel

theorem f3dCheck_4_4 : checkJob f3dKin (jobS 3 4 2) f3dQ_4_4 = true := by
  decide +kernel

theorem f3dCheck_4_5 : checkJob f3dKin (jobS 3 4 3) f3dQ_4_5 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
