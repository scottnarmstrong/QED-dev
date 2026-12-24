/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3dData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3d, insertion 1 (generated)

Each theorem is a kernel evaluation of one job of insertion 1.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3dCheck_1_0 : checkJob f3dKin (jobA 3 1) f3dQ_1_0 = true := by
  decide +kernel

theorem f3dCheck_1_1 : checkJob f3dKin (jobB 3 1) f3dQ_1_1 = true := by
  decide +kernel

theorem f3dCheck_1_2 : checkJob f3dKin (jobS 3 1 0) f3dQ_1_2 = true := by
  decide +kernel

theorem f3dCheck_1_4 : checkJob f3dKin (jobS 3 1 2) f3dQ_1_4 = true := by
  decide +kernel

theorem f3dCheck_1_5 : checkJob f3dKin (jobS 3 1 3) f3dQ_1_5 = true := by
  decide +kernel

theorem f3dCheck_1_6 : checkJob f3dKin (jobS 3 1 4) f3dQ_1_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
