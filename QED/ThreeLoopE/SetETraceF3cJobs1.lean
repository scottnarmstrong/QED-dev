/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3cData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3c, insertion 1 (generated)

Each theorem is a kernel evaluation of one job of insertion 1.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3cCheck_1_0 : checkJob f3cKin (jobA 2 1) f3cQ_1_0 = true := by
  decide +kernel

theorem f3cCheck_1_1 : checkJob f3cKin (jobB 2 1) f3cQ_1_1 = true := by
  decide +kernel

theorem f3cCheck_1_2 : checkJob f3cKin (jobS 2 1 0) f3cQ_1_2 = true := by
  decide +kernel

theorem f3cCheck_1_4 : checkJob f3cKin (jobS 2 1 2) f3cQ_1_4 = true := by
  decide +kernel

theorem f3cCheck_1_5 : checkJob f3cKin (jobS 2 1 3) f3cQ_1_5 = true := by
  decide +kernel

theorem f3cCheck_1_6 : checkJob f3cKin (jobS 2 1 4) f3cQ_1_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
