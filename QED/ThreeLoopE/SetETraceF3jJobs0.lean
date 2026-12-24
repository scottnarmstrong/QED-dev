/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3jData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3j, insertion 0 (generated)

Each theorem is a kernel evaluation of one job of insertion 0.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3jCheck_0_0 : checkJob f3jKin (jobA 9 0) f3jQ_0_0 = true := by
  decide +kernel

theorem f3jCheck_0_1 : checkJob f3jKin (jobB 9 0) f3jQ_0_1 = true := by
  decide +kernel

theorem f3jCheck_0_3 : checkJob f3jKin (jobS 9 0 1) f3jQ_0_3 = true := by
  decide +kernel

theorem f3jCheck_0_4 : checkJob f3jKin (jobS 9 0 2) f3jQ_0_4 = true := by
  decide +kernel

theorem f3jCheck_0_5 : checkJob f3jKin (jobS 9 0 3) f3jQ_0_5 = true := by
  decide +kernel

theorem f3jCheck_0_6 : checkJob f3jKin (jobS 9 0 4) f3jQ_0_6 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
