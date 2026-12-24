/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceF3jData1
public import QED.ThreeLoopE.SetETraceF3jData0
public import QED.ThreeLoopE.SetETraceCheckJobs

/-!
# Trace checks of the family f3j, insertion 4 (generated)

Each theorem is a kernel evaluation of one job of insertion 4.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open Check

theorem f3jCheck_4_0 : checkJob f3jKin (jobA 9 4) f3jQ_4_0 = true := by
  decide +kernel

theorem f3jCheck_4_1 : checkJob f3jKin (jobB 9 4) f3jQ_4_1 = true := by
  decide +kernel

theorem f3jCheck_4_2 : checkJob f3jKin (jobS 9 4 0) f3jQ_4_2 = true := by
  decide +kernel

theorem f3jCheck_4_3 : checkJob f3jKin (jobS 9 4 1) f3jQ_4_3 = true := by
  decide +kernel

theorem f3jCheck_4_4 : checkJob f3jKin (jobS 9 4 2) f3jQ_4_4 = true := by
  decide +kernel

theorem f3jCheck_4_5 : checkJob f3jKin (jobS 9 4 3) f3jQ_4_5 = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
