/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertRelI6Data2

/-!
# The `f3cRelI6` reduction of set (e): part checks 0-3

Each part of the label split of the `f3cRelI6` certificate cancels at `x₀`, checked by `decide
+kernel`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert.Sector

theorem f3cRelI6Part0 :
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) 0)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) 0) f3cRelI6Blocks 0 = true := by
  decide +kernel

theorem f3cRelI6Part1 :
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) 1)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) 1) f3cRelI6Blocks 1 = true := by
  decide +kernel

theorem f3cRelI6Part2 :
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) 2)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) 2) f3cRelI6Blocks 2 = true := by
  decide +kernel

theorem f3cRelI6Part3 :
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) 3)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) 3) f3cRelI6Blocks 3 = true := by
  decide +kernel

end QED.ThreeLoopE.SetECert
