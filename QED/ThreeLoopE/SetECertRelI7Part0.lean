/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertRelI7Data2

/-!
# The `f3cRelI7` reduction of set (e): part checks 0-3

Each part of the label split of the `f3cRelI7` certificate cancels at `x₀`, checked by `decide
+kernel`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert.Sector

theorem f3cRelI7Part0 :
    partOk f3cRelI7Ctx f3cRelI7Den (rGetL (chunks f3cRelI7TargetL f3cRelI7Target) 0)
      (rGetL (chunks f3cRelI7MsL f3cRelI7Ms) 0) f3cRelI7Blocks 0 = true := by
  decide +kernel

theorem f3cRelI7Part1 :
    partOk f3cRelI7Ctx f3cRelI7Den (rGetL (chunks f3cRelI7TargetL f3cRelI7Target) 1)
      (rGetL (chunks f3cRelI7MsL f3cRelI7Ms) 1) f3cRelI7Blocks 1 = true := by
  decide +kernel

theorem f3cRelI7Part2 :
    partOk f3cRelI7Ctx f3cRelI7Den (rGetL (chunks f3cRelI7TargetL f3cRelI7Target) 2)
      (rGetL (chunks f3cRelI7MsL f3cRelI7Ms) 2) f3cRelI7Blocks 2 = true := by
  decide +kernel

theorem f3cRelI7Part3 :
    partOk f3cRelI7Ctx f3cRelI7Den (rGetL (chunks f3cRelI7TargetL f3cRelI7Target) 3)
      (rGetL (chunks f3cRelI7MsL f3cRelI7Ms) 3) f3cRelI7Blocks 3 = true := by
  decide +kernel

end QED.ThreeLoopE.SetECert
