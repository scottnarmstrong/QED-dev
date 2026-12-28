/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The digits of the labels of the target, groups 12 to 17

They are in the range of the bounds.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

open QED.FourLoop.TraceModel (packTarget)

theorem digits2 : ∀ i < 18, 12 ≤ i → labsOk [(0, packTarget (goalOf i))] = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
