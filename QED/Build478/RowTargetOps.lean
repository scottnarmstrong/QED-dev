/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixTargets

/-! # Refer to one term of a shared cut target -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

open FastMatrix

/-- Read the indexed jet through Laurent order four, with a unit default. -/
noncomputable def targetSlot (target : RowTarget) (i : Nat) : Term :=
  (target.jets[i]?.map fun j => j.term target.den 4).getD ⟨0, .one, unit⟩

end QED.FourLoop.GroupV.Path.FormC.Trace

end
