/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Rows

/-! # Limiting row identities in Form C -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.LowerJoin

open QED.Algebra.RowCert (Side)
open QED.FourLoop.GroupV.Path (sideVal)

noncomputable section

/-- The row has the requested value up to an error tending generically to zero. -/
def Closed (A : Bank) (S : Side) (ts : List Term) := Near (sideVal S) (value A ts)

end

end QED.FourLoop.GroupV.Path.FormC.LowerJoin

end
