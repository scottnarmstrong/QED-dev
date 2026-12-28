/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.SyntheticMVars

/-!
# Fields of a structure without a function to unfold

`prj! i x` is the field number `i` of `x` as a primitive projection. The kernel then has no
projection function to unfold.
-/

public meta section

open Lean Elab Term Meta

namespace QED.Algebra.RowCert

/-- The field `i` of a structure as a primitive projection. -/
elab "prj! " i:num x:term:max : term => do
  let e ← elabTermAndSynthesize x none
  let t ← whnf (← inferType e)
  return .proj t.getAppFn.constName! i.getNat e

end QED.Algebra.RowCert

end
