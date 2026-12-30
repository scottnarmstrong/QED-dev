/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-! # Reading the sparse joint residual digits -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command
open QED.FourLoop.GroupV.Rows.Text QED.FourLoop.Passage.Leg.Text

/-- Read the path positions, positive denominators and signed residual digits. -/
elab "feed_joint_weights " out:ident path:str : command => do
  let input ← IO.FS.readFile path.getString
  liftCoreM do
    let rows ← if input.trimAscii.isEmpty then pure [] else readWords input
    let mut indices : List Nat := []
    let mut values : List Expr := []
    let entry := prodType natType polyType
    let member := prodType natType entry
    for line in rows do
      let [i, d, x] := line.splitOn ":" | throwError "invalid joint residual row"
      let i ← readNat i
      let d ← readNat d
      let x ← readInt x
      if d = 0 then throwError "zero joint residual denominator"
      indices := i :: indices
      values := pairExpr natType entry (mkRawNatLit i)
        (pairExpr natType polyType (mkRawNatLit d) (polyExpr [x])) :: values
    checkNumbers 857 indices.reverse
    addDef ((← getCurrNamespace) ++ out.getId) (listType member) (listExpr member values.reverse)

end QED.FourLoop.GroupV.LegsGraded.Feed478
