/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.StoredText
public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-! # Reading the signed partial residual sums -/

public meta section
namespace QED.FourLoop.GroupV.LegsGraded.Feed478
open Lean Elab Command QED.FourLoop.Passage.Leg.Text QED.FourLoop.GroupV.Rows.Text

/-- Read the signed wide integers of the partial matrix-sum witnesses. -/
elab "feed_partial_sums " F:ident path:str w:num : command => do
  let input ← IO.FS.readFile path.getString
  liftCoreM do
    let mut values : List Int := []
    for word in ← readWords input do
      let [sign, digits] := word.splitOn ":" | throwError "invalid signed partial sum"
      let n ← readPieces w.getNat digits
      let z ← if sign == "0" then pure (Int.ofNat n)
        else if sign == "1" then pure (- (Int.ofNat n))
        else throwError "invalid partial sum sign"
      values := z :: values
    addDef ((← getCurrNamespace) ++ F.getId) polyType (polyExpr values.reverse)
end QED.FourLoop.GroupV.LegsGraded.Feed478
