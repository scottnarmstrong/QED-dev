/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsWideCache
public meta import QED.FourLoop.GroupV.Rows.StoredText

/-! # Reading the wide multiplier and slope words -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text

/-- Read one pair of wide numbers for each logarithm power of each function. -/
def addCachedValues (F : Name) (w D T : Nat) (s : String) : CoreM Unit := do
  let F := (← getCurrNamespace) ++ F
  let nat := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [.zero]) nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) listNat listNat
  let layers := mkApp (mkConst ``List [.zero]) pair
  let fn := mkApp (mkConst ``Fn) layers
  let mut i : Nat := 0
  for word in ← readWords s do
    let parts := word.splitOn ";"
    if parts.length != T then throwError "wrong logarithm layers at function {i}"
    let values ← parts.mapM fun part => do
      let [u, v] := part.splitOn ":" | throwError "wrong wide value pair at function {i}"
      let u := listExpr nat [mkRawNatLit (← readPieces w u)]
      let v := listExpr nat [mkRawNatLit (← readPieces w v)]
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) listNat listNat u v
    let name := F ++ .mkSimple s!"u{i}"
    addDef name fn <| mkAppN (mkConst ``Fn.mk) #[layers, mkRawNatLit 0, mkRawNatLit (D + 1),
      listExpr nat [], mkRawNatLit 1, listExpr pair values]
    i := i + 1

/-- Read stored wide values from a text file. -/
elab "feed_cached_values " F:ident path:str w:num D:num T:num : command => do
  let input ← IO.FS.readFile path.getString
  liftCoreM <| addCachedValues F.getId w.getNat D.getNat T.getNat input

end QED.FourLoop.GroupV.LegsGraded.Feed478
