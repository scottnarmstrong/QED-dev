/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Fast
public meta import QED.FourLoop.GroupV.Rows.StoredText

/-!
# Make proposals for wide numbers from the stored narrow digits

This command only defines data. The residual proof requires a separate check of these numbers.
-/

public meta section

namespace QED.FourLoop.GroupV.LegsB

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text

/-- A proposal for the values of one function at each logarithm power. -/
def proposed (data : Expr) (w t : Nat) (shape : List Nat) : CoreM Expr := do
  let a := data.getAppArgs
  unless a.size == 6 do throwError "expected a polynomial"
  let .lit (.natVal x) := a[5]! | throwError "expected a raw natural number"
  let nat := mkConst ``Nat
  let ns := mkApp (mkConst ``List [.zero]) nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) ns ns
  let logs := mkApp (mkConst ``List [.zero]) pair
  let mut bits := x
  let mut res := #[]
  for _ in [:t] do
    let mut pos := 0
    let mut u := 0
    let mut v := 0
    for b in shape do
      let c := bits % (1 <<< b)
      bits := bits >>> b
      u := u + (c <<< (w * pos))
      pos := pos + 1
      v := v + ((c * pos) <<< (w * (pos - 1)))
    let code (a : Nat) :=
      let r := a % 1000000007
      mkApp2 (mkConst ``Nat.sub) (mkRawNatLit (a + r)) (mkRawNatLit r)
    res := res.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) ns ns
      (listExpr nat [code u]) (listExpr nat [code v]))
  return mkAppN (mkConst ``Fn.mk) #[logs, a[1]!, a[2]!, a[3]!, a[4]!, listExpr pair res.toList]

/-- Prepare a range of functions using the widths and lengths written in the string. -/
elab "prepare_digits " out:ident src:ident start:num stop:num w:num t:num s:str : command =>
    liftCoreM do
  let fn := mkConst ``Vals
  let mut shape := []
  for str in ← readWords s.getString do
    let [a, b] := str.splitOn "," | throwError "expected pairs"
    shape := shape ++ List.replicate (← readNat b) (← readNat a)
  for j in [start.getNat:stop.getNat] do
    let some val := (← getConstInfo (src.getId ++ .mkSimple s!"u{j}")).value?
      | throwError "no definition"
    let n := (← getCurrNamespace) ++ out.getId ++ .mkSimple s!"p{j}"
    addDef n fn (← proposed val w.getNat t.getNat shape)

/-- Arrange the proposed values in a tree. -/
elab "digits_tree " out:ident n:num : command => liftCoreM do
  let fn := mkConst ``Vals
  let p := (← getCurrNamespace) ++ out.getId
  let a := (Array.range n.getNat).map fun j => mkConst (p ++ .mkSimple s!"p{j}")
  addDef p (mkApp (mkConst ``ITree) fn) (treeE fn a 0 a.size)

end QED.FourLoop.GroupV.LegsB

end
