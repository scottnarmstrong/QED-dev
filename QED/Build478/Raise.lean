/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.TiltRead
public meta import QED.Build478.Make

/-!
# Prepare multipliers for tests of systems with additional derivative coordinates
-/

public meta section

namespace QED.FourLoop.GroupV.LegsB

open Lean Elab Command QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text

/-- Raise the common precision of the multipliers by the indicated factor.
A few new leading rows have polynomials specified separately. -/
elab "raised_values " out:ident src:ident start:num stop:num rows:num deg:num factor:num
    v:num m:num w:num shape:str extra:str : command => liftCoreM do
  let mut widths := []
  for pair in ← readWords shape.getString do
    let [a,b] := pair.splitOn "," | throwError "expected a digit specification"
    widths := widths ++ List.replicate (← readNat b) (← readNat a)
  let mut swap := []
  for pair in ← readWords (extra.getString.replace "\n" "") do
    let [i,b] := pair.splitOn ":" | throwError "expected index and polynomial"
    swap := (← readNat i, ← readPieces 1000 b) :: swap
  let nat := mkConst ``Nat
  let fn := mkApp (mkConst ``Fn) nat
  let base := 1 <<< v.getNat
  let low := (base / 2 + 1) * (base ^ m.getNat - 1) / (base - 1)
  let scale := factor.getNat
  let mut off := 0
  let mut j := 0
  for a in widths do
    off := off + (((1 <<< (a - 1)) + 1) <<< (v.getNat * j))
    j := j + 1
  let name := (← getCurrNamespace) ++ out.getId
  for i in [start.getNat:stop.getNat] do
    let x ← match swap.lookup i with
      | some x => pure x
      | none => do
        let some val := (← getConstInfo (src.getId ++ .mkSimple s!"u{i % rows.getNat}")).value?
          | throwError "missing polynomial"
        let .lit (.natVal bits) := val.getAppArgs[5]! | throwError "expected digits"
        let mut y := 0
        let mut k := 0
        let mut r := bits
        for a in widths do
          y := y + ((r % (1 <<< a)) <<< k)
          k := k + v.getNat
          r := r >>> a
        pure (low + y * scale - off * scale)
    let f := mkAppN (mkConst ``Fn.mk) #[nat, mkRawNatLit 0, mkRawNatLit (deg.getNat + 1),
      listExpr nat [], mkRawNatLit 1, mkRawNatLit x]
    addDef (name ++ .mkSimple s!"u{i}") fn f
    let t ← proposed f w.getNat 1 (List.replicate m.getNat v.getNat)
    addDef (name ++ .mkSimple s!"p{i}") (mkConst ``Vals) t
    let _ ← getConstInfo (name ++ .mkSimple s!"p{i}")

/-- Make the two trees for checking the proposal. -/
elab "raised_trees " out:ident n:num : command => liftCoreM do
  let name := (← getCurrNamespace) ++ out.getId
  for (s,t) in [("u",mkApp (mkConst ``Fn) (mkConst ``Nat)),("p",mkConst ``Vals)] do
    let a := (Array.range n.getNat).map fun i => mkConst (name ++ .mkSimple s!"{s}{i}")
    addDef (name ++ .mkSimple s) (mkApp (mkConst ``ITree) t) (treeE t a 0 a.size)

end QED.FourLoop.GroupV.LegsB

end
