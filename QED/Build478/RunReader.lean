/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RunB
public meta import QED.FourLoop.GroupV.Path.EliminationText

/-!
# Proposals for intermediate elimination stores

The reader reconstructs packed rows from a sparse list and the given operations.
These numbers are witnesses. Each transition is checked by kernel conversion
against the original full rows of relations.
-/

public meta section
namespace QED.FourLoop.GroupV.Path.FastB
open Lean Elab Command Text
open QED.Algebra.RatCert.Elim

private def storeTree (a : Array Expr) (i s : Nat) : Nat → Expr
  | 0 => mkConst ``Store.nil
  | k+1 => match a[i]? with
    | none => mkConst ``Store.nil
    | some v => mkApp3 (mkConst ``Store.node) v (storeTree a (i+s) (2*s) k)
        (storeTree a (i+2*s) (2*s) k)

private def rowType : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (F "Relation") (listType (mkConst ``Nat))

/-- Read a block in pieces and give names to the proposed stores and the original rows. -/
elab "propose_stores " blockName:ident s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let b ← valueOf (mkConst (ns.getPrefix ++ blockName.getId))
  let rows ← entriesOf (b.getArg! 3)
  let mut values : Array Nat := #[]
  let mut names : Array Expr := #[]
  let mut first := 0
  let mut j := 0
  let mask := ((1 <<< (80*(rows.size+1))) - 1) / ((1 <<< 80) - 1)
  let m := mask * 2147483647
  let h := mask * 1208925819614627027222528
  let reduce := fun x : Nat => (x &&& m) + ((x &&& h) >>> 31)
  for line in (String.join (s.getString.splitOn "\n|")).splitOn "\n" do
    if line == "end" then
      let stop := values.size
      addDef (ns ++ .mkSimple s!"rows{j}") (listType rowType)
        (listOf rowType (rows.extract first stop))
      addDef (ns ++ .mkSimple s!"store{j}") (mkConst ``Store) (storeTree names 0 1 24)
      j := j + 1
      first := stop
    else unless line.isEmpty do
      let i := values.size
      let some r := rows[i]? | throwError "extra row"
      let mut x := i + 1
      for entry in (line.splitOn " ").drop 1 do
        let [k, c] := entry.splitOn "," | throwError "invalid term"
        x := x + ((← nat c) <<< (80*((← nat k)+1)))
      for e in ← entriesOf (r.getArg! 3) do
        let some op := e.rawNatLit? | throwError "expected an operation"
        let some earlier := values[op % 65536]? | throwError "unknown pivot"
        x := x + (op >>> 16) * earlier
      let v := reduce (reduce x)
      let vn := ns ++ .mkSimple s!"pivotValue{i}"
      addDef vn (mkConst ``Nat) (mkRawNatLit v)
      names := names.push (mkConst vn)
      values := values.push v
  unless first == rows.size do throwError "incomplete table"

/-- Check a piece by conversion, leaving the list of further rows arbitrary. -/
elab "verify_piece " i:num fromRow:num toRow:num n:num M:num d:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let j := i.getNat
  let lit := mkRawNatLit
  let fn := mkApp3 (mkConst ``runner) (lit n.getNat) (lit M.getNat) (lit d.getNat)
  let init := if j == 0 then mkConst ``Store.nil else mkConst (ns ++ .mkSimple s!"store{j-1}")
  let a := mkApp3 fn (lit fromRow.getNat) init (mkConst (ns ++ .mkSimple s!"rows{j}"))
  let b := mkApp3 fn (lit toRow.getNat) (mkConst (ns ++ .mkSimple s!"store{j}"))
    (listOf rowType #[])
  let ty := mkForall `tail .default (listType rowType) (mkConst ``Bool)
  addEq (ns ++ .mkSimple s!"verified{j}") ty a b

/-- Check that the pieces, concatenated in their given order, are the entire block. -/
elab "verify_rows " blockName:ident count:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let stop := count.getNat.pred
  let ty := listType rowType
  let mut l := mkConst (ns ++ .mkSimple s!"rows{stop}")
  for i in [:stop] do
    let row := mkConst (ns ++ .mkSimple s!"rows{stop-i-1}")
    l := mkApp3 (mkConst ``List.append [.zero]) rowType row l
  let b := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) (mkConst ``Nat) ty
    (mkConst (ns.getPrefix ++ blockName.getId))
  addEq (ns ++ `rows_eq) ty l b

end QED.FourLoop.GroupV.Path.FastB
end
