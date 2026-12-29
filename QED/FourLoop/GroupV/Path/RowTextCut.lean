/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.CutGroups
public import QED.FourLoop.GroupV.Path.RowText
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows with inserted values in long lanes from a text

The command `path_rows_cut "…"` reads the same text as `path_rows` in `RowText.lean` and writes the
same constants, with one difference: the values of the labels are written with `lanesValueCut`, the
form of the test `cutInGroup`, in place of `lanesValueNamed`. Every constant goes through the kernel
with `addDecl`, and nothing has to be trusted here: the tests say what the constants are.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- An entry of the text, as `insertedLine`, with the values of the labels as `lanesValueCut`. -/
def cutLine (ns : Name) (S : State) : List String → CoreM State
  | "a" :: n :: r => do
    let S ← insertedLine ns S ("a" :: n :: r)
    let cut (e : Expr) : Option Expr :=
      if e.isConstOf (`QED.FourLoop.GroupV.Path.lanesValueNamed) then
        some (pathConst "lanesValueCut") else none
    return { S with loc := S.loc.insert n ((← S.const ns n).replace cut) }
  | l => insertedLine ns S l

/-- See the head of the file. -/
elab "path_rows_cut " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  let mut labels : Array Expr := #[]
  let mut parts : Array Expr := #[]
  let mut rows : Array Expr := #[]
  for l in entries s.getString do
    match l.splitOn " " with
    | "s" :: n :: r =>
      S ← cutLine ns S ("t" :: r)
      S ← { S with stored := S.stored.pop }.decl ns n "StoredLabel" S.stored.back!
    | "c" :: V :: ls =>
      let L ← ls.toArray.mapM (S.const ns)
      parts := parts.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (F "StoredValue")
        (listType (F "Label")) (← S.const ns V) (listOf (F "Label") L))
    | ["r", n, s, i, p, b, z, e, m, cs, fs] =>
      let c ← tableOf (F "DigitClass") (← (cs.splitOn ",").toArray.mapM (S.const ns))
      let f ← tableOf (F "Cofactor") (← (fs.splitOn ",").toArray.mapM (S.const ns))
      addDef (ns ++ .mkSimple n) rowType
        (mkAppN (mkConst `QED.FourLoop.GroupV.Path.InsertedRow.mk) #[listOf partType parts,
          ← S.const ns s, ← lit i, ← lit p, ← lit b, ← lit z, ← lit e, ← lit m, c, f])
      parts := #[]
      rows := rows.push (mkConst (ns ++ .mkSimple n))
    | "t" :: L :: r =>
      S ← cutLine ns S ("t" :: L :: r)
      labels := labels.push (← S.const ns L)
    | w => S ← cutLine ns S w
  unless S.groups.isEmpty do throwError "values without a label"
  unless parts.isEmpty do throwError "records without a row"
  addDef (ns ++ `laneTable) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) S.lanes)
  many (ns ++ `storedLabels) (F "StoredLabel") S.stored
  many (ns ++ `rows) rowType rows
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (F "StoredValue")
  let mut others : Array Expr := #[]
  for t in S.stored do
    let #[L, V, _] := t.getAppArgs | throwError "not a stored label: {t}"
    let key ← numberIn L 1
    unless (← numberIn V 0) == 1 && (← numberIn V 2) % 2 ^ 448 == key + 2 ^ 384 do
      others := others.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat)
        (F "StoredValue") (mkRawNatLit key) V)
  addDef (ns ++ `incoming) (listType pair) (listOf pair others)
  addDef (ns ++ `label) (mkForall `i .default (mkConst ``Nat) (F "Label"))
    (← tableOf (F "Label") labels)

end QED.FourLoop.GroupV.Path.Text

end
