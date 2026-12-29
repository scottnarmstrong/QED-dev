/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.FourLoop.GroupV.Path.InsertedRows
public import QED.FourLoop.GroupV.Path.NamedValues
public import QED.FourLoop.GroupV.Path.RowPlaces
public meta import QED.FourLoop.GroupV.Path.ChainText

/-!
# The data of rows with inserted values from a text

The command `path_rows "…"` writes the constants that the tests of `InsertedRows` use. Every
constant goes through the kernel with `addDecl`, and nothing has to be trusted here: the tests say
what the constants are. The lines are those of `path_sector` in `SectorText.lean` for blocks,
functions, parameters, lanes, cofactors, labels and stored labels, but the values of the labels are
written with `lanesValueNamed`. There are also

* `f name r b powers`: a cofactor like `i`, but as a constant with this name,
* `s name label functions`: the end of a stored label that is the sum of a row and gets a name,
* `c functions labels…`: a record of the next row with the labels of its functions in their order,
* `r name sum integer powers bits lengthZ lengthE norm classes factors`: the end of a row; the
  classes and the factors have one entry for each group, separated by commas.

The definitions are the parameters `params`, the lanes `laneTable`, the lists `storedLabels` and
`rows`, the table `label` with the labels in the order of `storedLabels`, and the list `incoming`
of those stored values that are not columns.

The command `path_rows_links` proves the equalities of `InsertionTest` about these lists:
`table_eq`, `incoming_eq` and `entries_eq`.

The command `path_rows_places "S₁ S₂ …"` proves `haveValues`: the list `incoming` has the values of
its labels. They must be stored labels of the sectors `S₁`, `S₂`, …, for which `path_chain` has
proved `treeValues`. The tree over these sectors is `sourceTree`, and `ways` has the way to each
label of `incoming`.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- A function that is given by the list of its first values. -/
def tableOf (T : Expr) (a : Array Expr) : CoreM Expr := do
  let some d := a[0]? | throwError "a table without entries"
  return mkApp3 (q "LookupTree" "get") T d (tree T a 0 1)

/-- The type of the records of a row. -/
def partType : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (F "StoredValue") (listType (F "Label"))

/-- The type of the rows. -/
def rowType : Expr := mkConst `QED.FourLoop.GroupV.Path.InsertedRow

/-- An entry of the text. The values of the labels are written with `lanesValueNamed`. -/
def insertedLine (ns : Name) (S : State) : List String → CoreM State
  | ["f", n, r, b, t] => do
    let S' ← labelLine ns S ["i", n, r, b, t]
    S.decl ns n "Cofactor" (← S'.const ns n)
  | "a" :: n :: r => do
    let S ← labelLine ns S ("a" :: n :: r)
    let named (e : Expr) : Option Expr :=
      if e.isConstOf `QED.Algebra.RatCert.Replay.lanesValue then some (pathConst "lanesValueNamed")
      else none
    return { S with loc := S.loc.insert n ((← S.const ns n).replace named) }
  | l => labelLine ns S l

/-- See the head of the file. -/
elab "path_rows " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  let mut labels : Array Expr := #[]
  let mut parts : Array Expr := #[]
  let mut rows : Array Expr := #[]
  for l in entries s.getString do
    match l.splitOn " " with
    | "s" :: n :: r =>
      S ← insertedLine ns S ("t" :: r)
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
      S ← insertedLine ns S ("t" :: L :: r)
      labels := labels.push (← S.const ns L)
    | w => S ← insertedLine ns S w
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

/-- See the head of the file. -/
elab "path_rows_links" : command => liftCoreM do
  let ns ← getCurrNamespace
  let c (n : Name) : Expr := mkConst (ns ++ n)
  let labels := listType (listType (F "Label"))
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (F "StoredValue")
  addEq (ns ++ `table_eq) labels (mkApp2 (pathConst "storedEntries") (c `label) (c `storedLabels))
    (mkApp (pathConst "storedKeys") (c `storedLabels))
  addEq (ns ++ `incoming_eq) (listType pair)
    (mkApp2 (pathConst "incomingPairs") (mkRawNatLit 0) (c `storedLabels)) (c `incoming)
  addEq (ns ++ `entries_eq) labels (mkApp2 (pathConst "insertedEntries") (c `label) (c `rows))
    (mkApp (pathConst "insertedKeys") (c `rows))

/-- See the head of the file. -/
elab "path_rows_places " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let up := ns.getPrefix
  let nat := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) nat (F "StoredValue")
  let common := #["factors", "templates", "changes", "zeroSectors"].map fun n =>
    mkConst (up ++ `Common ++ .mkSimple n)
  let have_ (X : Expr) : Expr := mkAppN (pathConst "HaveValues") (common.push X)
  let entries (n : Name) : CoreM (Array (Nat × Expr)) := do
    (← entriesOf (← valueOf (mkConst n))).mapM fun e => do
      let #[_, _, k, V] := e.getAppArgs | throwError "not a pair: {e}"
      let some k := k.rawNatLit? | throwError "no number in {e}"
      return (k, V)
  let mut T : Std.HashMap Nat (Nat × Nat × Expr) := {}
  let mut trees : Array (Expr × Expr) := #[]
  for l in s.getString.splitOn "\n" do
    for x in l.splitOn " " do
      unless x.isEmpty do
        let S := up ++ .mkSimple x
        let own ← entries (S ++ `exported)
        for (k, V) in own, w in (treeOver (fun a _ => a) own).2 do
          T := T.insert k (trees.size, w.1, V)
        trees := trees.push (mkConst (S ++ `exportedTree), mkConst (S ++ `treeValues))
  let ((t, h), ways) := treeOver (fun a b => (mkApp2 (pathName "ValueTree" "node") a.1 b.1,
    mkAppN (pathName "HaveValues" "node") (common ++ #[a.1, b.1, a.2, b.2]))) trees
  let I ← (← entries (ns ++ `incoming)).mapM fun (k, V) => do
    let some (u, w, V') := T[k]? | throwError "the label {k} is not stored in these sectors"
    unless V' == V do throwError "the label {k} has the values {V} and {V'}"
    let v := ways[u]!
    return mkRawNatLit (v.1 + 2 ^ v.2 * w)
  let incoming := mkConst (ns ++ `incoming)
  addDef (ns ++ `sourceTree) (pathConst "ValueTree") t
  addDef (ns ++ `ways) (listType nat) (listOf nat I)
  addDecl (.thmDecl
    { name := ns ++ `haveValues, levelParams := [], type := have_ incoming,
      value := mkAppN (pathName "HaveValues" "of_ways") (common ++ #[mkConst (ns ++ `sourceTree), h,
        mkConst (ns ++ `ways), incoming,
        mkApp2 (mkConst ``Eq.refl [.succ .zero]) (listType pair) incoming]) })

end QED.FourLoop.GroupV.Path.Text

end
