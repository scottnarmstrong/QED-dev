/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.EliminationText

/-!
# The elimination in a sector in which some relations have a separate test

The command `path_elimination_high "…"` reads the same lines as `path_elimination` of
`EliminationText.lean` and makes the same definitions and theorems. The only difference is
`sources_eq`: the relations of the sector are those of the list `sources`, with those of the list
`highSources` put in at the places `highGaps`.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- The definitions and theorems about the labels that connect a sector with other sectors. -/
def linksHigh (ns : Name) (N : Nat) : CoreM Unit := do
  let nat := mkConst ``Nat
  let label := F "Label"
  let relation := F "Relation"
  let source := F "RelationSource"
  let value := F "StoredValue"
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) nat value
  let stored := mkConst (ns ++ `storedLabels)
  let mut own : Array Expr := #[]
  let mut others : Array Expr := #[]
  for p in ← entriesOf (← valueOf stored) do
    for t in ← entriesOf (← valueOf p) do
      let #[L, V, _] := t.getAppArgs | throwError "not a stored label: {t}"
      let key ← numberIn L 1
      let e := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat value (mkRawNatLit key) V
      if (← numberIn L 0) < N then own := own.push e else
        unless (← numberIn V 0) == 1 && (← numberIn V 2) % 2 ^ 448 == key + 2 ^ 384 do
          others := others.push e
  addDef (ns ++ `exported) (listType pair) (listOf pair own)
  addDef (ns ++ `incoming) (listType pair) (listOf pair others)
  let pairs (f : String) : Expr := mkApp2 (pathConst f) (mkRawNatLit N) stored
  addEq (ns ++ `exported_eq) (listType pair) (pairs "exportedPairs") (mkConst (ns ++ `exported))
  addEq (ns ++ `incoming_eq) (listType pair) (pairs "incomingPairs") (mkConst (ns ++ `incoming))
  let records (l : Expr) : Expr :=
    mkApp4 (mkConst ``List.map [.zero, .zero]) source relation (q "RelationSource" "r") l
  addEq (ns ++ `sources_eq) (listType relation)
    (mkApp2 (mkConst ``List.flatten [.zero]) relation (mkConst (ns ++ `relations)))
    (mkApp4 (mkConst `QED.FourLoop.GroupV.Path.insertAt) relation (mkConst (ns ++ `highGaps))
      (records (mkConst (ns ++ `highSources)))
      (records (mkApp2 (mkConst ``List.flatten [.zero]) source (mkConst (ns ++ `sources)))))
  addEq (ns ++ `table_eq) (listType (listType label))
    (mkApp2 (pathConst "storedEntries") (mkConst (ns ++ `labelTable)) stored)
    (mkApp (pathConst "storedKeys") stored)

/-- See the head of the file. -/
elab "path_elimination_high " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let nat := mkConst ``Nat
  let numbers := listType nat
  let relation := F "Relation"
  let row := mkApp2 (mkConst ``Prod [.zero, .zero]) relation numbers
  let mut T : Std.HashMap Nat Expr := {}
  let mut done : Array (Array Expr) := #[]
  let mut cur : Array Expr := #[]
  for l in entries s.getString do
    match l.splitOn " " with
    | [""] => pure ()
    | ["B"] =>
      unless cur.isEmpty do done := done.push cur
      cur := #[]
    | r :: ops =>
      let some (.defnInfo d) := (← getEnv).find? (ns ++ .mkSimple r) | throwError "unknown {r}"
      let #[p, n, _] := d.value.getAppArgs | throwError "not a relation: {r}"
      T ← termLabelNames n (← termLabelNames p T)
      let o ← ops.toArray.mapM fun x => match (x.splitOn ":").map (·.toNat?) with
        | [some t, some m] => do
          unless t < 65536 do throwError "the number {t} is too large"
          return mkRawNatLit (t + 65536 * m)
        | _ => throwError "cannot read {x}"
      cur := cur.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) relation numbers
        (mkConst (ns ++ .mkSimple r)) (listOf nat o))
    | [] => pure ()
  unless cur.isEmpty do done := done.push cur
  let block := pathConst "RelationBlock"
  let mut bs : Array Expr := #[]
  let mut N := 0
  for b in done do
    let n := ns ++ .mkSimple s!"block{bs.size}"
    addDef n block (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat (listType row)
      (mkRawNatLit b.size) (listOf row b))
    N := N + b.size
    bs := bs.push (mkConst n)
  addDef (ns ++ `blocks) (listType block) (listOf block bs)
  let M := T.fold (fun m i _ => max m (i + 1)) N
  let some d := T[0]? | throwError "no label with the number 0"
  let label := F "Label"
  let table := (Array.range M).map fun i => T[i]?.getD d
  let rec tree (i s : Nat) (fuel : Nat) : Expr := match fuel, table[i]? with
    | k + 1, some v => mkApp3 (mkConst `QED.FourLoop.GroupV.Path.LabelTable.node) v
        (tree (i + s) (2 * s) k) (tree (i + 2 * s) (2 * s) k)
    | _, _ => mkConst `QED.FourLoop.GroupV.Path.LabelTable.nil
  addDef (ns ++ `labelTree) (pathConst "LabelTable") (tree 0 1 64)
  addDef (ns ++ `labelTable) (mkForall `i .default nat label)
    (mkApp (mkConst `QED.FourLoop.GroupV.Path.LabelTable.get) (mkConst (ns ++ `labelTree)))
  addDef (ns ++ `labelCount) nat (mkRawNatLit N)
  addDef (ns ++ `labelBound) nat (mkRawNatLit M)
  let blocks := mkConst (ns ++ `blocks)
  let relations := mkConst (ns ++ `relations)
  addEq (ns ++ `labels_eq) (listType (listType label))
    (mkApp2 (pathConst "relationEntries") (mkConst (ns ++ `labelTable)) relations)
    (mkApp (pathConst "relationKeys") relations)
  let one := mkLambda `b .default block (mkApp4 (mkConst ``List.map [.zero, .zero]) row relation
    (mkApp2 (mkConst ``Prod.fst [.zero, .zero]) relation numbers)
    (mkApp3 (mkConst ``Prod.snd [.zero, .zero]) nat (listType row) (mkBVar 0)))
  addEq (ns ++ `relations_eq) (listType relation)
    (mkApp4 (mkConst ``List.flatMap [.zero, .zero]) block relation one blocks)
    (mkApp2 (mkConst ``List.flatten [.zero]) relation relations)
  linksHigh ns N

end QED.FourLoop.GroupV.Path.Text

end
