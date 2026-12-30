/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.EliminationTextHigh

/-!
# Continued lines for the elimination certificate
-/

public meta section
namespace QED.FourLoop.GroupV.Path.FastB
open Lean Elab Command Text

private def splitLinks (ns : Name) (N : Nat) (high : Bool) : CoreM Unit := do
  let nat := mkConst ``Nat
  let label := F "Label"
  let relation := F "Relation"
  let source := F "RelationSource"
  let value := F "StoredValue"
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) nat value
  let stored := mkConst (ns ++ `storedLabels)
  let pairs (f : String) := mkApp2 (pathConst f) (mkRawNatLit N) stored
  addEq (ns ++ `exported_eq) (listType pair) (pairs "exportedPairs") (mkConst (ns ++ `outValues))
  addEq (ns ++ `incoming_eq) (listType pair) (pairs "incomingPairs") (mkConst (ns ++ `inValues))
  let records (l : Expr) : Expr :=
    mkApp4 (mkConst ``List.map [.zero, .zero]) source relation (q "RelationSource" "r") l
  if high then
    addEq (ns ++ `sources_eq) (listType relation)
      (mkApp2 (mkConst ``List.flatten [.zero]) relation (mkConst (ns ++ `relations)))
      (mkApp4 (mkConst `QED.FourLoop.GroupV.Path.insertAt) relation (mkConst (ns ++ `highGaps))
        (records (mkConst (ns ++ `highSources)))
        (records (mkApp2 (mkConst ``List.flatten [.zero]) source (mkConst (ns ++ `sources)))))
  else
    let map (A B f l : Expr) : Expr := mkApp4 (mkConst ``List.map [.zero, .zero]) A B f l
    let maps (A B f l : Expr) : Expr :=
      map (listType A) (listType B) (mkApp3 (mkConst ``List.map [.zero, .zero]) A B f) l
    addEq (ns ++ `sources_eq) (listType (listType relation)) (mkConst (ns ++ `relations))
      (maps source relation (q "RelationSource" "r") (mkConst (ns ++ `sources)))
  addEq (ns ++ `table_eq) (listType (listType label))
    (mkApp2 (pathConst "storedEntries") (mkConst (ns ++ `labelTable)) stored)
    (mkApp (pathConst "storedKeys") stored)

private def readElimination (s : TSyntax `str) (high : Bool) : CoreM Unit := do
  let ns ← getCurrNamespace
  let nat := mkConst ``Nat
  let numbers := listType nat
  let relation := F "Relation"
  let row := mkApp2 (mkConst ``Prod [.zero, .zero]) relation numbers
  let mut T : Std.HashMap Nat Expr := {}
  let mut done : Array (Array Expr) := #[]
  let mut cur : Array Expr := #[]
  for l in (String.join (s.getString.splitOn "\n|")).splitOn "\n" do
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
  splitLinks ns N high

/-- Check the numbered elimination records and their sector interfaces. -/
elab "fast_elimination " s:str : command => liftCoreM (readElimination s false)

/-- Check the elimination including the separate high source records. -/
elab "fast_elimination_high " s:str : command => liftCoreM (readElimination s true)

end QED.FourLoop.GroupV.Path.FastB
end
