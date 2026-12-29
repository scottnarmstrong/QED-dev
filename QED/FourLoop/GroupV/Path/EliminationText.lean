/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The elimination of a sector from a text

The command `path_elimination "…"` stands in the namespace of a sector, after its data. Each line of
the text is a relation with its operations, `relation t:m t:m …`: the reduced relations with the
numbers `t` in the same block, multiplied by `m`, are added to it. A line `B` begins a block. Every
constant goes through the kernel with `addDecl`, and what cannot be read is an error.

The definitions are `blocks` (the blocks of relations with their operations), `labelTree` and
`labelTable` (the labels in the relations by their numbers), `labelCount` and `labelBound` (the
number of the labels of the sector, and a bound of all numbers of labels), `exported` (packed label
and stored value of the stored labels of the sector) and `incoming` (the same for the labels from
other sectors that are not columns). The theorems `labels_eq`, `relations_eq`, `sources_eq`,
`table_eq`, `exported_eq` and `incoming_eq` are the equalities of `EliminationTest` and `LinkTest`;
in each of them both sides are the same after computation.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command Meta

/-- A constant of the path. -/
def pathConst (s : String) : Expr := mkConst (`QED.FourLoop.GroupV.Path ++ .mkSimple s)

/-- The labels in a list of terms, by their numbers. -/
partial def termLabelNames (e : Expr) (T : Std.HashMap Nat Expr) :
    CoreM (Std.HashMap Nat Expr) := do
  let add (L t : Expr) : CoreM (Std.HashMap Nat Expr) := do
    let some (.defnInfo d) := L.constName?.bind (← getEnv).find? | throwError "not a label: {L}"
    let some id := (d.value.getArg! 0).rawNatLit? | throwError "no number: {L}"
    if let some L' := T[id]? then
      unless L' == L do throwError "{L} and {L'} have the same number"
    termLabelNames t (T.insert id L)
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.z, _ => return T
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.o, #[L, t] => add L t
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.c, #[_, L, t] => add L t
  | _, _ => throwError "not a list of terms: {e}"

/-- Adds the theorem that `a` and `b` are equal, when they are the same after computation. -/
def addEq (n : Name) (t a b : Expr) : CoreM Unit :=
  addDecl (.thmDecl
    { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [.succ .zero]) t a b,
      value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) t a })

/-- The value of a definition; an expression with a constructor is its own value. -/
def valueOf (e : Expr) : CoreM Expr := do
  if let some (.ctorInfo _) := e.getAppFn.constName?.bind (← getEnv).find? then return e
  let some (.defnInfo d) := e.constName?.bind (← getEnv).find? | throwError "no definition: {e}"
  return d.value

/-- The number in a field of a definition. -/
def numberIn (e : Expr) (i : Nat) : CoreM Nat := do
  let some n := ((← valueOf e).getArg! i).rawNatLit? | throwError "no number in {e}"
  return n

/-- The entries of a list. -/
partial def entriesOf (e : Expr) (a : Array Expr := #[]) : CoreM (Array Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``List.nil, _ => return a
  | some ``List.cons, #[_, x, l] => entriesOf l (a.push x)
  | _, _ => throwError "not a list: {e}"

/-- The definitions and theorems about the labels that connect a sector with other sectors. -/
def links (ns : Name) (N : Nat) : CoreM Unit := do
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
  let map (A B f l : Expr) : Expr := mkApp4 (mkConst ``List.map [.zero, .zero]) A B f l
  let maps (A B f l : Expr) : Expr :=
    map (listType A) (listType B) (mkApp3 (mkConst ``List.map [.zero, .zero]) A B f) l
  addEq (ns ++ `sources_eq) (listType (listType relation)) (mkConst (ns ++ `relations))
    (maps source relation (q "RelationSource" "r") (mkConst (ns ++ `sources)))
  addEq (ns ++ `table_eq) (listType (listType label))
    (mkApp2 (pathConst "storedEntries") (mkConst (ns ++ `labelTable)) stored)
    (mkApp (pathConst "storedKeys") stored)

/-- See the head of the file. -/
elab "path_elimination " s:str : command => liftCoreM do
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
  links ns N

end QED.FourLoop.GroupV.Path.Text

end
