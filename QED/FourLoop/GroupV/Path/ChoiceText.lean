/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenTrees
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# The entries of the groups from the data of a file

The command `path_rows_choices G` reads the constants `storedLabels` and `rows` that `path_rows` has
made, and writes for the `G` groups of lanes which labels and which coefficients have an entry in a
group. Nothing has to be trusted here: every constant goes through the kernel, and the tests of
`ChosenEntries` count the entries. The definitions are

* `labelTree`, the stored labels as a tree, and `labelChoice`, the choice of labels in each group,
* `chosenRows`, the rows with their coefficients as trees and with the choices in each group,
* `visited`, the numbers of labels and of coefficients with an entry in each group,

and the theorems `labelTree_eq`, `chosenRows_eq` and `terms_eq` are the equalities of `ChosenTest`.
Each part of a list has a tree of its own, and the balanced tree over these parts is the tree of the
list.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- A tree of items with the choice in each group in which an item has an entry. -/
structure Chosen where
  /-- The tree. -/
  tree : Expr
  /-- The choices of the groups. -/
  choice : Std.HashMap Nat Expr
  /-- The lists whose items are in the tree. -/
  parts : Array Expr := #[]
  /-- The proof that the items of the tree are those of the lists. -/
  proof : Expr := .bvar 0
  deriving Inhabited

/-- The choice of all items. -/
def chooseAll : Expr := pathName "Choice" "all"

/-- The tree with two halves, without proof. -/
def Chosen.join (T : Expr) (x y : Chosen) : Chosen := Id.run do
  let mut c : Std.HashMap Nat Expr := {}
  for (g, a) in x.choice do
    c := c.insert g <| match y.choice[g]? with
      | none => mkApp (pathName "Choice" "left") a
      | some b => if a == chooseAll && b == chooseAll then chooseAll else
          mkApp2 (pathName "Choice" "both") a b
  for (g, b) in y.choice do
    unless x.choice.contains g do c := c.insert g (mkApp (pathName "Choice" "right") b)
  return { tree := mkApp3 (pathName "ItemTree" "node") T x.tree y.tree, choice := c }

/-- The tree over items of the type `T`, each with the groups in which it has an entry. -/
def itemsOver (T : Expr) (a : Array (Expr × Array Nat)) : Chosen :=
  (treeOver (Chosen.join T) (a.map fun x =>
    { tree := mkApp2 (pathName "ItemTree" "leaf") T x.1,
      choice := x.2.foldl (fun c g => c.insert g chooseAll) {} })).1

/-- The tree over trees with proofs. Their lists have entries of the type `P`; the
theorem `node` joins two proofs, and `args` are its first arguments. -/
def joinedOver (T P : Expr) (node : Expr) (args : Array Expr) (a : Array Chosen) : Chosen :=
  (treeOver (fun x y => { Chosen.join T x y with
    parts := x.parts ++ y.parts,
    proof := mkAppN node (args ++ #[x.tree, y.tree, listOf P x.parts, listOf P y.parts, x.proof,
      y.proof]) }) a).1

/-- The choices of all groups as a function. -/
def Chosen.choices (x : Chosen) (G : Nat) : CoreM Expr :=
  tableOf (pathConst "Choice") <| (Array.range G).map fun g =>
    x.choice[g]?.getD (pathName "Choice" "none")

/-- The items of a tree as a list. -/
def itemsOf (T tree : Expr) : Expr :=
  mkApp3 (pathName "ItemTree" "toList") T tree (mkApp (mkConst ``List.nil [.zero]) T)

/-- The groups in which a label has an entry. -/
partial def groupsOf (vs : Expr) (a : Array Nat := #[]) : CoreM (Array Nat) :=
  match vs.getAppFn.constName?, vs.getAppArgs with
  | some ``QED.Algebra.RatCert.Replay.GroupValues.z, _ => return a
  | some ``QED.Algebra.RatCert.Replay.GroupValues.c, #[g, _, _, _, l] => do
    let some g := g.rawNatLit? | throwError "no number: {g}"
    groupsOf l (a.push g)
  | _, _ => throwError "not the values of a label: {vs}"

/-- See the head of the file. -/
elab "path_rows_choices " G:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let G := G.getNat
  let c (n : Name) : Expr := mkConst (ns ++ n)
  let nat := mkConst ``Nat
  let function (n : Name) (T e : Expr) : CoreM Unit := addDef n (mkForall `g .default nat T) e
  let mut visited : Array Nat := .replicate G 0
  let mut groups : Std.HashMap Name (Array Nat) := {}
  let stored := F "StoredLabel"
  let mut labels : Array Chosen := #[]
  for l in ← entriesOf (← valueOf (c `storedLabels)) do
    let mut items : Array (Expr × Array Nat) := #[]
    for s in ← entriesOf (← valueOf l) do
      let L := (← valueOf s).getArg! 0
      let some n := L.constName? | throwError "a label without a name: {L}"
      let a ← groupsOf ((← valueOf L).getArg! 2)
      groups := groups.insert n a
      for g in a do visited := visited.modify g (· + 1)
      items := items.push (s, a)
    let x := itemsOver stored items
    let n := ns ++ `labelTree ++ .mkSimple s!"part{labels.size}"
    let list := listOf (listType stored) #[l]
    addDef n (mkApp (pathConst "ItemTree") stored) x.tree
    addEq (n.appendAfter "_eq") (listType stored) (itemsOf stored (mkConst n))
      (mkApp2 (mkConst ``List.flatten [.zero]) stored list)
    labels := labels.push { x with
      tree := mkConst n, parts := #[l], proof := mkConst (n.appendAfter "_eq") }
  let x := joinedOver stored (listType stored) (pathName "ItemTree" "flatten_node") #[stored] labels
  let addTheorem (n : Name) (t v : Expr) : CoreM Unit :=
    addDecl (.thmDecl { name := n, levelParams := [], type := t, value := v })
  let equal (T a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) T a b
  addDef (ns ++ `labelTree) (mkApp (pathConst "ItemTree") stored) x.tree
  addTheorem (ns ++ `labelTree_eq) (equal (listType stored) (itemsOf stored (c `labelTree))
    (mkApp2 (mkConst ``List.flatten [.zero]) stored (c `storedLabels))) x.proof
  function (ns ++ `labelChoice) (pathConst "Choice") (← x.choices G)
  let value := F "StoredValue"
  let label := F "Label"
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) label nat
  let term := mkApp2 (mkConst ``Prod [.zero, .zero]) value pair
  let terms := mkApp (pathConst "ItemTree") term
  let chosenRow := pathConst "ChosenRow"
  let mut rows : Array (Expr × Expr) := #[]
  for l in ← entriesOf (← valueOf (c `rows)) do
    for W in ← entriesOf (← valueOf l) do
      let some row := W.constName? | throwError "a row without a name: {W}"
      let name := ns ++ `chosenRows ++ .mkSimple row.getString!
      let mut trees : Array Chosen := #[]
      -- the records with their coefficients; a record without coefficients goes with another one
      let mut records : Array (Array Expr × Array (Expr × Array Nat)) := #[]
      let mut empty : Array Expr := #[]
      for p in ← entriesOf ((← valueOf W).getArg! 0) do
        let #[_, _, V, L] := p.getAppArgs | throwError "not a record with labels: {p}"
        let mut items : Array (Expr × Array Nat) := #[]
        for L in ← entriesOf L do
          let some a := L.constName?.bind (groups[·]?) | throwError "not a stored label: {L}"
          for g in a do visited := visited.modify g (· + 1)
          items := items.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) value pair V
            (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) label nat L (mkRawNatLit items.size)), a)
        if !items.isEmpty then
          records := records.push (empty.push p, items)
          empty := #[]
        else if records.isEmpty then empty := empty.push p
        else records := records.modify (records.size - 1) fun r => (r.1.push p, r.2)
      if records.isEmpty then throwError "{row}: no record has coefficients"
      for (parts, items) in records do
        let x := itemsOver term items
        let n := name ++ .mkSimple s!"part{trees.size}"
        addDef n terms x.tree
        addEq (n.appendAfter "_eq") (listType term) (itemsOf term (mkConst n))
          (mkApp (pathConst "rowTerms") (listOf partType parts))
        trees := trees.push { x with
          tree := mkConst n, parts := parts, proof := mkConst (n.appendAfter "_eq") }
      let x := joinedOver term partType (pathName "ItemTree" "rowTerms_node") #[] trees
      addDef name chosenRow (mkApp3 (pathName "ChosenRow" "mk") W x.tree (← x.choices G))
      let r := mkConst name
      addTheorem (name.appendAfter "_eq") (equal (listType term)
          (itemsOf term (mkApp (pathName "ChosenRow" "terms") r))
          (mkApp (pathConst "rowTerms") (mkApp (pathName "InsertedRow" "parts")
            (mkApp (pathName "ChosenRow" "row") r))))
        x.proof
      rows := rows.push (r, mkConst (name.appendAfter "_eq"))
  addDef (ns ++ `chosenRows) (listType chosenRow) (listOf chosenRow (rows.map (·.1)))
  let inserted := pathConst "InsertedRow"
  addEq (ns ++ `chosenRows_eq) (listType inserted)
    (mkApp4 (mkConst ``List.map [.zero, .zero]) chosenRow inserted (pathName "ChosenRow" "row")
      (c `chosenRows))
    (mkApp2 (mkConst ``List.flatten [.zero]) inserted (c `rows))
  let termsOf (f : Expr → Expr) : Expr := mkApp4 (mkConst ``List.map [.zero, .zero]) chosenRow
    (listType term) (mkLambda `r .default chosenRow (f (.bvar 0))) (c `chosenRows)
  let (proof, _) := rows.foldr (fun (r, h) (p, R) =>
      (mkApp4 (pathConst "chosenTerms_cons") r R h p,
        mkApp3 (mkConst ``List.cons [.zero]) chosenRow r R))
    (pathConst "chosenTerms_nil", mkApp (mkConst ``List.nil [.zero]) chosenRow)
  addTheorem (ns ++ `terms_eq) (equal (listType (listType term))
      (termsOf fun r => itemsOf term (mkApp (pathName "ChosenRow" "terms") r))
      (termsOf fun r => mkApp (pathConst "rowTerms") (mkApp (pathName "InsertedRow" "parts")
        (mkApp (pathName "ChosenRow" "row") r)))) proof
  function (ns ++ `visited) nat (← tableOf nat (visited.map mkRawNatLit))

end QED.FourLoop.GroupV.Path.Text

end
