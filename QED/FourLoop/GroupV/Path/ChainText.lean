/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ValueTree
public meta import QED.FourLoop.GroupV.Path.EliminationText

/-!
# From sector to sector

The command `path_chain "S₁ S₂ …"` stands in the namespace that contains the namespaces of the
sectors `S₁`, `S₂`, …, and the common relations in `Common`. For each sector in this order it proves
`haveValues`: the stored labels of the sector have their stored values, without an assumption about
other sectors. The labels that the sector takes from others must be stored labels of sectors that
stand before it. They are found in trees: `exportedTree` has the stored labels of a sector at its
leaves, and `treeValues` says that they have their stored values. A sector that already has the
theorem `haveValues` is only used for the later ones. Every theorem goes through the kernel with
`addDecl`.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- A stored label of a sector in the chain. -/
structure Place where
  /-- name of the sector -/
  home : Name
  /-- way to its leaf in the tree of the sector -/
  way : Nat
  /-- stored value -/
  value : Expr

/-- The tree over the entries of `a`, and for each entry the way to it with its length. -/
partial def treeOver {α : Type} [Inhabited α] (node : α → α → α) (a : Array α) :
    α × Array (Nat × Nat) :=
  if a.size ≤ 1 then (a[0]!, #[(0, 0)]) else
    let k := a.size / 2
    let (l, u) := treeOver node (a.extract 0 k)
    let (r, v) := treeOver node (a.extract k a.size)
    (node l r, u.map (fun x => (2 * x.1, x.2 + 1)) ++ v.map fun x => (2 * x.1 + 1, x.2 + 1))

/-- A theorem or constructor of the path. -/
def pathName (s t : String) : Expr :=
  mkConst (`QED.FourLoop.GroupV.Path ++ .mkSimple s ++ .mkSimple t)

/-- The theorem `haveValues` of the sector `s`, and the tree of its stored labels. The table says
for a packed label where it is stored. -/
def chainStep (ns : Name) (s : String) (T : Std.HashMap Nat Place) :
    CoreM (Std.HashMap Nat Place) := do
  let S := ns ++ .mkSimple s
  let nat := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) nat (F "StoredValue")
  let tree := pathConst "ValueTree"
  let common := #["factors", "templates", "changes", "zeroSectors"].map fun n =>
    mkConst (ns ++ `Common ++ .mkSimple n)
  let have_ (X : Expr) : Expr := mkAppN (pathConst "HaveValues") (common.push X)
  let entries (n : Name) : CoreM (Array (Nat × Expr × Expr)) := do
    (← entriesOf (← valueOf (mkConst (S ++ n)))).mapM fun e => do
      let #[_, _, k, V] := e.getAppArgs | throwError "not a pair: {e}"
      let some k := k.rawNatLit? | throwError "no number in {e}"
      return (k, V, e)
  let node (a b : Expr) : Expr := mkApp2 (pathName "ValueTree" "node") a b
  let exported := mkConst (S ++ `exported)
  let incoming := mkConst (S ++ `incoming)
  unless (← getEnv).contains (S ++ `haveValues) do
    let mut homes : Array Name := #[]
    let mut places : Array (Nat × Nat) := #[]
    for (k, V, _) in ← entries `incoming do
      let some P := T[k]? | throwError "{s}: the label {k} is not stored before"
      unless P.value == V do throwError "{s}: the label {k} has the values {V} and {P.value}"
      let u := homes.findIdx (· == P.home)
      if u == homes.size then homes := homes.push P.home
      places := places.push (u, P.way)
    let result := mkConst (S ++ `result)
    let value ← if homes.isEmpty then
        pure (mkAppN (pathName "SectorResult" "haveValues_of_nil") (common ++ #[exported, result]))
      else do
        let ((t, h), ways) := treeOver (fun a b => (node a.1 b.1,
            mkAppN (pathName "HaveValues" "node") (common ++ #[a.1, b.1, a.2, b.2])))
          (homes.map fun n => (mkConst (n ++ `exportedTree), mkConst (n ++ `treeValues)))
        let I := listOf nat (places.map fun p =>
          let w := ways[p.1]!
          mkRawNatLit (w.1 + 2 ^ w.2 * p.2))
        pure (mkAppN (pathName "SectorResult" "haveValues_tree") (common ++ #[exported, incoming,
          result, t, h, I, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (listType pair) incoming]))
    addDecl (.thmDecl
      { name := S ++ `haveValues, levelParams := [], type := have_ exported, value := value })
  let own ← entries `exported
  if own.isEmpty then return T
  let (t, ways) := treeOver node (own.map fun x => mkApp (pathName "ValueTree" "leaf") x.2.2)
  let t' := mkConst (S ++ `exportedTree)
  addDef (S ++ `exportedTree) tree t
  addDecl (.thmDecl
    { name := S ++ `treeValues, levelParams := [],
      type := have_ (mkApp2 (pathName "ValueTree" "entries") t'
        (mkApp (mkConst ``List.nil [.zero]) pair)),
      value := mkAppN (pathName "HaveValues" "tree") (common ++ #[exported,
        mkConst (S ++ `haveValues), t',
        mkApp2 (mkConst ``Eq.refl [.succ .zero]) (listType pair) exported]) })
  let mut T := T
  for (k, V, _) in own, w in ways do T := T.insert k ⟨S, w.1, V⟩
  return T

/-- See the head of the file. -/
elab "path_chain " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut T : Std.HashMap Nat Place := {}
  for l in s.getString.splitOn "\n" do
    for x in l.splitOn " " do
      unless x.isEmpty do T ← chainStep ns x T

end QED.FourLoop.GroupV.Path.Text

end
