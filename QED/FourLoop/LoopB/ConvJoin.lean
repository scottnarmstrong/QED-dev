/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ConvText
public meta import QED.FourLoop.LoopB.ConvText

/-!
# One table of patterns from several ones

`conv_join T A B …` makes one search tree `T` from the patterns of the tables `A`, `B`, …, which
`conv_table` has made in other files, and `T_all : T.All`. No pattern is computed or tested again.
The patterns are sorted by their base labels, so the tables may come in any order.
-/

public meta section

namespace QED.FourLoop.LoopB.ConvText

open Lean Elab Command
open QED.DimReg.GaussCert (CvLeaf)

/-- The names of the patterns in a tree, in order. -/
partial def leavesOf (e : Expr) : CoreM (Array Name) := do
  match e.getAppFnArgs with
  | (``CvSet.nil, _) => return #[]
  | (``CvSet.node, #[s, .const l _, t]) => return (← leavesOf s).push l ++ (← leavesOf t)
  | _ => throwError "not a table of patterns"

/-- The base label of a pattern, the first number in its data. -/
def baseNat (l : Name) : CoreM Nat := do
  let some (.defnInfo d) := (← getEnv).find? l | throwError "{l} is not a pattern"
  let e := d.value
  unless e.isAppOf ``CvLeaf.mk do throwError "{l} is not a pattern"
  let some (Expr.lit (.natVal n)) := e.getAppArgs[0]? | throwError "{l} has no base label"
  return n

/-- The tree of the patterns `i, …, j - 1` of the list, and the proof that all are correct. -/
partial def treeOf (a : Array Name) (i j : Nat) : Expr × Expr :=
  if i ≥ j then (mkConst ``CvSet.nil, mkConst ``True.intro) else
    let k := (i + j) / 2
    let (s, hs) := treeOf a i k
    let (t, ht) := treeOf a (k + 1) j
    let l := mkConst a[k]!
    (mkApp3 (mkConst ``CvSet.node) s l t, mkAppN (mkConst ``CvSet.All.node)
      #[s, t, l, hs, mkConst (a[k]!.appendAfter "_ok"), ht])

/-- `conv_join T A B …`: one table from several ones, see the head of the file. -/
elab "conv_join " nm:ident ts:(ppSpace ident)* : command => liftCoreM do
  let nm := (← getCurrNamespace) ++ nm.getId
  let mut a : Array Name := #[]
  for t in ts do
    let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload t)
      | throwErrorAt t "not a table"
    a := a ++ (← leavesOf d.value)
  let b := (← a.mapM fun l => return (← baseNat l, l)).qsort fun x y => x.1 < y.1
  a := b.map (·.2)
  let (t, h) := treeOf a 0 a.size
  addV nm (mkConst ``CvSet) t
  addDecl (.thmDecl
    { name := nm.appendAfter "_all", levelParams := [],
      type := mkApp (mkConst ``CvSet.All) (mkConst nm), value := h })
  logInfo m!"{a.size} patterns"

end QED.FourLoop.LoopB.ConvText

end
