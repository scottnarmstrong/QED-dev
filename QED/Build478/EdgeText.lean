/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ValueTree
public meta import QED.FourLoop.GroupV.Path.ChainText

/-!
# Reading export trees and paths

The tree and paths are data. Their two list equalities are separate proof obligations.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FastEdges

open Lean Elab Command Text

/-- Read a nonempty list of pairs as a balanced tree, preserving the order of its leaves. -/
elab "edge_tree " name:ident " from " source:ident " count " n:num : command =>
  liftTermElabM do
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let mut rest ← Text.valueOf (mkConst src)
    let mut leaves := #[]
    for _ in [:n.getNat] do
      let e ← Meta.whnf rest
      unless e.isAppOfArity ``List.cons 3 do throwError "expected another export"
      leaves := leaves.push (mkApp (mkConst ``ValueTree.leaf) (e.getArg! 1))
      rest := e.getArg! 2
    unless (← Meta.whnf rest).isAppOf ``List.nil do throwError "extra exports"
    if leaves.isEmpty then throwError "an export tree needs at least one leaf"
    let (t, _) := treeOver (mkApp2 (mkConst ``ValueTree.node)) leaves
    addDef ((← getCurrNamespace) ++ name.getId) (mkConst ``ValueTree) t

/-- A space or newline separates the natural numbers in a list of paths. -/
elab "edge_paths " name:ident s:str : command => liftCoreM do
  let words := ((s.getString.replace "\n" " ").splitOn " ").filter (!·.isEmpty)
  let xs ← words.toArray.mapM Text.lit
  let nat := mkConst ``Nat
  let value := listOf nat xs
  Text.addDef ((← getCurrNamespace) ++ name.getId) (listType nat) value

end QED.FourLoop.GroupV.Path.FastEdges

end
