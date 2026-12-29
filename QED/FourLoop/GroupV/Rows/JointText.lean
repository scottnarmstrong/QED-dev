/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegHead
public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-!
# Stored numbers of the joint of two rows, from a text

Two commands write definitions with finished numbers. Nothing is computed but the reading of the
text, and nothing has to be trusted: the kernel tests the definitions. A list of integers is written
as `a,b,…`, the empty list as `-`. A text that is not of the form described here is an error.

* `stored_polynomial_tree Y "…"` defines `Y : ITree (List ℤ)`, one word for each entry;
* `stored_singular_terms T "…"` defines the table `T : Tab` of the singular terms of a leg, one word
  for each function. A word contains the coefficients of each term, separated by semicolons.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text

/-- A list of integers; `-` is the empty list. -/
def readPolyOrEmpty (s : String) : CoreM (List Int) := if s == "-" then return [] else readPoly s

/-- A stored tree of lists of integers, see the head of the file. -/
elab "stored_polynomial_tree " Y:ident s:str : command => liftCoreM do
  let l ← (← readWords s.getString).mapM fun x => return polyExpr (← readPolyOrEmpty x)
  addDef ((← getCurrNamespace) ++ Y.getId) (mkApp (mkConst ``ITree) polyType)
    (treeE polyType l.toArray 0 l.length)

/-- A stored table of singular terms, see the head of the file. -/
elab "stored_singular_terms " T:ident s:str : command => liftCoreM do
  let terms := listType polyType
  let l ← (← readWords s.getString).mapM fun x => do
    let ps ← (x.splitOn ";").mapM fun y => return polyExpr (← readPolyOrEmpty y)
    return listExpr terms [listExpr polyType ps]
  addDef ((← getCurrNamespace) ++ T.getId) (mkConst ``Tab) (listExpr (listType terms) l)

end QED.FourLoop.GroupV.Rows.Text

end
