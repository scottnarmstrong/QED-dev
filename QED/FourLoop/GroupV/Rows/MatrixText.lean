/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
public meta import QED.FourLoop.GroupV.Rows.StoredText

/-!
# A stored matrix from a text

The command `stored_matrix S columns n "…"` writes definitions with finished numbers. Nothing is
computed but the reading of the text, and nothing has to be trusted: the kernel tests the
definitions. A text that is not of the form described here is an error.

The text contains one word for each row, with the entries `i/d:p` separated by semicolons. Here
`i < n` is the number of the column, `d` the denominator, not zero, and `p` are the coefficients of
the numerator, the lowest power first, separated by commas. The numbers of the columns increase in
each row.

The command defines the rows `S.r0`, `S.r1`, …, the list `S` of the rows, in the form of
`QED.FourLoop.GroupV.Rows.MatrixRows`, and the tree `S.tree` with the theorem `S.tree_eq`, that its
entries are the list `S`. `S.columns` is the transposed matrix in the same form.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text

/-- The type of natural numbers. -/
def natType : Expr := mkConst ``Nat

/-- The type of the lists with members of the type `t`. -/
def listType (t : Expr) : Expr := mkApp (mkConst ``List [.zero]) t

/-- The type of pairs. -/
def prodType (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) a b

/-- The pair of `x` and `y`, with the types `a` and `b`. -/
def pairExpr (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y

/-- The type of polynomials, lists of integers. -/
def polyType : Expr := listType (mkConst ``Int)

/-- A polynomial. -/
def polyExpr (p : List Int) : Expr := listExpr (mkConst ``Int) (p.map intExpr)

/-- The coefficients of a polynomial, separated by commas. -/
def readPoly (s : String) : CoreM (List Int) := (s.splitOn ",").mapM readInt

/-- The numbers of a list increase and are smaller than `N`. -/
def checkNumbers (N : Nat) (l : List Nat) : CoreM Unit := do
  let mut last : Option Nat := none
  for i in l do
    if i ≥ N then throwError "the number {i} is not smaller than {N}"
    if let some a := last then if i ≤ a then throwError "the numbers {a}, {i} do not increase"
    last := some i

/-- Defines the list `L` and the tree `L.tree` with the members `l` of the type `t`, and the theorem
`L.tree_eq`, that the entries of the tree are the list. -/
def addListTree (L : Name) (t : Expr) (l : Array Expr) : CoreM Unit := do
  if l.isEmpty then throwError "the list {L} is empty"
  addDef L (listType t) (listExpr t l.toList)
  addDef (L ++ `tree) (mkApp (mkConst ``ITree) t) (treeE t l 0 l.size)
  addTreeEq L (L ++ `tree) t l.size

/-- Defines the rows of a matrix, their list and their tree. -/
def addMatrix (S : Name) (rows : Array (List (Nat × Nat × List Int))) : CoreM Unit := do
  let entry := prodType natType polyType
  let member := prodType natType entry
  let mut names := #[]
  for row in rows do
    let n := S ++ .mkSimple s!"r{names.size}"
    addDef n (listType member) <| listExpr member <| row.map fun (i, d, p) =>
      pairExpr natType entry (mkRawNatLit i)
        (pairExpr natType polyType (mkRawNatLit d) (polyExpr p))
    names := names.push (mkConst n)
  addListTree S (listType member) names

/-- A stored matrix and its columns, see the head of the file. -/
elab "stored_matrix " S:ident " columns " n:num s:str : command => liftCoreM do
  let S := (← getCurrNamespace) ++ S.getId
  let mut rows := #[]
  for x in ← readWords s.getString do
    let row ← (x.splitOn ";").mapM fun y => do
      let [h, p] := y.splitOn ":" | throwError "not an entry: '{y.take 40}'"
      let [i, d] ← (h.splitOn "/").mapM readNat | throwError "not an entry: '{y.take 40}'"
      if d = 0 then throwError "the denominator is zero in '{y.take 40}'"
      return (i, d, ← readPoly p)
    checkNumbers n.getNat (row.map (·.1))
    rows := rows.push row
  addMatrix S rows
  let mut columns : Array (List (Nat × Nat × List Int)) := .replicate n.getNat []
  for row in rows, j in [0:rows.size] do
    for (i, d, p) in row do columns := columns.modify i ((j, d, p) :: ·)
  addMatrix (S ++ `columns) (columns.map List.reverse)

end QED.FourLoop.GroupV.Rows.Text

end
