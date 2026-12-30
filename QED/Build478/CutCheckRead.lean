/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutCheckCore
public meta import QED.FourLoop.Passage.RowLegText
public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-!
# Reading rows, quotients and steps from texts

The packed quotients are computed here from the quotients; a later test compares them.
-/

public meta section

namespace QED.FourLoop.GroupV.CutCheck

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text

/-- The value for the indices from `a` to `b - 1`: stored at the indices of `l`, else `zero`. -/
partial def sparseTree (t zero : Expr) (l : Array (Nat × Expr)) (a b x y : Nat) : Expr :=
  if y ≤ x then mkApp2 (mkConst ``ITree.leaf) t zero
  else if b ≤ a + 1 then mkApp2 (mkConst ``ITree.leaf) t l[x]!.2
  else if y = x + 1 then
    let i := l[x]!.1
    if a < i then mkApp4 (mkConst ``ITree.node) t (mkRawNatLit i)
      (mkApp2 (mkConst ``ITree.leaf) t zero) (sparseTree t zero l i b x y)
    else mkApp4 (mkConst ``ITree.node) t (mkRawNatLit (i+1)) (sparseTree t zero l a (i+1) x y)
      (mkApp2 (mkConst ``ITree.leaf) t zero)
  else
    let m := (x + y) / 2
    let i := l[m]!.1
    mkApp4 (mkConst ``ITree.node) t (mkRawNatLit i) (sparseTree t zero l a i x m)
      (sparseTree t zero l i b m y)

/-- One list of polynomials for each row: index, denominator and coefficients. -/
abbrev Table := Array (Array (Nat × Nat × List Int))

/-- Read a table: a line `r i` begins the row `i`, the others are `index/denominator:list`. -/
def readTable (path : String) : CoreM Table := do
  let mut T : Table := #[]
  for x in (← IO.FS.lines path) do
    if x.startsWith "r " then
      if (← readNat (x.drop 2).toString) ≠ T.size then throwError "the rows are not in order"
      T := T.push #[]
    else
      let [h, p] := x.splitOn ":" | throwError "bad line"
      let [i, d] := h.splitOn "/" | throwError "bad line"
      let i ← readNat i
      let k := T.size - 1
      if T.isEmpty then throwError "a line before the first row"
      if let some e := T[k]!.back? then if i ≤ e.1 then throwError "the indices do not increase"
      let e := (i, ← readNat d, ← readPoly p)
      T := T.modify k (·.push e)
  return T

/-- The polynomial with a denominator as a term. -/
def fracExpr (d : Nat) (p : List Int) : Expr :=
  mkApp2 (mkConst ``CutRows.FracPoly.mk) (mkRawNatLit d) (polyExpr p)

/-- Define the tree of the rows of a table with `n` columns; each row is a tree of polynomials. -/
elab "cut_table " out:ident n:num path:str : command => liftCoreM do
  let out := (← getCurrNamespace) ++ out.getId
  let T ← readTable path.getString
  let t := mkConst ``CutRows.FracPoly
  let tt := mkApp (mkConst ``ITree) t
  let mut rows := #[]
  for r in T, i in [0:T.size] do
    if let some e := r.back? then if n.getNat ≤ e.1 then throwError "an index is too large"
    let l := r.map fun (i, d, p) => (i, fracExpr d p)
    let nm := out ++ .mkSimple s!"r{i}"
    addDef nm tt (sparseTree t (fracExpr 1 []) l 0 n.getNat 0 l.size)
    rows := rows.push (mkConst nm)
  addDef out (mkApp (mkConst ``ITree) tt) (treeE tt rows 0 rows.size)

/-- The steps of the batches: lines `step row next z d sh K c batch`. -/
def readSteps (path : String) : CoreM (Array (Array (Array Nat))) := do
  let mut B := #[]
  for x in (← IO.FS.lines path) do
    let l := (← (x.splitOn " ").mapM readNat).toArray
    let some b := l[8]? | throwError "bad line"
    if b = B.size then B := B.push #[]
    if b + 1 ≠ B.size then throwError "the batches are not in order"
    B := B.modify b (·.push l)
  return B

/-- The number that belongs to a list of integers, as in `horn`. -/
def hornM (w : Nat) (p : List Int) : Int := p.foldr (fun c z => z * 2 ^ w + c) 0

/-- Define the batches: the lists `S0`, `S1`, … of the steps, the trees `A0`, `A1`, … of the packed
quotients with `w` binary digits, the tree `U` of the bounds, and the list `B` of the batches. -/
elab "cut_batches " w:num n:num steps:str quot:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let w := w.getNat
  let n := n.getNat
  let Bs ← readSteps steps.getString
  let T ← readTable quot.getString
  let nat := mkConst ``Nat
  let mut U := Array.replicate n 1
  let mut names := #[]
  for S in Bs, b in [0:Bs.size] do
    let cap := S.foldl (fun m s => max m s[6]!) 0
    let slot := mkConst ``Slot
    let S' := ns ++ .mkSimple s!"S{b}"
    addDef S' (mkApp (mkConst ``List [.zero]) slot) <| listExpr slot <| S.toList.map fun s =>
      mkAppN (mkConst ``Slot.mk) ((s.extract 0 8).map mkRawNatLit)
    let mut A : Array Nat := Array.replicate n 0
    let mut off := 0
    for s in S do
      let K := s[6]!
      for (j, d, p) in T[s[0]!]! do
        if s[7]! % d ≠ 0 then throwError "a denominator does not divide"
        let g := s[7]! / d
        A := A.modify j (· + (((g * hornM w p) % (2 ^ (w * K) : Nat)).toNat <<< (w * off)))
        U := U.modify j (· + g * p.foldl (fun a c => a + c.natAbs) 0)
      off := off + K + cap + 1
    let A' := ns ++ .mkSimple s!"A{b}"
    addDef A' (mkApp (mkConst ``ITree) nat) (treeE nat (A.map mkRawNatLit) 0 n)
    names := names.push (mkApp3 (mkConst ``Batch.mk) (mkRawNatLit cap) (mkConst S')
      (mkApp2 (mkConst ``ITree.get) nat (mkConst A')))
  addDef (ns ++ `U) (mkApp (mkConst ``ITree) nat) (treeE nat (U.map mkRawNatLit) 0 n)
  let bt := mkConst ``Batch
  addDef (ns ++ `B) (mkApp (mkConst ``List [.zero]) bt) (listExpr bt names.toList)

end QED.FourLoop.GroupV.CutCheck

end
