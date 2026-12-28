/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedPoint
public import QED.FourLoop.LoopB.SolvedGroupText
public meta import QED.FourLoop.LoopB.SolvedGroupText

/-!
# The rows of the matrix of a solution, from the certificates

* `solved_matrix T V x p`: the rows `T.r0`, `T.r1`, … of the relations in the table `T.rel`, for
  the certificates `V.n`. A row has the open columns of the relation with the values of their
  coefficients at `x` modulo `p`. The function `T.r` gives the row of a number;
* `solved_rows_ok T S x p c k`: the theorems `T.rows_ok0`, `T.rows_ok1`, …, that these rows pass
  their test, in `k` parts. All coefficients are at most `2 ^ c`.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- See the head of the file. -/
elab "solved_matrix " T:ident V:ident x:num p:num : command => liftCoreM do
  let (T, z) ← readBase T
  let V ← realizeGlobalConstNoOverload V
  let col ← digRead z[0]! (← valOf (T ++ `col))
  let box ← readBox V
  let n := mkConst ``Nat
  let t := mkApp (mkConst ``List [.zero]) (prodE n n)
  let mut a : Array Expr := #[]
  for (c, i) in ((← textOf (T ++ `names)).splitOn " ").toArray.zipIdx do
    let r ← readRel V box col c
    let l := (r.l.filter fun u => z[1]! ≤ u.1).map fun u =>
      (u.1 - z[1]!, (u.2.foldr (fun a v => v * (x.getNat : ℤ) + a) 0 % (p.getNat : ℤ)).toNat)
    a := a.push (← defE (T ++ .mkSimple s!"r{i}") t (listE (prodE n n) (l.toList.map pairN)))
  addDef (T ++ `r) (natFun t) (← tabTerm (T ++ `rTab) t (listE (prodE n n) []) a)
  logInfo m!"{a.size} rows"

/-- See the head of the file. -/
elab "solved_rows_ok " T:ident S:ident x:num p:num c:num k:num : command => do
  let m ← liftCoreM do return (← readBase T).2[2]!
  let k := k.getNat
  let id (x : Name) := mkIdentFrom T (T.getId ++ x)
  let num (n : ℕ) := Syntax.mkNumLit (toString n)
  for i in [0:k] do
    let a := m * i / k
    let b := m * (i + 1) / k
    elabCommand (← `(theorem $(id (.mkSimple s!"rows_ok{i}")) : GroupData.rangeAll (fun i =>
      ($S).rowOk (nat_lit $x) (nat_lit $p) (nat_lit $c) $(id `col) ($(id `rel) i) ($(id `r) i))
        (nat_lit $(num a)) (nat_lit $(num (b - a))) = true := by decide +kernel))

end QED.FourLoop.LoopB.NumberB.Text.Solved
