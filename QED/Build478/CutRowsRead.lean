/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsCheck
public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-! # Read sparse rational coefficient lists and denominator and valuation trees -/

public meta section

namespace QED.FourLoop.GroupV.CutRows

open Lean Elab Command
open QED.FourLoop.GroupV.Rows.Text
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text

/-- Add a tree of rational polynomials, with zeros in unlisted positions. -/
elab "cut_frac_tree " out:ident n:num path:str : command => liftCoreM do
  let out := (← getCurrNamespace) ++ out.getId
  let t := mkConst ``FracPoly
  let mut data := Array.replicate n.getNat (mkConst ``FracPoly.zero)
  let raw ← IO.FS.readFile path.getString
  let mut prev : Option Nat := none
  let mut sparse : List Expr := []
  for x in (raw.splitOn "\n").filter (· != "") do
    let [header, payload] := x.splitOn ":" | throwError "bad polynomial record"
    let [index, den] := header.splitOn "/" | throwError "bad polynomial header"
    let i ← readNat index
    let d ← readNat den
    if i ≥ n.getNat || d == 0 || (prev.map (fun p => decide (i ≤ p))).getD false then
      throwError "invalid index or denominator in polynomial record"
    let p ← if payload == "" then pure [] else readPoly payload
    let e := mkApp2 (mkConst ``FracPoly.mk) (mkRawNatLit d) (polyExpr p)
    data := data.set! i e
    sparse := pairExpr natType t (mkRawNatLit i) e :: sparse
    prev := some i
  addDef out (mkApp (mkConst ``ITree) t) (treeE t data 0 data.size)
  let et := prodType natType t
  addDef (out ++ `entries) (listType et) (listExpr et sparse.reverse)

/-- Add a tree of natural numbers, one per line. -/
elab "cut_nat_tree " out:ident n:num path:str : command => liftCoreM do
  let out := (← getCurrNamespace) ++ out.getId
  let t := mkConst ``Nat
  let data ← (← readWords (← IO.FS.readFile path.getString)).mapM readNat
  if data.length != n.getNat then throwError "incorrect number of entries in {path.getString}"
  let ds := (data.map mkRawNatLit).toArray
  addDef out (mkApp (mkConst ``ITree) t) (treeE t ds 0 ds.size)

/-- Read an integer further row with its leading polynomial on the first line. -/
elab "cut_exact_row " out:ident n:num path:str : command => liftCoreM do
  let out := (← getCurrNamespace) ++ out.getId
  let raw ← IO.FS.readFile path.getString
  let head :: tail := (raw.splitOn "\n").filter (· != "") | throwError "empty exact row"
  let lead ← readPoly head
  let mut entries : List (Nat × List Int) := []
  for row in tail do
    let [j,p] := row.splitOn ":" | throwError "bad exact row entry"
    let i ← readNat j
    entries := (i, ← readPoly p) :: entries
  entries := entries.reverse
  checkNumbers n.getNat (entries.map (·.1))
  let et := prodType natType polyType
  let data := listExpr et (entries.map fun (j,p) => pairExpr natType polyType
    (mkRawNatLit j) (polyExpr p))
  addDef out (prodType polyType (listType et))
    (pairExpr polyType (listType et) (polyExpr lead) data)

end QED.FourLoop.GroupV.CutRows
