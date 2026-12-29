/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LimitRow
public import QED.Algebra.RatCert.MeanFun
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# Rows of polynomials from a text

The commands of this file write rows of the type `LimitRow`. A text has one row in a line. Its words
are separated by spaces, long numbers have the digits of `SectorText`. Every constant goes through
the kernel with `addDecl`; the tests say what the constants are.

* `row_limits "…"`: the constants `row0`, `row1`, … of the type `RowLimit`. The words of a row are
  its number, the integer `g`, the code `C`, the integer and the powers of the denominator, the
  entries and the digits. An entry is `k,w,n`: the column, the bits of a digit and the number of the
  digits. In the constants the bits and the numbers of digits are rounded up to the values in
  `widths` and `lengths`. Then few different shapes occur, and each is computed once.
* `limit_rows R "…"`: the function `R : ℕ → LimitRow`, over a tree of rows. The words of a row are
  the integer and the powers of the denominator, the number `n`, the entries and the digits. Entries
  after the first `n` do not count for `n`. Nothing is rounded.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- The bits of a digit after rounding: all are three modulo five. -/
def widths : List Nat := [3, 8, 13, 23, 33, 48, 68, 98, 133, 173, 218, 263, 303]

/-- The numbers of digits after rounding. -/
def lengths : List Nat := [1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 80, 96, 128, 160]

/-- The first number of a list that is at least `n`. -/
def roundUp (l : List Nat) (n : Nat) : CoreM Nat := match l.find? (n ≤ ·) with
  | some m => pure m
  | none => throwError "too large: {n}"

/-- Digits of `w` bits, the same with `w'` bits and the offset `2 ^ (w' - 1)`, `m` digits in all. -/
def repack (y w n w' m : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:m] do
    let j := m - 1 - i
    let d := if j < n then (y >>> (w * j)) % 1 <<< w + 1 <<< (w' - 1) - 1 <<< (w - 1)
      else 1 <<< (w' - 1)
    r := r <<< w' + d
  return r

/-- A row with the number `n`. The entries are rounded if `b` is true. -/
def rowOf (n : Option Nat) (b : Bool) (K E e x : String) : CoreM Expr := do
  let mut y := join (← (x.splitOn ",").toArray.mapM nat) 0 (x.splitOn ",").length
  let mut h := 0
  let mut o := 0
  let mut ps : Array (Nat × Nat) := #[]
  let l := (semi e).toArray
  for p in [0:l.size] do
    match ← (l[p]!.splitOn ",").mapM nat with
    | [k, w, m] =>
      if w = 0 ∨ k ≥ 65536 ∨ w ≥ 65536 ∨ m ≥ 65536 then throwError "cannot read {l[p]!}"
      let w' ← if b then roundUp widths w else pure w
      let m' ← if b then roundUp lengths m else pure m
      ps := ps.push (w' * m', repack (y % 1 <<< (w * m)) w m w' m')
      y := y >>> (w * m)
      h := h + (k + w' <<< 16 + m' <<< 32 + o <<< 64) <<< (96 * p)
      o := o + w' * m'
    | _ => throwError "cannot read {l[p]!}"
  unless y = 0 do throwError "digits without an entry"
  let z := ps.foldr (fun (b, y) z => z <<< b + y) 0
  return mkAppN (mkConst ``QED.Algebra.RatCert.Replay.LimitRow.mk)
    #[mkRawNatLit (n.getD l.size), mkRawNatLit h, mkRawNatLit z, ← big K, ← big E]

/-- See the head of the file. -/
elab "row_limits " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  for l in s.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | [i, g, C, K, E, e, x] =>
      addDef (ns ++ .mkSimple s!"row{← nat i}") (mkConst ``QED.Algebra.RatCert.Replay.RowLimit)
        (mkApp3 (mkConst ``QED.Algebra.RatCert.Replay.RowLimit.mk) (← rowOf none true K E e x)
          (← big C) (← big g))
    | l => bad l

/-- See the head of the file. -/
elab "limit_rows " n:ident s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let T := mkConst ``QED.Algebra.RatCert.Replay.LimitRow
  let mut a : Array Expr := #[]
  for l in s.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | [K, E, m, e, x] => a := a.push (← rowOf (some (← nat m)) false K E e x)
    | l => bad l
  let zero := mkAppN (mkConst ``QED.Algebra.RatCert.Replay.LimitRow.mk)
    (Array.replicate 5 (mkRawNatLit 0))
  let t := ns ++ n.getId.appendAfter "Tree"
  addDef t (mkApp (F "LookupTree") T) (tree T a 0 1)
  addDef (ns ++ n.getId) (mkForall `i .default (mkConst ``Nat) T)
    (mkApp3 (q "LookupTree" "get") T zero (mkConst t))

/-- `limit_table f n`: the function `f` with the values `row0`, …, `row(n - 1)` of `row_limits`. -/
elab "limit_table " f:ident n:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let T := mkConst ``QED.Algebra.RatCert.Replay.RowLimit
  let a := (Array.range n.getNat).map fun i => mkConst (ns ++ .mkSimple s!"row{i}")
  let t := ns ++ f.getId.appendAfter "Tree"
  addDef t (mkApp (F "LookupTree") T) (tree T a 0 1)
  let zero := mkApp3 (mkConst ``QED.Algebra.RatCert.Replay.RowLimit.mk)
    (mkAppN (mkConst ``QED.Algebra.RatCert.Replay.LimitRow.mk) (Array.replicate 5 (mkRawNatLit 0)))
    (mkRawNatLit 0) (mkRawNatLit 0)
  addDef (ns ++ f.getId) (mkForall `i .default (mkConst ``Nat) T)
    (mkApp3 (q "LookupTree" "get") T zero (mkConst t))

end QED.FourLoop.GroupV.Path.Text

end
