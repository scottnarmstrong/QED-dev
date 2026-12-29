/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.RowProducts
public import QED.Algebra.RatCert.MeanFun
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# A change of columns and the rows for its products from a text

The commands of this file write the data of the test `checkProducts`. A text has one item in a line.
Its words are separated by spaces, long numbers have the digits of `SectorText`. Every constant goes
through the kernel with `addDecl`; the tests say what the constants are.

* `column_group G k n s "…"`: the group `G` of the columns `k, …, k + n - 1` with the power `s` of
  `d - 4` in the denominator. The words of a line are a label, the entries and their digits; the
  labels are increasing. An entry is `u,o,a,z,b`: the column in the group, the first power and the
  number of powers of `d - 4`, the number of powers of `z`, the bits of a digit. In the text a digit
  `x` stands for `x - 2 ^ (b - 1)`; in the constant each digit has 432 bits and the offset `2 ^ 431`.
* `product_rows "…"`: the constants `row0`, `row1`, … of the type `ProductRow`. The words of a line
  are the number of the row, the integer and the powers of the common denominator, the tree of the
  cofactors, the nodes of the entries and the power of `d - 4`. The numerators are
  `RowValues.row0`, `RowValues.row1`, ….
* `product_table f n`: the function `f` with the values `row0`, …, `row(n - 1)`.
* `number_table f "…"`: the function `f : ℕ → ℕ` with the numbers of the text as its values.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- `z` digits with `b` bits: the same digits with 432 bits, the offset is `2 ^ 431`. -/
def widen (b z y : Nat) : Nat := Id.run do
  let h := 1 <<< 431 - 1 <<< (b - 1)
  let m := 1 <<< b
  let mut r := 0
  for i in [0:z] do
    r := r <<< 432 + ((y >>> (b * (z - 1 - i))) % m + h)
  return r

/-- The search tree over the items `i, …, j - 1` of an increasing list of labels. -/
def searchTree (l : Array (Nat × Expr)) (i j : Nat) : Nat → Expr
  | 0 => q "ColumnRows" "z"
  | n + 1 => if j ≤ i then q "ColumnRows" "z" else
    let m := (i + j) / 2
    match l[m]? with
    | none => q "ColumnRows" "z"
    | some (k, p) => mkApp4 (q "ColumnRows" "c") (mkRawNatLit k) p (searchTree l i m n)
        (searchTree l (m + 1) j n)

/-- See the head of the file. -/
elab "column_group " G:ident k:num n:num s:num t:str : command => liftCoreM do
  let ns ← getCurrNamespace
  -- the number that is different for all numbers of all groups
  let mut c := k.getNat <<< 32
  let mut rows : Array (Nat × Expr) := #[]
  for l in t.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | [j, e, x] =>
      let l ← (x.splitOn ",").toArray.mapM nat
      let mut y := join l 0 l.size
      let mut es : Array (Array Expr) := #[]
      for w in semi e do
        match ← (w.splitOn ",").mapM nat with
        | [u, o, a, z, b] =>
          if b = 0 ∨ 432 < b then throwError "cannot read {w}"
          let mut v := q "OrderList" "z"
          for i in [0:a] do
            c := c + 1
            v := mkApp3 (q "OrderList" "c") (mkRawNatLit c)
              (mkRawNatLit (widen b z ((y >>> (b * z * (a - 1 - i))) % 1 <<< (b * z)))) v
          y := y >>> (b * z * a)
          es := es.push #[mkRawNatLit u, mkRawNatLit o, mkRawNatLit a, mkRawNatLit z, v]
        | _ => throwError "cannot read {w}"
      unless y = 0 do throwError "digits without an entry"
      rows := rows.push (← nat j, es.foldr (fun v l => mkApp (mkAppN (q "ColumnParts" "c") v) l)
        (q "ColumnParts" "z"))
    | l => bad l
  addDef (ns ++ G.getId) (F "ColumnGroup") (mkApp4 (q "ColumnGroup" "mk") (mkRawNatLit k.getNat)
    (mkRawNatLit n.getNat) (mkRawNatLit s.getNat) (searchTree rows 0 rows.size 40))

/-- See the head of the file. -/
elab "product_rows " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  for l in s.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | [i, K, E, T, C, m] =>
      let n := Name.mkSimple s!"row{← nat i}"
      addDef (ns ++ n) (F "ProductRow") (mkAppN (q "ProductRow" "mk")
        #[mkConst (ns.getPrefix ++ `RowValues ++ n), ← big K, ← big E, ← big T, ← big C, ← lit m])
    | l => bad l

/-- See the head of the file. -/
elab "product_table " f:ident n:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let T := F "ProductRow"
  let a := (Array.range n.getNat).map fun i => mkConst (ns ++ .mkSimple s!"row{i}")
  let t := ns ++ f.getId.appendAfter "Tree"
  addDef t (mkApp (F "LookupTree") T) (tree T a 0 1)
  addDef (ns ++ f.getId) (mkForall `i .default (mkConst ``Nat) T)
    (mkApp3 (q "LookupTree" "get") T (mkConst (ns ++ `row0)) (mkConst t))

/-- See the head of the file. -/
elab "number_table " f:ident s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let T := mkConst ``Nat
  let a ← ((s.getString.split Char.isWhitespace).toArray.filter (·.toString ≠ "")).mapM
    fun w => lit w.toString
  let t := ns ++ f.getId.appendAfter "Tree"
  addDef t (mkApp (F "LookupTree") T) (tree T a 0 1)
  addDef (ns ++ f.getId) (mkForall `i .default T T)
    (mkApp3 (q "LookupTree" "get") T (mkRawNatLit 0) (mkConst t))

end QED.FourLoop.GroupV.Path.Text

end
