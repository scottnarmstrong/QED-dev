/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.ChangeTest
public meta import QED.FourLoop.GroupV.Rows.DerivativeText
public meta import QED.FourLoop.GroupV.Rows.ChangeTest

/-!
# A reader for the data of the change of the functions

Nothing is computed but the reading of the text, and nothing has to be trusted: the kernel tests the
definitions (`Rows/ChangeTest`). A text that is not in the form described here is an error. The
words are separated by spaces or line breaks, the parts of a word by semicolons, and the
coefficients of a polynomial by commas, the lowest power first.

* `common_denominators C of S.columns "…"`, for a matrix `S` of `stored_matrix`, reads a word for
  each column, a common denominator of its entries. It defines `C : List ColumnData`, the list of
  the pairs of a denominator and a column, and the theorem `C.columns_eq`, that the columns are
  `S.columns`.
* `change_block b rows N functions n width B degree D "…" "…" "…"` reads a word `b,d` for each
  function of the path, the sizes of the numbers in its column (`B`, `D` are those for the leading
  polynomials); a word `i;w;P` for each row `i < N` of the block; and a word `k;q:a;q:a;…` for each
  function `k < n` with multipliers `a`, where `q` is the place of the row in the block. It defines
  `b : ChangeBlock`.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage.Leg.Text QED.FourLoop.LoopB.Passage

/-- The columns with their common denominators, see the head of the file. -/
elab "common_denominators " C:ident " of " S:ident s:str : command => liftCoreM do
  let C := (← getCurrNamespace) ++ C.getId
  let S ← resolveGlobalConstNoOverload S
  let column := listType (prodType natType (mkConst ``MatrixEntry))
  let data := mkConst ``ColumnData
  let columnOf := mkLambda `c .default data
    (mkApp3 (mkConst ``Prod.snd [.zero, .zero]) natType column (.bvar 0))
  let mut l := #[]
  for x in ← readWords s.getString do
    let d ← readNat x
    if d = 0 then throwError "the denominator is zero"
    let c := S ++ .mkSimple s!"r{l.size}"
    unless (← getEnv).contains c do throwError "there is no column {c}"
    l := l.push (pairExpr natType column (mkRawNatLit d) (mkConst c))
  if (← getEnv).contains (S ++ .mkSimple s!"r{l.size}") then
    throwError "there are more than {l.size} columns"
  addDef C (listType data) (listExpr data l.toList)
  -- both sides reduce to the same list
  addDecl <| .thmDecl
    { name := C ++ `columns_eq
      levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (listType column)
        (mkApp4 (mkConst ``List.map [.zero, .zero]) data column columnOf (mkConst C)) (mkConst S)
      value := mkApp2 (mkConst ``Eq.refl [1]) (listType column) (mkConst S) }

/-- A block of rows, see the head of the file. -/
elab "change_block " b:ident " rows " N:num " functions " n:num " width " B:num " degree " D:num
    sizes:str s:str t:str : command => liftCoreM do
  let two := prodType polyType polyType
  let three := prodType natType two
  let mut rows := #[]
  let mut numbers := []
  for x in ← readWords s.getString do
    let [i, w, p] := x.splitOn ";" | throwError "not a row: '{x.take 40}'"
    let i ← readNat i
    numbers := i :: numbers
    rows := rows.push <| pairExpr natType three (mkRawNatLit i) <|
      pairExpr natType two (mkRawNatLit rows.size) <|
        pairExpr polyType polyType (polyExpr (← readPoly w)) (polyExpr (← readPoly p))
  checkNumbers N.getNat numbers.reverse
  let form := prodType natType (listType entryType)
  let mut forms := #[]
  numbers := []
  for x in ← readWords t.getString do
    let k :: l := x.splitOn ";" | throwError "not a function: '{x.take 40}'"
    if l.isEmpty then throwError "no multiplier: '{x.take 40}'"
    let k ← readNat k
    numbers := k :: numbers
    forms := forms.push <| pairExpr natType (listType entryType) (mkRawNatLit k)
      (formExpr (← readEntries rows.size l))
  checkNumbers n.getNat numbers.reverse
  addDef ((← getCurrNamespace) ++ b.getId) (mkConst ``ChangeBlock) <|
    mkApp5 (mkConst ``ChangeBlock.mk) (mkRawNatLit B.getNat) (mkRawNatLit D.getNat)
      (← readSizes n.getNat sizes.getString) (listExpr (prodType natType three) rows.toList)
      (listExpr form forms.toList)

end QED.FourLoop.GroupV.Rows.Text

end
