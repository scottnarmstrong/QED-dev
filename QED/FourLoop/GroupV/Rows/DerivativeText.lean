/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.DerivativeRows
public meta import QED.FourLoop.GroupV.Rows.MatrixText
public meta import QED.FourLoop.GroupV.Rows.DerivativeRows

/-!
# A reader for the rows of the derivatives and their steps

Nothing is computed but the reading of the text, and nothing has to be trusted: the kernel tests the
definitions (`Rows/DerivativeRows`). A text that is not in the form described here is an error. The
words are separated by spaces or line breaks, the parts of a word by semicolons, and the
coefficients of a polynomial by commas, the lowest power first.

* `derivative_rows R functions N used m "…"` reads a word `i,k,d,e;lead;j:g;j:g;…` for each row
  `lead * theta^k G i = ∑ g * H j`, with increasing `j < N`. For `k = 0` the number `d` is a common
  denominator of the entries of the matrix in the test, and `e = 0`; for `k > 0` the row is the end
  of the step `e` of the group `d`. The command defines the rows `R.x0`, `R.x1`, … , their number
  `R.count`, the trees `R.row` of the rows and `R.tag` of the numbers `i`, `k`, `d`, `e`, the list
  `R.used` of the first `m` rows, and the theorem `R.used_eq`, that `R.used` contains the first `m`
  entries of `R.row`. The other rows are only needed as beginnings of steps.
* `derivative_steps S functions N width B degree D "…" "…"` reads a word `b,d` for each function,
  the sizes of the numbers in the column of this function (`B`, `D` are those for the leading
  polynomials), and a word `a,b;U;W;g;j:cof;j:cof;…` for each step from the row `a` to the row `b`.
  It defines the group `S` in the form of `DerivativeRows.groups`.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.LoopB.Passage

/-- The type of the entries of a form: a number and a polynomial. -/
def entryType : Expr := prodType natType polyType

/-- An entry of a form. -/
def entryExpr (p : Nat × List Int) : Expr :=
  pairExpr natType polyType (mkRawNatLit p.1) (polyExpr p.2)

/-- A form. -/
def formExpr (l : List (Nat × List Int)) : Expr := listExpr entryType (l.map entryExpr)

/-- The parts `j:p` of a word, with increasing numbers `j < N`. -/
def readEntries (N : Nat) (l : List String) : CoreM (List (Nat × List Int)) := do
  let r ← l.mapM fun y => do
    let [j, p] := y.splitOn ":" | throwError "not an entry: '{y.take 40}'"
    return (← readNat j, ← readPoly p)
  checkNumbers N (r.map (·.1))
  return r

/-- A word `b,d` for each of `n` columns. -/
def readSizes (n : Nat) (s : String) : CoreM Expr := do
  let l ← (← readWords s).mapM fun x => do
    let [b, d] ← (x.splitOn ",").mapM readNat | throwError "not two numbers: '{x.take 40}'"
    return pairExpr natType natType (mkRawNatLit b) (mkRawNatLit d)
  unless l.length = n do throwError "{l.length} sizes for {n} columns"
  return listExpr (prodType natType natType) l

/-- The rows of the derivatives, see the head of the file. -/
elab "derivative_rows " R:ident " functions " N:num " used " m:num s:str : command =>
  liftCoreM do
    let R := (← getCurrNamespace) ++ R.getId
    let further := mkConst ``Further
    let pair := prodType natType natType
    let triple := prodType natType pair
    let mut rows := #[]
    let mut tags := #[]
    for x in ← readWords s.getString do
      let t := rows.size
      let head :: lead :: l := x.splitOn ";" | throwError "row {t} has no leading polynomial"
      let [i, k, d, e] ← (head.splitOn ",").mapM readNat | throwError "wrong numbers in row {t}"
      let n := R ++ .mkSimple s!"x{t}"
      addDef n further <| pairExpr polyType (listType entryType) (polyExpr (← readPoly lead))
        (formExpr (← readEntries N.getNat l))
      rows := rows.push (mkConst n)
      tags := tags.push <| pairExpr natType triple (mkRawNatLit i) <|
        pairExpr natType pair (mkRawNatLit k) <|
          pairExpr natType natType (mkRawNatLit d) (mkRawNatLit e)
    let m := m.getNat
    if rows.size < m then throwError "there are only {rows.size} rows"
    let tag := prodType natType triple
    addDef (R ++ `count) natType (mkRawNatLit rows.size)
    addDef (R ++ `row) (mkApp (mkConst ``ITree) further) (treeE further rows 0 rows.size)
    addDef (R ++ `tag) (mkApp (mkConst ``ITree) tag) (treeE tag tags 0 tags.size)
    let used := mkConst (R ++ `used)
    addDef (R ++ `used) (listType further) (listExpr further (rows.toList.take m))
    -- both sides reduce to the same list
    addDecl <| .thmDecl
      { name := R ++ `used_eq
        levelParams := []
        type := mkApp3 (mkConst ``Eq [1]) (listType further) (mkApp4
          (mkConst ``List.map [.zero, .zero]) natType further
          (mkApp2 (mkConst ``ITree.get) further (mkConst (R ++ `row)))
          (mkApp (mkConst ``List.range) (mkNatLit m))) used
        value := mkApp2 (mkConst ``Eq.refl [1]) (listType further) used }

/-- A group of steps, see the head of the file. -/
elab "derivative_steps " S:ident " functions " N:num " width " B:num " degree " D:num
    sizes:str s:str : command => liftCoreM do
  let step := mkConst ``DerivativeStep
  let mut steps := #[]
  let mut forms : Array (List (Nat × List Int)) := .replicate N.getNat []
  for x in ← readWords s.getString do
    let q := steps.size
    let head :: u :: w :: g :: l := x.splitOn ";" | throwError "step {q} is not complete"
    let [a, b] ← (head.splitOn ",").mapM readNat | throwError "wrong numbers in step {q}"
    steps := steps.push <| mkAppN (mkConst ``DerivativeStep.mk) #[mkRawNatLit a, mkRawNatLit b,
      polyExpr (← readPoly u), polyExpr (← readPoly w), polyExpr (← readPoly g)]
    for (j, p) in ← readEntries N.getNat l do forms := forms.modify j ((q, p) :: ·)
  let form := prodType natType (listType entryType)
  let cofactors := (forms.toList.zipIdx.filter (!·.1.isEmpty)).map fun (l, j) =>
    pairExpr natType (listType entryType) (mkRawNatLit j) (formExpr l.reverse)
  let type1 := prodType (listType step) (listType form)
  let type2 := prodType (listType (prodType natType natType)) type1
  let type3 := prodType natType type2
  addDef ((← getCurrNamespace) ++ S.getId) (prodType natType type3) <|
    pairExpr natType type3 (mkRawNatLit B.getNat) <|
      pairExpr natType type2 (mkRawNatLit D.getNat) <|
        pairExpr (listType (prodType natType natType)) type1
          (← readSizes N.getNat sizes.getString) <|
            pairExpr (listType step) (listType form) (listExpr step steps.toList)
              (listExpr form cofactors)

end QED.FourLoop.GroupV.Rows.Text

end
