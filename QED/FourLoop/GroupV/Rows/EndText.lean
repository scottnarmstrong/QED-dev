/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndLeg
public meta import QED.FourLoop.GroupV.Rows.MatrixText
public meta import QED.FourLoop.Passage.RowEndLeg

/-!
# A reader for the numbers at an end of a row

The commands write definitions with finished numbers. Nothing is computed but the reading of the
text, and nothing has to be trusted: the kernel tests the definitions
(`QED.FourLoop.GroupV.Rows.EndTest`, `QED.FourLoop.GroupV.Rows.BoundTest`). A text that is not in
the form described here is an error. The words are separated by spaces or line breaks.

* `stored_integers F count N "…"` defines the tree `F` of `N` integers, one word for each.
* `stored_pairs F count N "…"` defines the tree `F` of `N` pairs of natural numbers, with one word
  `a,b` for each.
* `stored_marks F count N "…"` defines the tree `F` with `N` entries, which are `true` for the
  numbers in the text and `false` else. The numbers increase.
* `end_weights E denominator D count N "…" values "…"` defines `E : EndData`, the weights of `N`
  further rows with the common denominator `D`. The first text has one word `o;p;q;…` for each row:
  the first exponent `o` and the coefficients `p`, `q`, …, lists of integers separated by commas,
  one list for each power of the logarithm (nothing for an empty list); the word `0` stands for no
  weight. The second text has
  the words `j,c`: the coefficient `c` gives the limit of the function `j`. The second text may be
  missing.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text

/-- Defines the tree `F` with the `N` entries `l` of the type `t`. -/
def addTree (F : Name) (t : Expr) (N : Nat) (l : List Expr) : CoreM Unit := do
  unless l.length = N ∧ 0 < N do throwError "{l.length} entries instead of {N}"
  addDef ((← getCurrNamespace) ++ F) (mkApp (mkConst ``ITree) t) (treeE t l.toArray 0 N)

/-- A tree of integers, see the head of the file. -/
elab "stored_integers " F:ident " count " N:num s:str : command => liftCoreM do
  addTree F.getId (mkConst ``Int) N.getNat
    (← (← readWords s.getString).mapM fun x => return intExpr (← readInt x))

/-- A tree of pairs, see the head of the file. -/
elab "stored_pairs " F:ident " count " N:num s:str : command => liftCoreM do
  let l ← (← readWords s.getString).mapM fun x => do
    let [a, b] ← (x.splitOn ",").mapM readNat | throwError "not two numbers: '{x.take 40}'"
    return pairExpr natType natType (mkRawNatLit a) (mkRawNatLit b)
  addTree F.getId (prodType natType natType) N.getNat l

/-- A tree of truth values, see the head of the file. -/
elab "stored_marks " F:ident " count " N:num s:str : command => liftCoreM do
  let l ← (← readWords s.getString).mapM readNat
  checkNumbers N.getNat l
  addTree F.getId (mkConst ``Bool) N.getNat <| (List.range N.getNat).map fun j =>
    mkConst (if l.contains j then ``Bool.true else ``Bool.false)

/-- Defines the numbers `E : EndData` from the text `s` with the weights and the words `v` with
the values. -/
def addEndData (E : Name) (D N : Nat) (s : String) (v : List String) : CoreM Unit := do
  let E := (← getCurrNamespace) ++ E
  let weight := prodType natType (listType polyType)
  let mut l := #[]
  for x in ← readWords s do
    let o :: p := x.splitOn ";" | throwError "the weight {l.size} is empty"
    let n := E ++ .mkSimple s!"w{l.size}"
    let p ← p.mapM fun q => if q = "" then pure [] else readPoly q
    addDef n (mkConst ``Weight) <| pairExpr natType (listType polyType) (mkRawNatLit (← readNat o))
      (listExpr polyType (p.map polyExpr))
    l := l.push (mkConst n)
  unless l.size = N do throwError "{l.size} weights instead of {N}"
  let values ← v.mapM fun x => do
    let [j, c] := x.splitOn "," | throwError "not two numbers: '{x.take 40}'"
    return pairExpr natType (mkConst ``Int) (mkRawNatLit (← readNat j)) (intExpr (← readInt c))
  addDef E (mkConst ``EndData) <| mkAppN (mkConst ``EndData.mk) #[mkRawNatLit D,
    listExpr weight l.toList, listExpr (prodType natType (mkConst ``Int)) values]

/-- The weights of the further rows, see the head of the file. -/
elab "end_weights " E:ident " denominator " D:num " count " N:num s:str : command =>
  liftCoreM <| addEndData E.getId D.getNat N.getNat s.getString []

/-- The weights of the further rows and the values, see the head of the file. -/
elab "end_weights " E:ident " denominator " D:num " count " N:num s:str " values " v:str :
    command => liftCoreM do
  addEndData E.getId D.getNat N.getNat s.getString (← readWords v.getString)

end QED.FourLoop.GroupV.Rows.Text

end
