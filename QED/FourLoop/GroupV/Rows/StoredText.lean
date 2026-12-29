/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
public meta import QED.FourLoop.Passage.RowLegText

/-!
# Stored numbers of a leg and of a system, from a text

Three commands write definitions with finished numbers. Nothing is computed but the reading of the
text, and nothing has to be trusted: the kernel tests the definitions. A text that is not of the
form described here is an error.

* `stored_polys F width w degree D "…"` defines `F.u0`, `F.u1`, … and the tree `F.U : ITree (Fn ℕ)`
  for a leg at finite `x`. The text contains one word for each function: the pieces of the stored
  number of its polynomials, `w` binary digits each, in decimal digits, the lowest first, separated
  by commas. The exponents of the functions are `0` and `D + 1`.
* `stored_polys F width w "…"` is the same for the last leg. Here the two exponents of the function
  stand before the pieces, as in `2:15:…`.
* `stored_columns S "…"` defines the columns `S.c0`, `S.c1`, … of a system and the list
  `S.all : List Col`. The text contains one word for each column: the coefficients of the leading
  polynomial, and for each entry its number, a colon and its coefficients. The parts are separated
  by semicolons, the coefficients by commas. For a fast access to one column there is the tree
  `S.tree : ITree Col`, with the theorem `S.tree_eq`: the entries of the tree are the list `S.all`.
* `stored_numbers F width w "…"` defines `F : List ℕ`. The text contains one word for each number:
  its pieces, as for the polynomials.

The texts are long. For this reason only compiled functions of the core library, `String.splitOn`
and `String.toNat?`, go through the characters: a function that is written here is interpreted, and
takes much more time.
-/

public meta section

namespace QED.FourLoop.GroupV.Rows.Text

open Lean Elab Command
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text

/-- A number in decimal digits. -/
def readNat (s : String) : CoreM Nat := do
  let some n := s.toNat? | throwError "not a number: '{s.take 60}'"
  return n

/-- A number in decimal digits, with or without a minus sign. -/
def readInt (s : String) : CoreM Int := do
  if s.startsWith "-" then
    let n ← readNat (s.drop 1).toString
    if n = 0 then throwError "zero with a minus sign"
    return -(n : Int)
  return (← readNat s : Nat)

/-- The number with the pieces `l a`, …, `l (b - 1)` of `w` binary digits. -/
partial def join (w : Nat) (l : Array Nat) (a b : Nat) : Nat :=
  if b ≤ a + 1 then l[a]! else
    let m := (a + b) / 2
    join w l a m + (join w l m b) <<< (w * (m - a))

/-- The number whose pieces of `w` binary digits are separated by commas. -/
def readPieces (w : Nat) (s : String) : CoreM Nat := do
  let p := (← (s.splitOn ",").mapM readNat).toArray
  if p.any (2 ^ w ≤ ·) then throwError "a piece has more than {w} binary digits"
  return join w p 0 p.size

/-- The words of a text, separated by spaces or line breaks. A text without words is an error, and
an underscore, which `String.toNat?` would allow between digits. -/
def readWords (s : String) : CoreM (List String) := do
  if (s.splitOn "_").length ≠ 1 then throwError "the text contains an underscore"
  let l := ((s.splitOn "\n").flatMap (·.splitOn " ")).filter (· != "")
  if l.isEmpty then throwError "the text is empty"
  return l

/-- A list with the members `l` of the type `t`. -/
def listExpr (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) t a b)
    (mkApp (mkConst ``List.nil [.zero]) t)

/-- An integer. -/
def intExpr (z : Int) : Expr := match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Adds the theorem `T_eq`, that the entries of the tree `T` are the list `L` with `n` members of
the type `t`. Both sides reduce to the same list, so the proof is `Eq.refl`. -/
def addTreeEq (L T : Name) (t : Expr) (n : Nat) : CoreM Unit := do
  let list := mkApp (mkConst ``List [.zero]) t
  addDecl <| .thmDecl
    { name := T.appendAfter "_eq"
      levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) list (mkApp4 (mkConst ``List.map [.zero, .zero])
        (mkConst ``Nat) t (mkApp2 (mkConst ``ITree.get) t (mkConst T))
        (mkApp (mkConst ``List.range) (mkNatLit n))) (mkConst L)
      value := mkApp2 (mkConst ``Eq.refl [1]) list (mkConst L) }

/-- Defines the stored polynomials of a leg. If `degree` is given, the exponents of all functions
are `0` and `degree + 1`; else they stand in the text. -/
def addPolys (F : Name) (w : Nat) (degree : Option Nat) (s : String) : CoreM Unit := do
  let F := (← getCurrNamespace) ++ F
  let nat := mkConst ``Nat
  let fn := mkApp (mkConst ``Fn) nat
  let mut l := #[]
  for x in ← readWords s do
    let (a, q, x) ← match degree, x.splitOn ":" with
      | some D, [x] => pure (0, D + 1, x)
      | none, [a, q, x] => pure (← readNat a, ← readNat q, x)
      | _, _ => throwError "wrong exponents of the function {l.size}"
    let n := F ++ .mkSimple s!"u{l.size}"
    addDef n fn <| mkAppN (mkConst ``Fn.mk) #[nat, mkRawNatLit a, mkRawNatLit q,
      mkApp (mkConst ``List.nil [.zero]) nat, mkRawNatLit 1, mkRawNatLit (← readPieces w x)]
    l := l.push (mkConst n)
  addDef (F ++ `U) (mkApp (mkConst ``ITree) fn) (treeE fn l 0 l.size)

/-- The stored polynomials of a leg at finite `x`, see the head of the file. -/
elab "stored_polys " F:ident " width " w:num " degree " D:num s:str : command =>
  liftCoreM <| addPolys F.getId w.getNat (some D.getNat) s.getString

/-- The stored polynomials of the last leg, see the head of the file. -/
elab "stored_polys " F:ident " width " w:num s:str : command =>
  liftCoreM <| addPolys F.getId w.getNat none s.getString

/-- The stored columns of a system, see the head of the file. -/
elab "stored_columns " S:ident s:str : command => liftCoreM do
  let S := (← getCurrNamespace) ++ S.getId
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  let pol := mkApp (mkConst ``List [.zero]) int
  let pols := mkApp (mkConst ``List [.zero]) pol
  let entry := mkApp2 (mkConst ``Prod [.zero, .zero]) nat pols
  let read (x : String) : CoreM Expr := do
    return listExpr pol [listExpr int ((← (x.splitOn ",").mapM readInt).map intExpr)]
  let mut l := #[]
  for x in ← readWords s.getString do
    let e :: r := x.splitOn ";" | throwError "the column {l.size} is empty"
    let es ← r.mapM fun y => do
      let [i, q] := y.splitOn ":" | throwError "wrong entry in the column {l.size}"
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat pols (mkRawNatLit (← readNat i))
        (← read q)
    let n := S ++ .mkSimple s!"c{l.size}"
    addDef n (mkConst ``Col) <| mkApp2 (mkConst ``Col.mk) (← read e) (listExpr entry es)
    l := l.push (mkConst n)
  addDef (S ++ `all) (mkApp (mkConst ``List [.zero]) (mkConst ``Col))
    (listExpr (mkConst ``Col) l.toList)
  addDef (S ++ `tree) (mkApp (mkConst ``ITree) (mkConst ``Col)) (treeE (mkConst ``Col) l 0 l.size)
  addTreeEq (S ++ `all) (S ++ `tree) (mkConst ``Col) l.size

/-- A stored list of numbers, see the head of the file. -/
elab "stored_numbers " F:ident " width " w:num s:str : command => liftCoreM do
  let l ← (← readWords s.getString).mapM fun x => return mkRawNatLit (← readPieces w.getNat x)
  addDef ((← getCurrNamespace) ++ F.getId) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    (listExpr (mkConst ``Nat) l)

end QED.FourLoop.GroupV.Rows.Text

end
