/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Exchange
public meta import QED.DimReg.GaussCert.Exchange
public meta import Lean.Elab.Term
public meta import Lean.Meta.Eval

/-!
# Changes of the momenta from a short text

A change of the momenta is stored by the first `L` rows of its matrix, with one digit for each
entry. The functions of this file compute the other parts of the data: the inverse matrix, the
lines, the certificate that the lines span, and the forms of the other variables. Nothing has to be
trusted here: `Prob.chOk` tests the result, so an error in this file can only make a test fail.

* `chgs P q s`: the changes of the text `s`, for the problem `P` with the tables `q`. The text
  consists of words. The word `a:b` sets the two families, and each other word is a matrix, row
  after row; the digit `x` stands for the entry `x - 4`;
* `chgs% t`, `rows% t`: the values of `t : List Chg` and `t : List (List ℤ)` as terms with
  numerals.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

/-- The determinant of a square matrix. -/
def detL : ℕ → List (List ℤ) → ℤ
  | 0, _ => 1
  | _, [] => 1
  | n + 1, r :: M => ((List.range (n + 1)).map fun j => bif r.getD j 0 == 0 then 0 else
      (bif j % 2 == 0 then 1 else -1) * r.getD j 0 * detL n (M.map fun s => s.eraseIdx j)).sum

/-- The adjugate of a square matrix with `n + 1` rows. -/
def adjL (n : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  (List.range (n + 1)).map fun i => (List.range (n + 1)).map fun j =>
    (bif (i + j) % 2 == 0 then 1 else -1) * detL n ((M.eraseIdx j).map fun s => s.eraseIdx i)

/-- Four or, in general, `n` positions of rows with a determinant different from `0`. -/
def baseL (n : ℕ) (M : List (List ℤ)) : List ℕ :=
  (((List.range M.length).sublistsLen n).find? fun p =>
    detL n (p.map fun i => M.getD i []) != 0).getD []

/-- The coefficients of `D` times a variable with the vectors `U`, `V`; the last one belongs to the
external square. -/
def formL (L K : ℕ) (q : Scal) (U V : List ℤ) : List ℤ :=
  (List.range (K + 1)).map fun c => sumR (L + 1) fun i => sumR (L + 1) fun j =>
    bif U.getD i 0 * V.getD j 0 == 0 then 0 else U.getD i 0 * V.getD j 0 * q.at i j c

/-- The data of a change from the matrix. -/
def mkChg (P : Prob) (q : ℕ → Scal) (k k' : ℕ) (X : List (List ℤ)) : Chg :=
  let S := P.sec k
  let S' := P.sec k'
  let f (a : ℕ) : ℤ × List (ℕ × ℤ) :=
    let w := S.var a
    let A := formL P.L S'.K (q k') (rowComb w.u X) (rowComb w.v X)
    let e := A.getD S'.K 0
    let M := (q k').D * w.a + e * P.s₀ - sumR S'.K fun c => A.getD c 0 * (S'.var c).a
    let T := (q k').D * w.b + e * P.s₁ - sumR S'.K fun c => A.getD c 0 * (S'.var c).b
    (e, ((0, M) :: (1, T) :: (List.range S'.K).map fun c => (c + 2, A.getD c 0)).filter
      fun u => u.2 != 0)
  let g := (List.range S.K).map fun a => (a, f a)
  let line (z : ℕ × ℤ × List (ℕ × ℤ)) : Option (ℕ × ℕ) := match z with
    | (a, _, [(c + 2, x)]) => bif a < S.N && c < S'.N && x == (q k').D then some (a, c) else none
    | _ => none
  let ls := g.filterMap line
  let us := ls.map fun w => (S'.var w.2).u.take P.L
  let p := baseL P.L us
  let B := p.map fun i => us.getD i []
  let J := adjL (P.L - 1) B
  let d := detL (P.L + 1) X
  { k := k, k' := k', X := X, Y := (adjL P.L X).map fun r => r.map fun x => d * x, ls := ls
    E := detL P.L B
    C := J.map fun r => (List.range (p.getLastD 0 + 1)).map fun i =>
      ((p.zip r).lookup i).getD 0
    D := (q k').D.toNat
    gs := g.map fun z => if (line z).isSome then (0, []) else z.2 }

/-- The numbers of a word of digits. -/
def digitsOf (w : String) : List ℤ := w.toList.map fun c => (c.toNat : ℤ) - 52

/-- The matrix of a word. -/
def matOf (L : ℕ) (l : List ℤ) : List (List ℤ) :=
  ((List.range L).map fun i => (l.drop ((L + 1) * i)).take (L + 1)) ++
    [(List.range (L + 1)).map fun j => if j = L then 1 else 0]

/-- **The changes of a text.** -/
def chgs (P : Prob) (q : ℕ → Scal) (s : String) : List Chg :=
  let step (z : ℕ × ℕ × List Chg) (w : String) : ℕ × ℕ × List Chg :=
    match w.splitOn ":" with
    | [a, b] => (a.toNat!, b.toNat!, z.2.2)
    | _ => bif w == "" then z else
        (z.1, z.2.1, mkChg P q z.1 z.2.1 (matOf P.L (digitsOf w)) :: z.2.2)
  ((s.map fun c => if c = '\n' then ' ' else c).splitOn " " |>.foldl step (0, 0, [])).2.2.reverse

end QED.DimReg.GaussCert

end

public meta section

namespace QED.DimReg.GaussCert

open Lean Elab Term Meta

/-- The numeral of a natural number, without a type class. -/
def natE (n : ℕ) : Expr := mkRawNatLit n

/-- An integer as a constructor with a numeral. -/
def intE : ℤ → Expr
  | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (natE n)
  | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (natE n)

/-- A list of terms. -/
def listE (t : Expr) : List Expr → Expr
  | [] => mkApp (Lean.mkConst ``List.nil [Level.zero]) t
  | a :: l => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) t a (listE t l)

/-- The type of pairs. -/
def prodE (s t : Expr) : Expr := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) s t

/-- A pair. -/
def pairE (s t a b : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) s t a b

/-- The type of a list. -/
def listT (t : Expr) : Expr := mkApp (Lean.mkConst ``List [Level.zero]) t

/-- A matrix as a term. -/
def rowsE (M : List (List ℤ)) : Expr :=
  let z := Lean.mkConst ``Int
  listE (listT z) (M.map fun r => listE z (r.map intE))

/-- A change of the momenta as a term. -/
def chgE (m : Chg) : Expr :=
  let n := Lean.mkConst ``Nat
  let z := Lean.mkConst ``Int
  let nz := prodE n z
  mkAppN (Lean.mkConst ``Chg.mk) #[natE m.k, natE m.k', rowsE m.X, rowsE m.Y,
    listE (prodE n n) (m.ls.map fun w => pairE n n (natE w.1) (natE w.2)), intE m.E, rowsE m.C,
    natE m.D, listE (prodE z (listT nz)) (m.gs.map fun g => pairE z (listT nz) (intE g.1)
      (listE nz (g.2.map fun u => pairE n z (natE u.1) (intE u.2))))]

/-- The value of a closed term. -/
unsafe def evalAs (α : Type) (ty : Expr) (t : Syntax) : TermElabM α := do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  evalExpr α ty (← instantiateMVars e)

/-- `chgs% t`: the value of the list `t` of changes of the momenta, written with numerals. -/
syntax (name := chgsLit) "chgs% " term : term

/-- `rows% t`: the value of the matrix `t`, written with numerals. -/
syntax (name := rowsLit) "rows% " term : term

/-- The elaborator of `chgs%`. -/
@[term_elab chgsLit] unsafe def elabChgs : TermElab := fun s _ => do
  let ty := listT (Lean.mkConst ``Chg)
  return listE (Lean.mkConst ``Chg) ((← evalAs (List Chg) ty s[1]).map chgE)

/-- The elaborator of `rows%`. -/
@[term_elab rowsLit] unsafe def elabRows : TermElab := fun s _ => do
  return rowsE (← evalAs (List (List ℤ)) (listT (listT (Lean.mkConst ``Int))) s[1])

end QED.DimReg.GaussCert

end
