/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowData
public import QED.Quadrature.EndRowChain
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite test for the rows at a singular end

The system is `x U_i' = ∑ l, (N_il / D_i) U_l` with polynomials with integer coefficients,
`D_i > 0` on `[0, 1]`. The rows are polynomials in `x` and `log x` with integer coefficients,
divided by one integer for each power `k` (`Chain`). `Cert.Passed` is a list of tests for
`decide +kernel`:

* `rowTest`: the weighted sums of the rows of the matrix are at most `κ` times the weights;
* `chainTest`: the adjoint equation holds exactly up to the order `μ`, and the coefficients of the
  higher orders are small;
* `expandTest`: the terms add up to the combination `f`, exactly up to the order `μE`;
* `errorTest`: the bounds for the sums of the errors.

All polynomials are replaced by their values at a power of two (`Residual.test`).
`Cert.Passed.conditions` is the result: linear conditions for the values of a solution at `x = 1`.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.Residual (test test_sound aeval_le)
open QED.Quadrature.ComplexPanel (Stair spoly slen width sval sslope sval_eq sslope_eq
  coeff_spoly_le coeff_sslope_le)

namespace QED.Quadrature.EndRow

/-! ### The data -/

/-- The rows for one power `x ^ (k - kk)`: the common denominator `Δ`, the coefficients `q` of the
powers of the logarithm for each function, the order `μ` up to which the adjoint equation is exact,
the number `num` of the other coefficients, and their size `2 ^ e` for each function. -/
structure Chain where
  k : ℕ
  Δ : ℕ
  μ : ℕ
  num : ℕ
  e : List ℕ
  q : List (List Stair)

/-- **The data for the rows at a singular end.** -/
structure Cert where
  /-- The number of functions. -/
  n : ℕ
  /-- The number of the powers of the logarithm. -/
  J : ℕ
  /-- The combination is multiplied by `x ^ (-h)`. -/
  h : ℕ
  /-- The lowest power is `-kk`. -/
  kk : ℕ
  /-- The rate of the growth. -/
  κ : ℕ
  /-- The denominator of each row. -/
  den : List (List ℤ)
  /-- The factors for the common denominator. -/
  cof : List (List ℤ)
  /-- The common denominator. -/
  E : List ℤ
  /-- A lower bound of the common denominator on `[0, 1]`. -/
  v : ℕ
  /-- The columns of the matrix: the number of the row and the numerator. -/
  col : List (List (ℕ × List ℤ))
  /-- The weights, times `2 ^ σ`. -/
  wt : List ℕ
  σ : ℕ
  /-- The combination. -/
  f : List ℤ
  /-- The width of the coefficients of the rows. -/
  a : ℕ
  /-- The number of the coefficients of a row. -/
  L : ℕ
  /-- The width for the products. -/
  wd : ℕ
  /-- The common multiple of the denominators `Δ`. -/
  Λ : ℕ
  /-- The order of the expansion. -/
  μE : ℕ
  /-- The number and the size of the other coefficients of the expansion. -/
  numE : ℕ
  eE : ℕ
  chains : List Chain

/-- The entry for a number in a list with numbers. -/
def look (i : ℕ) (l : List (ℕ × List ℤ)) : List ℤ :=
  List.rec [] (fun e _ ih => cond (Nat.beq e.1 i) e.2 ih) l

/-- The numbers are increasing, at least `m` and below `n`. -/
def incr (n m : ℕ) (l : List (ℕ × List ℤ)) : Bool :=
  List.rec (fun _ => true) (fun e _ ih m => and (and (Nat.ble m e.1) (Nat.blt e.1 n))
    (ih (Nat.add e.1 1))) l m

namespace Cert
variable (C : Cert)

/-- The chain with the number `c`. -/
def ch (c : ℕ) : Chain := C.chains.getD c ⟨0, 1, 0, 0, [], []⟩

/-- The numerator of the matrix. -/
def ent (i l : ℕ) : List ℤ := look i (C.col.getD l [])

/-- The functions of a row. -/
def qs (c m i : ℕ) : Stair := ((C.ch c).q.getD m []).getD i []

/-! ### The tests -/

/-- The weighted sum of a row on a piece. -/
def rowSum (u : ℤ) (m d : ℕ) : List (List ℤ) → List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun N _ ih w => List.rec 0 (fun w W _ =>
    Nat.add (Nat.mul (norm1 (homL u m N d)) w) (ih W)) w)

/-- The numerators of a row. -/
def rowOf (i : ℕ) : List (List ℤ) := C.col.map (look i)

/-- The test of the growth for the row `i` on `s` pieces. -/
def rowTest (s i : ℕ) : Bool :=
  let D := C.den.getD i []
  and (and (same (lmul (C.cof.getD i []) D) C.E) (Nat.blt 0 (C.wt.getD i 0)))
    (and (List.rec true (fun N _ ih => and (Nat.ble N.length D.length) ih) (C.rowOf i))
      (allB s fun t =>
        let u := Int.ofNat (Nat.add (Nat.mul 2 t) 1)
        let δ := low (homL u (Nat.mul 2 s) D D.length)
        and (Nat.blt 0 δ) (Nat.ble (rowSum u (Nat.mul 2 s) D.length (C.rowOf i) C.wt)
          (Nat.mul C.κ (Nat.mul (C.wt.getD i 0) δ)))))

/-- The general tests. -/
def sideTest (s : ℕ) : Bool :=
  and (and (and (Nat.beq C.col.length C.n) (Nat.beq C.wt.length C.n))
    (and (Nat.blt 0 s) (lowTest s C.v C.E)))
    (and (and (Nat.blt 0 C.Λ) (Nat.ble (Nat.add (Nat.add (Nat.add C.κ C.h) 1) C.kk) C.μE))
      (List.rec true (fun l _ ih => and (incr C.n 0 l) ih) C.col))

/-- The value of a column of the matrix, times the common denominator, at `X`. -/
def colVal (X : ℤ) (l : List (ℕ × List ℤ)) : List (ℕ × ℤ) :=
  l.map fun e => (e.1, Int.mul (lval X (C.cof.getD e.1 [])) (lval X e.2))

/-- The sum over a column. -/
def colSum (V : List ℤ) (l : List (ℕ × ℤ)) : ℤ :=
  List.rec 0 (fun e _ ih => Int.add (Int.mul e.2 (V.getD e.1 0)) ih) l

/-- The bound for a column. -/
def colSize (l : List (ℕ × List ℤ)) : ℕ := List.rec 0 (fun e _ ih =>
  Nat.add (Nat.mul (norm1 (C.cof.getD e.1 [])) (norm1 e.2)) ih) l

/-- The value of the residual of the adjoint equation for the function `l` and the power `m` of the
logarithm. -/
def resVal (c m l : ℕ) (Ex : ℤ) (V V₁ : List ℤ) (cv : List (ℕ × ℤ)) : ℤ :=
  Int.add (Int.mul Ex (Int.add (Int.sub (sslope C.wd (C.qs c m l))
    (Int.mul (Int.ofNat C.h) (V.getD l 0))) (Int.mul (Int.ofNat (Nat.add m 1)) (V₁.getD l 0))))
    (colSum V cv)

/-- The test of one residual. -/
def resTest (c m l : ℕ) (Ex : ℤ) (V V₁ : List ℤ) (cv : List (ℕ × ℤ)) : Bool :=
  let v := C.resVal c m l Ex V V₁ cv
  let e := (C.ch c).e.getD l 0
  and (Nat.ble (Nat.add (Nat.mul (Nat.add (Nat.mul (norm1 C.E) (Nat.add (Nat.add C.L C.h) C.J))
      (C.colSize (C.col.getD l []))) (Nat.pow 2 C.a)) (Nat.pow 2 (Nat.add e 1))) (Nat.pow 2 C.wd))
    (test C.wd (C.ch c).μ (C.ch c).num e v.toNat (Int.neg v).toNat)

/-- **The test of the adjoint equation** for one chain. -/
def chainTest (c : ℕ) : Bool :=
  let X := Int.ofNat (Nat.pow 2 C.wd)
  let Ex := lval X C.E
  let cv := C.col.map (C.colVal X)
  and (and (and (Nat.ble (C.ch c).q.length C.J) (Nat.blt 0 (C.ch c).Δ))
      (Nat.ble (Nat.add (Nat.add (Nat.add C.κ C.h) 1) C.kk) (Nat.add (C.ch c).μ (C.ch c).k)))
    (and (List.rec true (fun Q _ ih => and (List.rec true (fun s _ ih =>
        and (and (width C.a s) (Nat.ble (slen s) C.L)) ih) Q) ih) (C.ch c).q)
      (allB C.J fun m =>
        let V := ((C.ch c).q.getD m []).map (sval C.wd)
        let V₁ := ((C.ch c).q.getD (Nat.add m 1) []).map (sval C.wd)
        allB C.n fun l => C.resTest c m l Ex V V₁ (cv.getD l [])))

/-- The value of the remainder of the expansion. -/
def expVal (i : ℕ) (l : List Chain) : ℤ := List.rec 0 (fun c _ ih =>
  Int.add (Int.mul (Int.ofNat (Nat.mul (Nat.div C.Λ c.Δ) (Nat.pow 2 (Nat.mul C.wd c.k))))
    (sval C.wd ((c.q.getD 0 []).getD i []))) ih) l

/-- The bound for the coefficients of the expansion. -/
def expSize (l : List Chain) : ℕ := List.rec 0 (fun c _ ih =>
  Nat.add (Nat.mul (Nat.div C.Λ c.Δ) (Nat.pow 2 C.a)) ih) l

/-- **The test of the expansion** of the combination. -/
def expandTest : Bool :=
  and (List.rec true (fun c _ ih => and (Nat.beq (Nat.mul (Nat.div C.Λ c.Δ) c.Δ) C.Λ) ih) C.chains)
    (allB C.n fun i =>
      let g := C.f.getD i 0
      let v := Int.sub (Int.mul (Int.mul (Int.ofNat C.Λ) g)
        (Int.ofNat (Nat.pow 2 (Nat.mul C.wd C.kk)))) (C.expVal i C.chains)
      and (Nat.ble (Nat.add (Nat.add (Nat.mul C.Λ g.natAbs) (C.expSize C.chains))
          (Nat.pow 2 (Nat.add C.eE 1))) (Nat.pow 2 C.wd))
        (test C.wd C.μE C.numE C.eE v.toNat (Int.neg v).toNat))

/-- The weighted sum of the errors. -/
def errSum : List ℕ → List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun e _ ih w => List.rec 0 (fun w W _ =>
    Nat.add (Nat.mul (Nat.pow 2 e) w) (ih W)) w)

/-- A bound for the sum of the coefficients. -/
def ssum (s : Stair) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.add (Nat.mul c.2.len (Nat.pow 2 c.1)) ih) s

/-- The weighted sum of the bounds of the functions of a row. -/
def supSum (c : ℕ) : ℕ := Nat.rec 0 (fun i ih => Nat.add (Nat.mul (Nat.rec 0 (fun m ih =>
  Nat.add (ssum (C.qs c m i)) ih) C.J) (C.wt.getD i 0)) ih) C.n

/-- **The test of the errors**: they are at most `2 ^ (-β)` and `2 ^ γ`. -/
def errorTest (β γ c : ℕ) : Bool :=
  let G := Nat.mul (Nat.pow 2 (Nat.add C.J 1)) (Nat.factorial (Nat.sub C.J 1))
  and (and (Nat.beq (C.ch c).e.length C.n) (Nat.ble
      (Nat.mul (Nat.mul G (Nat.mul (C.ch c).num (errSum (C.ch c).e C.wt))) (Nat.pow 2 β))
      (Nat.mul (Nat.mul (C.ch c).Δ C.v) (Nat.pow 2 C.σ))))
    (Nat.ble (Nat.mul G (C.supSum c)) (Nat.mul (Nat.pow 2 (Nat.add γ C.σ)) (C.ch c).Δ))

/-- The powers are different: they increase along the list. -/
def powTest : Bool := allB (Nat.sub C.chains.length 1) fun c =>
  Nat.blt (C.ch c).k (C.ch (Nat.add c 1)).k

/-- **All tests**, on `s` pieces. -/
structure Passed (s : ℕ) : Prop where
  side : C.sideTest s = true
  rows : ∀ i < C.n, C.rowTest s i = true
  chain : ∀ c < C.chains.length, C.chainTest c = true
  expand : C.expandTest = true
  pow : C.powTest = true

end Cert

end QED.Quadrature.EndRow
end
