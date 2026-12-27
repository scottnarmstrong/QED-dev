/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowCheck
public import QED.Quadrature.ComplexJoin

/-!
# A finite test for an approximate solution at a singular end

The system is the one of a `Cert`, `x U_i' = ∑ l, (N_il / D_i) U_l` on `(0, 1]`. The approximate
solution is `V_i(x) = (1 / Δ) ∑ j, (log x) ^ j ∑ m, v_ijm x ^ m` with integers `v_ijm`. The tests
for `decide +kernel` compute, from the packed lists of the integers,

* `solTest`: the residual of each equation for each power of `log x`, times the common denominator
  `E`. It is a polynomial with integer coefficients; the coefficients below the order `μ` vanish,
  and the others are at most `2 ^ e i`;
* `sizeTest`: this residual is at most `2 ^ (-β)` in units of the weights;
* `limitTest`: the limit of `x ^ (-h) V_f` is `z / Δ`.

`EndSolSound.lean` contains the theorems.
-/

@[expose] public section

open QED.Quadrature.Residual (test)
open QED.Quadrature.ComplexPanel (Stair slen width sval sslope stairVal)

namespace QED.Quadrature.EndRow

/-- **The data of an approximate solution at a singular end.** -/
structure Sol where
  /-- The number of the powers of the logarithm. -/
  J : ℕ
  /-- The common denominator. -/
  Δ : ℕ
  /-- The order up to which the equations hold exactly. -/
  μ : ℕ
  /-- The number of the other coefficients of the residual. -/
  num : ℕ
  /-- Their size `2 ^ e` for each function. -/
  e : List ℕ
  /-- The width of the integers. -/
  a : ℕ
  /-- The number of the coefficients of a polynomial. -/
  L : ℕ
  /-- The width for the products. -/
  wd : ℕ
  /-- The polynomials for each power of the logarithm and each function. -/
  V : List (List Stair)

namespace Sol
variable (S : Sol) (C : Cert)

/-- The polynomial of the function `i` with the power `j` of the logarithm. -/
def vs (j i : ℕ) : Stair := (S.V.getD j []).getD i []

/-- The sum over a row of the matrix, at `X`. -/
def rowDot (X : ℤ) : List (List ℤ) → List ℤ → ℤ :=
  List.rec (fun _ => 0) (fun N _ ih V => List.rec 0 (fun v V _ => List.rec (ih V) (fun _ _ _ =>
    Int.add (Int.mul (lval X N) v) (ih V)) N) V)

/-- The bound for a row. -/
def rowSize (N : List (List ℤ)) : ℕ := List.rec 0 (fun N _ ih => Nat.add (norm1 N) ih) N

/-- The value of the residual, times the common denominators. -/
def resVal (j i : ℕ) (X Ex : ℤ) (V V₁ : List ℤ) : ℤ :=
  Int.sub (Int.mul Ex (Int.add (sslope S.wd (S.vs j i))
      (Int.mul (Int.ofNat (Nat.add j 1)) (V₁.getD i 0))))
    (Int.mul (lval X (C.cof.getD i [])) (rowDot X (C.rowOf i) V))

/-- The test of one residual. -/
def resTest (j i : ℕ) (X Ex : ℤ) (V V₁ : List ℤ) : Bool :=
  let v := S.resVal C j i X Ex V V₁
  let e := S.e.getD i 0
  and (Nat.ble (Nat.add (Nat.mul (Nat.add (Nat.mul (norm1 C.E) (Nat.add S.L S.J))
      (Nat.mul (norm1 (C.cof.getD i [])) (rowSize (C.rowOf i)))) (Nat.pow 2 S.a))
        (Nat.pow 2 (Nat.add e 1))) (Nat.pow 2 S.wd))
    (test S.wd S.μ S.num e v.toNat (Int.neg v).toNat)

/-- **The test of the equations** for the power `j` of the logarithm. -/
def solTest (j : ℕ) : Bool :=
  let X := Int.ofNat (Nat.pow 2 S.wd)
  let Ex := lval X C.E
  let V := (S.V.getD j []).map (sval S.wd)
  let V₁ := (S.V.getD (Nat.add j 1) []).map (sval S.wd)
  allB C.n fun i => S.resTest C j i X Ex V V₁

/-- The widths and the numbers of the coefficients. -/
def widthTest : Bool :=
  and (and (and (Nat.ble S.V.length S.J) (Nat.blt 0 S.J)) (Nat.blt 0 S.Δ))
    (List.rec true (fun Q _ ih => and (List.rec true (fun s _ ih =>
      and (and (width S.a s) (Nat.ble (slen s) S.L)) ih) Q) ih) S.V)

/-- **The test of the size**: the residual is at most `2 ^ (-β)` in units of the weights. -/
def sizeTest (β : ℕ) : Bool :=
  let G := Nat.mul (Nat.mul (Nat.mul (Nat.pow 2 S.J) (Nat.factorial (Nat.sub S.J 1))) S.num)
    (Nat.pow 2 (Nat.add C.σ β))
  let D := Nat.mul C.v S.Δ
  allB C.n fun i => Nat.ble (Nat.mul G (Nat.pow 2 (S.e.getD i 0))) (Nat.mul D (C.wt.getD i 0))

/-- The function with the number `i₀` has the coefficient `z` of `x ^ h` without a logarithm, and no
other coefficient up to this order. -/
def limitTest (i₀ : ℕ) (z : ℤ) : Bool :=
  let X := Int.ofNat (Nat.pow 2 (Nat.mul S.wd C.h))
  and (and (and (Nat.blt i₀ C.n) (allB C.n fun i => cond (Nat.beq i i₀)
      (Nat.beq (Int.sub (C.f.getD i 0) 1).natAbs 0) (Nat.beq (C.f.getD i 0).natAbs 0)))
      (Nat.ble (Nat.add (Nat.add (Nat.pow 2 S.a) z.natAbs) (Nat.pow 2 (Nat.add S.a 1)))
        (Nat.pow 2 S.wd)))
    (allB S.J fun j =>
      let v := Int.sub (sval S.wd (S.vs j i₀)) (cond (Nat.beq j 0) (Int.mul z X) 0)
      test S.wd (Nat.add C.h 1) S.L S.a v.toNat (Int.neg v).toNat)

/-- The values at `x = 1`, times `Δ`. -/
def ones : List ℤ := (S.V.getD 0 []).map (stairVal 1)

/-- **All tests.** -/
structure Passed (β i₀ : ℕ) (z : ℤ) : Prop where
  width : S.widthTest = true
  sol : ∀ j < S.J, S.solTest C j = true
  size : S.sizeTest C β = true
  limit : S.limitTest C i₀ z = true
  order : C.h + C.kk + 2 ≤ S.μ

end Sol

end QED.Quadrature.EndRow
end
