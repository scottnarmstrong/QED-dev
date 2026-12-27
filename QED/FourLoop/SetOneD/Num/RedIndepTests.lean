/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedIndepPoly
public import QED.FourLoop.SetOneD.Num.RedIndepData
public import QED.FourLoop.SetOneD.Num.RedMatrix

/-!
# The rows of the derivatives of the first component: tests

* `gen`: a polynomial in `s` times powers of the factors `s`, `s + 1`, `s + 2`, `s + 4`, `s + 16`,
  as a list of coefficients modulo 251 in the variable `x = s - 1`.
* `table_test`, `den_test`: the table and the common denominator belong to the limit system.
* `row_test`: each row follows from the one before.
* `inverse_test`: the matrix of the values at `s = 1` has an inverse modulo 251.

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Red.Indep
noncomputable section

/-- The coefficients of `c + (X + r) l`, modulo 251. -/
def hor (r : ℕ) (c : ℕ) (l : List ℕ) : List ℕ := List.rec (fun c => [Nat.mod c 251])
  (fun a _ ih c => Nat.mod (Nat.add c (Nat.mul r a)) 251 :: ih a) l c

/-- An integer modulo 251, as a natural number. -/
def intMod (z : ℤ) : ℕ := Int.toNat (Int.emod z 251)

/-- The numbers `r + 1` for the factors `s + r` with which a row is multiplied. -/
def factors (e : List ℕ) : List ℕ :=
  List.replicate (4 - e.getD 0 0) 1 ++ (List.replicate (4 - e.getD 1 0) 2 ++
    (List.replicate (2 - e.getD 2 0) 3 ++ (List.replicate (4 - e.getD 3 0) 5 ++
      List.replicate (1 - e.getD 4 0) 17)))

/-- The coefficients in `x = s - 1` of the polynomial `k l`, times the factors. -/
def gen (e : List ℕ) (k : ℕ) (l : List ℤ) : List ℕ :=
  (factors e).foldr (fun r a => hor r 0 a) (l.foldr (fun c a => hor 1 (intMod (k * c)) a) [])

/-- The list of coefficients is stored in the bytes of `c`. -/
def eqd (l : List ℕ) (c : ℕ) : Bool := List.rec (fun c => Nat.beq c 0)
  (fun a _ ih c => and (Nat.beq a (Nat.mod c 256)) (ih (Nat.div c 256))) l c

/-- The integer factor of a row. -/
def con (i : ℕ) : ℕ := 144 / aCon.getD i 0

/-- The integer factors and the powers of the denominators divide the common ones. -/
theorem con_test : ∀ i < 29, aCon.getD i 0 * con i = 144 ∧
    (aExp.getD i []).getD 0 0 ≤ 4 ∧ (aExp.getD i []).getD 1 0 ≤ 4 ∧
    (aExp.getD i []).getD 2 0 ≤ 2 ∧ (aExp.getD i []).getD 3 0 ≤ 4 ∧
    (aExp.getD i []).getD 4 0 ≤ 1 := by decide +kernel

/-- The test of one entry of the table. An empty list gives the number zero. -/
def tableTest (i j : ℕ) : Bool :=
  let l := (aNum.getD i []).getD j []
  let c := (tab.getD j []).getD i 0
  or (and l.isEmpty (Nat.beq c 0)) (and (Nat.ble (gen (aExp.getD i []) (con i) l).length 17)
    (eqd (gen (aExp.getD i []) (con i) l) c))

theorem table_test : ((List.range 29).all fun i => (List.range 29).all fun j =>
    tableTest i j) = true := by decide +kernel

theorem den_test : (gen [] 144 [1]).length ≤ 17 ∧ eqd (gen [] 144 [1]) eNum = true := by
  decide +kernel

/-- The base of the products. -/
def base : ℕ := 0x10000000000

theorem row_test : ((List.range 28).all fun k =>
    stepTest base 16 (28 - k) k eNum tab (rows.getD k []) (rows.getD (k + 1) [])) = true := by
  decide +kernel

/-- The values of the row `k` at `s = 1` times the column `l` of the inverse. -/
def pair (k l : ℕ) : ℕ := (List.range 29).foldr (fun j a =>
  Nat.add (Nat.mul (Nat.mod ((rows.getD k []).getD j 0) 256) ((inv.getD l []).getD j 0)) a) 0

theorem inverse_test : ((List.range 29).all fun k => (List.range 29).all fun l =>
    Nat.beq (Nat.mod (pair k l) 251) (cond (Nat.beq k l) 1 0)) = true := by decide +kernel

end
end QED.FourLoop.QuenchedLoop.Num.Red.Indep
end
