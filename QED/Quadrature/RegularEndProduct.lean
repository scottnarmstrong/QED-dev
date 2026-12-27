/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.RegularEndWiden

/-!
# Truncated products of packed polynomials

The leading part of a row of the integrand at a regular singular end point is an entry of `U` times
the series of a weight, up to a fixed order. The functions of this file compute it from the stored
numbers. They carry no statement: all tests are about their output, so an error here can only make
a test fail.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Residual

noncomputable section

/-- The first `T` coefficients of a polynomial as a packed polynomial of width `b`. -/
def pack (b T : ℕ) (x : Num) : Code :=
  ⟨T, Nat.mod (Nat.sub (Nat.add (Nat.add (Nat.mod x.p (Nat.pow 2 (Nat.mul b T)))
      (Nat.pow 2 (Nat.mul b T))) (Nat.mul (half b) (ones b T)))
    (Nat.mod x.n (Nat.pow 2 (Nat.mul b T)))) (Nat.pow 2 (Nat.mul b T))⟩

/-- The first `T` coefficients of the product of two packed polynomials of widths `a` and `a'`, with
the width `b`. -/
def product (a a' b T : ℕ) (c e : Code) : Code :=
  Nat.rec nil (fun _ _ => pack b T (mul (ofCode a b c) (ofCode a' b e))) c.len

/-- The products of the entries `i` of the first `n` rows of a list with one polynomial. -/
def products (a a' b T n i : ℕ) (U : List (List Code)) (e : Code) : List Code :=
  tab (fun j => product a a' b T (nth nil (nth [] U j) i) e) n 0

/-- A row of length `n` with one entry. -/
def single (n i : ℕ) (e : Code) : List Code := tab (fun j => cond (Nat.beq j i) e nil) n 0

end
end QED.Quadrature.RegularEnd.Check
end
