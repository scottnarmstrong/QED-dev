/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredFun
public import Mathlib.Algebra.Polynomial.Basic

/-!
# A stored row of a matrix of polynomials

The limits of the products with the change of columns are rational functions of `z`. Each row has
one denominator, an integer and packed powers of the factors at `e = 0`. The numerators that are not
zero stand in one packed number.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Polynomial

/-- One row of the limits. The entry `p < n` has 96 bits in `h`: the column (16), the bits `w` of a
digit (16), the number `nz` of digits (16), nothing (16) and its place `o` in `x` (32). Its
coefficient of `z ^ b`, `b < nz`, is the digit of `x` in the bits `o + w b, …, o + w b + w - 1`
minus `2 ^ (w - 1)`. The columns are increasing. The denominator of the row is the integer `K` times
the powers `E` of the factors, with five bits for each factor. -/
structure LimitRow where
  n : Nat
  h : Nat
  x : Nat
  K : Nat
  E : Nat

/-- The limits of a row, and the factor of the row: the integer `g` times the powers in the code
`C`. -/
structure RowLimit where
  Y : LimitRow
  C : Nat
  g : Nat

/-- The column of the entry `p`. -/
noncomputable def LimitRow.column (r : LimitRow) (p : ℕ) : ℕ := bitField r.h (96 * p) 16

/-- The bits of a digit of the entry `p`. -/
noncomputable def LimitRow.width (r : LimitRow) (p : ℕ) : ℕ := bitField r.h (96 * p + 16) 16

/-- The number of digits of the entry `p`. -/
noncomputable def LimitRow.places (r : LimitRow) (p : ℕ) : ℕ := bitField r.h (96 * p + 32) 16

/-- The place of the entry `p`. -/
noncomputable def LimitRow.start (r : LimitRow) (p : ℕ) : ℕ := bitField r.h (96 * p + 64) 32

/-- The numerator of the entry `p`. -/
noncomputable def LimitRow.entry (r : LimitRow) (p : ℕ) : ℤ[X] :=
  ∑ b ∈ Finset.range (r.places p),
    Polynomial.C ((bitField r.x (r.start p + r.width p * b) (r.width p) : ℤ) -
      2 ^ (r.width p - 1)) * X ^ b

/-- The numerator in the column `k`, zero if the column is not stored. -/
noncomputable def LimitRow.numerator (r : LimitRow) (k : ℕ) : ℤ[X] :=
  ∑ p ∈ Finset.range r.n, if r.column p = k then r.entry p else 0

end QED.Algebra.RatCert.Replay

end
