/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStatements
public import QED.TotalProof.LblCertPoly
import Mathlib.Tactic.FieldSimp

/-!
# The twelve terms as polynomial expressions

`stdExprX, stdExprA, stdExprB, stdExprO`: for each kernel the product of its coefficient with the
loop integrand, multiplied by `256 s₁³ s₂³ s₃ D³`, as a polynomial expression (generated), and the
comparison with `coefX, coefA, coefB, coefO` and `loopStd`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace QED.TotalProof.Lbl

open CertExpr

/-- `s₃ = s₁ + s₂ - 2 g`. -/
def thirdExpr (a b g : CertExpr) : CertExpr := a + b - int 2 * g

/-- The denominator `denA s₃ s₁ s₂ x y`. -/
def denExpr (a b g x y : CertExpr) : CertExpr :=
  int 1 + thirdExpr a b g * (x * y) + a * (x * (int 1 - x - y)) + b * (y * (int 1 - x - y))

/-- The terms with the coefficients `coefX`. -/
def stdExprX (a b g x y : CertExpr) : Fin 12 → CertExpr :=
  let c := thirdExpr a b g
  let z := int 1 - x - y
  let D := denExpr a b g x y
  ![
    int (-4096) * a ^ 2 * b ^ 2 * (int 8 * (g ^ 2 - a * b)) * (x * y) * D + int (-4096) * a ^ 2
      * b * (int 8 * (g ^ 2 - a * b)) * (x * (int 1 - int 2 * x)) * D ^ 2,
    int (-4096) * a ^ 2 * b ^ 2 * (int 16 * (g ^ 2 - a * b)) * (z * y) * D + int (-4096) * a ^ 2
      * b * (int 16 * (g ^ 2 - a * b)) * (x * (int 1 - int 2 * x)) * D ^ 2,
    int (-8192) * a ^ 2 * b ^ 2 * c * (int 8 * g) * (x * y * (int 1 - int 2 * x) * (x + y) * z ^
      2 * (a - b + c)) + int (-8192) * a ^ 2 * b ^ 2 * c * (int 8 * g) * ((int 1 - x) * x * (x +
      y) * z) * D + int (-8192) * a * b ^ 2 * c * (int 8 * g) * (y * (int 1 - int 2 * y)) * D ^
      2,
    int (-8192) * a ^ 2 * b ^ 3 * (-int 16 * (g - a)) * (z * y * (int 1 - int 2 * z) * (z + y) *
      x ^ 2 * (a - c + b)) + int (-8192) * a ^ 2 * b ^ 3 * (-int 16 * (g - a)) * ((int 1 - z) *
      z * (z + y) * x) * D + int (-8192) * a * b ^ 3 * (-int 16 * (g - a)) * (y * (int 1 - int 2
      * y)) * D ^ 2,
    int (-16384) * a ^ 2 * b ^ 2 * (-int 8 * g * (g ^ 2 - int 4 * g * a + int 2 * a ^ 2 + a *
      b)) * (x * z ^ 2 * y * (int 1 - int 2 * x) * (int 1 - z)),
    int (-16384) * a ^ 2 * b ^ 2 * (int 8 * (g - a) * (g ^ 2 - int 4 * g * b + a * b + int 2 * b
      ^ 2)) * (y * x ^ 2 * z * (int 1 - int 2 * y) * (int 1 - x)),
    int (-16384) * a ^ 2 * b ^ 2 * (int 8 * (g - a) * (g ^ 2 + a * b)) * (z * x ^ 2 * y * (int 1
      - int 2 * z) * (int 1 - x)),
    int (-8192) * a ^ 3 * b * (-int 16 * g * (g - a)) * (z * x ^ 2 * (int 1 - int 2 * x)) * D,
    int (-8192) * a * b ^ 2 * c * (int 8 * (g - a) * (g - b)) * (x * y ^ 2 * (int 1 - int 2 *
      y)) * D,
    int 16384 * a ^ 2 * b ^ 2 * (int 8 * (g ^ 2 - a * b) * (g - a - b)) * (x * z * y * ((int 2 *
      x - int 1) * z ^ 2 + x * z * (int 2 * x - int 3) + x * (int 1 - x) + z)),
    int 4096 * a * b ^ 2 * (int 8 * (int 2 * g - b) * (g ^ 2 - int 4 * g * a + int 2 * a ^ 2 + a
      * b)) * (y * x * (z - y) * (int 1 - int 2 * y)) * D + int 4096 * b ^ 2 * (int 8 * (int 2 *
      g - b) * (g ^ 2 - int 4 * g * a + int 2 * a ^ 2 + a * b)) * (y * (int 1 - int 2 * y)) * D
      ^ 2,
    int (-4096) * a * b ^ 2 * (-int 4 * (g ^ 2 + a * b) * (a - b)) * (y * z * (x - y) * (int 1 -
      int 2 * y)) * D + int (-4096) * a * b * (-int 4 * (g ^ 2 + a * b) * (a - b)) * (x * (int 1
      - int 2 * x)) * D ^ 2]

/-- The terms with the coefficients `coefA`. -/
def stdExprA (a b g x y : CertExpr) : Fin 12 → CertExpr :=
  let c := thirdExpr a b g
  let z := int 1 - x - y
  let D := denExpr a b g x y
  ![
    int (-4096) * a ^ 3 * b ^ 2 * (-int 2 * (g - b)) * (x * y) * D + int (-4096) * a ^ 3 * b *
      (-int 2 * (g - b)) * (x * (int 1 - int 2 * x)) * D ^ 2,
    int (-4096) * a ^ 2 * b ^ 2 * (int 4 * (g ^ 2 - a * b)) * (z * y) * D + int (-4096) * a ^ 2
      * b * (int 4 * (g ^ 2 - a * b)) * (x * (int 1 - int 2 * x)) * D ^ 2,
    int (-8192) * a ^ 3 * b ^ 2 * (int 3 * g - a - int 2 * b) * (x * y * (int 1 - int 2 * x) *
      (x + y) * z ^ 2 * (a - b + c)) + int (-8192) * a ^ 3 * b ^ 2 * (int 3 * g - a - int 2 * b)
      * ((int 1 - x) * x * (x + y) * z) * D + int (-8192) * a ^ 2 * b ^ 2 * (int 3 * g - a -
      int 2 * b) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-8192) * a ^ 2 * b ^ 2 * (int 2 * g * (int 2 * g - int 3 * a)) * (z * y * (int 1 -
      int 2 * z) * (z + y) * x ^ 2 * (a - c + b)) + int (-8192) * a ^ 2 * b ^ 2 * (int 2 * g *
      (int 2 * g - int 3 * a)) * ((int 1 - z) * z * (z + y) * x) * D + int (-8192) * a * b ^ 2 *
      (int 2 * g * (int 2 * g - int 3 * a)) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-16384) * a ^ 3 * b ^ 2 * (g ^ 2 - int 4 * g * a - g * b + int 2 * a ^ 2 + int 2 * a *
      b) * (x * z ^ 2 * y * (int 1 - int 2 * x) * (int 1 - z)),
    int (-16384) * a ^ 2 * b ^ 2 * ((g - b) * (int 4 * g ^ 2 - int 11 * g * a + int 5 * a ^ 2 +
      int 2 * a * b)) * (y * x ^ 2 * z * (int 1 - int 2 * y) * (int 1 - x)),
    int (-16384) * a ^ 3 * b ^ 2 * (-int 5 * g ^ 2 + int 5 * g * a + g * b + a * b) * (z * x ^ 2
      * y * (int 1 - int 2 * z) * (int 1 - x)),
    int (-8192) * a ^ 3 * b * (-int 2 * (int 2 * g ^ 2 - int 3 * g * a + a ^ 2 + a * b)) * (z *
      x ^ 2 * (int 1 - int 2 * x)) * D,
    int (-8192) * a ^ 2 * b ^ 2 * c * (-int 2 * g + a + b) * (x * y ^ 2 * (int 1 - int 2 * y)) *
      D,
    int 16384 * a ^ 3 * b ^ 2 * (-(g - b) * (g - a - b)) * (x * z * y * ((int 2 * x - int 1) * z
      ^ 2 + x * z * (int 2 * x - int 3) + x * (int 1 - x) + z)),
    int 4096 * a * b ^ 2 * (int 4 * g ^ 3 - int 12 * g ^ 2 * a + int 14 * g * a ^ 2 + int 3 * g
      * a * b - int 4 * a ^ 3 - int 4 * a ^ 2 * b - a * b ^ 2) * (y * x * (z - y) * (int 1 -
      int 2 * y)) * D + int 4096 * b ^ 2 * (int 4 * g ^ 3 - int 12 * g ^ 2 * a + int 14 * g * a
      ^ 2 + int 3 * g * a * b - int 4 * a ^ 3 - int 4 * a ^ 2 * b - a * b ^ 2) * (y * (int 1 -
      int 2 * y)) * D ^ 2,
    int (-2048) * a * b ^ 2 * (int 4 * g ^ 3 - int 2 * g ^ 2 * a + int 3 * g * a ^ 2 - int 5 * g
      * a * b + int 3 * a ^ 2 * b + a * b ^ 2) * (y * z * (x - y) * (int 1 - int 2 * y)) * D +
      int (-2048) * a * b * (int 4 * g ^ 3 - int 2 * g ^ 2 * a + int 3 * g * a ^ 2 - int 5 * g *
      a * b + int 3 * a ^ 2 * b + a * b ^ 2) * (x * (int 1 - int 2 * x)) * D ^ 2]

/-- The terms with the coefficients `coefB`. -/
def stdExprB (a b g x y : CertExpr) : Fin 12 → CertExpr :=
  let c := thirdExpr a b g
  let z := int 1 - x - y
  let D := denExpr a b g x y
  ![
    int (-4096) * a ^ 2 * b ^ 3 * (-int 2 * (g - a)) * (x * y) * D + int (-4096) * a ^ 2 * b ^ 2
      * (-int 2 * (g - a)) * (x * (int 1 - int 2 * x)) * D ^ 2,
    int 0,
    int (-8192) * a ^ 2 * b ^ 3 * (int 3 * g - int 2 * a - b) * (x * y * (int 1 - int 2 * x) *
      (x + y) * z ^ 2 * (a - b + c)) + int (-8192) * a ^ 2 * b ^ 3 * (int 3 * g - int 2 * a - b)
      * ((int 1 - x) * x * (x + y) * z) * D + int (-8192) * a * b ^ 3 * (int 3 * g - int 2 * a -
      b) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-8192) * a ^ 2 * b ^ 3 * (-int 2 * (int 2 * g - int 2 * a - b)) * (z * y * (int 1 -
      int 2 * z) * (z + y) * x ^ 2 * (a - c + b)) + int (-8192) * a ^ 2 * b ^ 3 * (-int 2 *
      (int 2 * g - int 2 * a - b)) * ((int 1 - z) * z * (z + y) * x) * D + int (-8192) * a * b ^
      3 * (-int 2 * (int 2 * g - int 2 * a - b)) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-16384) * a ^ 2 * b ^ 3 * ((g - a) * (int 3 * g - int 2 * a)) * (x * z ^ 2 * y * (int 1
      - int 2 * x) * (int 1 - z)),
    int (-16384) * a ^ 2 * b ^ 2 * (int 6 * g ^ 3 - int 4 * g ^ 2 * a - int 13 * g ^ 2 * b +
      int 6 * g * a * b + int 10 * g * b ^ 2 + a ^ 2 * b - int 4 * a * b ^ 2 - int 2 * b ^ 3) *
      (y * x ^ 2 * z * (int 1 - int 2 * y) * (int 1 - x)),
    int (-16384) * a ^ 2 * b ^ 2 * (int 6 * g ^ 3 - int 4 * g ^ 2 * a - int 3 * g ^ 2 * b -
      int 2 * g * a * b + a ^ 2 * b) * (z * x ^ 2 * y * (int 1 - int 2 * z) * (int 1 - x)),
    int (-8192) * a ^ 2 * b * (int 2 * (int 2 * g ^ 3 - int 2 * g ^ 2 * a + int 2 * g * a * b -
      a ^ 2 * b)) * (z * x ^ 2 * (int 1 - int 2 * x)) * D,
    int (-8192) * a * b ^ 3 * c * (-int 2 * g + a + b) * (x * y ^ 2 * (int 1 - int 2 * y)) * D,
    int 16384 * a ^ 2 * b ^ 3 * (-(g - a) * (g - a - b)) * (x * z * y * ((int 2 * x - int 1) * z
      ^ 2 + x * z * (int 2 * x - int 3) + x * (int 1 - x) + z)),
    int 4096 * a * b ^ 2 * ((g - a) * (int 4 * g ^ 2 - int 10 * g * b + int 4 * a * b + int 3 *
      b ^ 2)) * (y * x * (z - y) * (int 1 - int 2 * y)) * D + int 4096 * b ^ 2 * ((g - a) *
      (int 4 * g ^ 2 - int 10 * g * b + int 4 * a * b + int 3 * b ^ 2)) * (y * (int 1 - int 2 *
      y)) * D ^ 2,
    int (-2048) * a * b ^ 2 * (-int 4 * g ^ 3 + int 2 * g ^ 2 * b + int 5 * g * a * b - int 3 *
      g * b ^ 2 - a ^ 2 * b - int 3 * a * b ^ 2) * (y * z * (x - y) * (int 1 - int 2 * y)) * D +
      int (-2048) * a * b * (-int 4 * g ^ 3 + int 2 * g ^ 2 * b + int 5 * g * a * b - int 3 * g
      * b ^ 2 - a ^ 2 * b - int 3 * a * b ^ 2) * (x * (int 1 - int 2 * x)) * D ^ 2]

/-- The terms with the coefficients `coefO`. -/
def stdExprO (a b g x y : CertExpr) : Fin 12 → CertExpr :=
  let c := thirdExpr a b g
  let z := int 1 - x - y
  let D := denExpr a b g x y
  ![
    int 0,
    int 0,
    int (-8192) * a ^ 2 * b ^ 2 * c * (int 2) * (x * y * (int 1 - int 2 * x) * (x + y) * z ^ 2 *
      (a - b + c)) + int (-8192) * a ^ 2 * b ^ 2 * c * (int 2) * ((int 1 - x) * x * (x + y) * z)
      * D + int (-8192) * a * b ^ 2 * c * (int 2) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-8192) * a ^ 2 * b ^ 2 * (int 4 * (g - b)) * (z * y * (int 1 - int 2 * z) * (z + y) * x
      ^ 2 * (a - c + b)) + int (-8192) * a ^ 2 * b ^ 2 * (int 4 * (g - b)) * ((int 1 - z) * z *
      (z + y) * x) * D + int (-8192) * a * b ^ 2 * (int 4 * (g - b)) * (y * (int 1 - int 2 * y))
      * D ^ 2,
    int (-16384) * a ^ 2 * b ^ 2 * (-int 4 * (g - a) ^ 2) * (x * z ^ 2 * y * (int 1 - int 2 * x)
      * (int 1 - z)),
    int (-16384) * a ^ 2 * b * (-int 4 * (g - b) ^ 3) * (y * x ^ 2 * z * (int 1 - int 2 * y) *
      (int 1 - x)),
    int (-16384) * a ^ 2 * b * (-int 4 * g ^ 2 * (g - b)) * (z * x ^ 2 * y * (int 1 - int 2 * z)
      * (int 1 - x)),
    int (-8192) * a ^ 3 * b * (-int 4 * (g - a)) * (z * x ^ 2 * (int 1 - int 2 * x)) * D,
    int (-8192) * a * b ^ 2 * c * (int 2 * (int 2 * g - a - b)) * (x * y ^ 2 * (int 1 - int 2 *
      y)) * D,
    int 0,
    int 4096 * a * b ^ 2 * (int 4 * (g - a) * (int 3 * g - int 2 * a - b)) * (y * x * (z - y) *
      (int 1 - int 2 * y)) * D + int 4096 * b ^ 2 * (int 4 * (g - a) * (int 3 * g - int 2 * a -
      b)) * (y * (int 1 - int 2 * y)) * D ^ 2,
    int (-4096) * a * b ^ 2 * (-int 2 * g * (a - b)) * (y * z * (x - y) * (int 1 - int 2 * y)) *
      D + int (-4096) * a * b * (-int 2 * g * (a - b)) * (x * (int 1 - int 2 * x)) * D ^ 2]

/-- The value of the denominator. -/
theorem ev_denExpr (v : Fin 11 → ℝ) (a b g x y : CertExpr) :
    ev v (denExpr a b g x y) =
      denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) := by
  simp [denExpr, thirdExpr, denA]

/-- The comparison of one generated term with the product of its coefficient and integrand. -/
def StdEq (v : Fin 11 → ℝ) (a b g x y : CertExpr)
    (e : CertExpr → CertExpr → CertExpr → CertExpr → CertExpr → Fin 12 → CertExpr)
    (c : ℝ → ℝ → ℝ → Fin 12 → ℝ) (i : Fin 12) : Prop :=
  ev v (e a b g x y i) =
    256 * (ev v a ^ 3 * ev v b ^ 3 * (ev v a + ev v b - 2 * ev v g)) *
      (c (ev v a) (ev v b) (ev v g) i *
        loopStd (ev v a) (ev v b) (ev v a + ev v b - 2 * ev v g) (ev v x) (ev v y) i) *
      denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ^ 3

variable {v : Fin 11 → ℝ} {a b g x y : CertExpr}

private theorem ev_stdExprX_0 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 0 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_1 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 1 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_2 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 2 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_3 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 3 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_4 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 4 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_5 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 5 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_6 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 6 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_7 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 7 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_8 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 8 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_9 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 9 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_10 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 10 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprX_11 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprX coefX 11 := by
  unfold StdEq
  simp only [stdExprX, coefX, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

theorem ev_stdExprX (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    ∀ i, StdEq v a b g x y stdExprX coefX i
  | 0 => ev_stdExprX_0 ha hb hc hD
  | 1 => ev_stdExprX_1 ha hb hc hD
  | 2 => ev_stdExprX_2 ha hb hc hD
  | 3 => ev_stdExprX_3 ha hb hc hD
  | 4 => ev_stdExprX_4 ha hb hc hD
  | 5 => ev_stdExprX_5 ha hb hc hD
  | 6 => ev_stdExprX_6 ha hb hc hD
  | 7 => ev_stdExprX_7 ha hb hc hD
  | 8 => ev_stdExprX_8 ha hb hc hD
  | 9 => ev_stdExprX_9 ha hb hc hD
  | 10 => ev_stdExprX_10 ha hb hc hD
  | 11 => ev_stdExprX_11 ha hb hc hD

private theorem ev_stdExprA_0 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 0 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_1 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 1 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_2 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 2 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_3 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 3 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_4 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 4 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_5 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 5 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_6 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 6 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_7 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 7 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_8 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 8 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_9 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 9 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_10 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 10 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprA_11 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprA coefA 11 := by
  unfold StdEq
  simp only [stdExprA, coefA, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

theorem ev_stdExprA (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    ∀ i, StdEq v a b g x y stdExprA coefA i
  | 0 => ev_stdExprA_0 ha hb hc hD
  | 1 => ev_stdExprA_1 ha hb hc hD
  | 2 => ev_stdExprA_2 ha hb hc hD
  | 3 => ev_stdExprA_3 ha hb hc hD
  | 4 => ev_stdExprA_4 ha hb hc hD
  | 5 => ev_stdExprA_5 ha hb hc hD
  | 6 => ev_stdExprA_6 ha hb hc hD
  | 7 => ev_stdExprA_7 ha hb hc hD
  | 8 => ev_stdExprA_8 ha hb hc hD
  | 9 => ev_stdExprA_9 ha hb hc hD
  | 10 => ev_stdExprA_10 ha hb hc hD
  | 11 => ev_stdExprA_11 ha hb hc hD

private theorem ev_stdExprB_0 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 0 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_1 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 1 := by
  unfold StdEq
  simp only [stdExprB, coefB, Matrix.cons_val, ev_int]; push_cast; ring

private theorem ev_stdExprB_2 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 2 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_3 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 3 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_4 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 4 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_5 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 5 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_6 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 6 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_7 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 7 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_8 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 8 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_9 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 9 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_10 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 10 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprB_11 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprB coefB 11 := by
  unfold StdEq
  simp only [stdExprB, coefB, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

theorem ev_stdExprB (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    ∀ i, StdEq v a b g x y stdExprB coefB i
  | 0 => ev_stdExprB_0 ha hb hc hD
  | 1 => ev_stdExprB_1 ha hb hc hD
  | 2 => ev_stdExprB_2 ha hb hc hD
  | 3 => ev_stdExprB_3 ha hb hc hD
  | 4 => ev_stdExprB_4 ha hb hc hD
  | 5 => ev_stdExprB_5 ha hb hc hD
  | 6 => ev_stdExprB_6 ha hb hc hD
  | 7 => ev_stdExprB_7 ha hb hc hD
  | 8 => ev_stdExprB_8 ha hb hc hD
  | 9 => ev_stdExprB_9 ha hb hc hD
  | 10 => ev_stdExprB_10 ha hb hc hD
  | 11 => ev_stdExprB_11 ha hb hc hD

private theorem ev_stdExprO_0 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 0 := by
  unfold StdEq
  simp only [stdExprO, coefO, Matrix.cons_val, ev_int]; push_cast; ring

private theorem ev_stdExprO_1 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 1 := by
  unfold StdEq
  simp only [stdExprO, coefO, Matrix.cons_val, ev_int]; push_cast; ring

private theorem ev_stdExprO_2 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 2 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_3 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 3 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_4 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 4 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_5 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 5 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_6 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 6 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_7 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 7 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_8 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 8 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_9 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 9 := by
  unfold StdEq
  simp only [stdExprO, coefO, Matrix.cons_val, ev_int]; push_cast; ring

private theorem ev_stdExprO_10 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 10 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

private theorem ev_stdExprO_11 (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    StdEq v a b g x y stdExprO coefO 11 := by
  unfold StdEq
  simp only [stdExprO, coefO, loopStd, Matrix.cons_val, ev_add', ev_mul', ev_sub', ev_neg',
    ev_pow', ev_int, ev_denExpr, thirdExpr]
  push_cast
  generalize denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) = D at *
  generalize ev v a + ev v b - 2 * ev v g = c at *
  field_simp
  ring

theorem ev_stdExprO (ha : ev v a ≠ 0) (hb : ev v b ≠ 0)
    (hc : ev v a + ev v b - 2 * ev v g ≠ 0)
    (hD : denA (ev v a + ev v b - 2 * ev v g) (ev v a) (ev v b) (ev v x) (ev v y) ≠ 0) :
    ∀ i, StdEq v a b g x y stdExprO coefO i
  | 0 => ev_stdExprO_0 ha hb hc hD
  | 1 => ev_stdExprO_1 ha hb hc hD
  | 2 => ev_stdExprO_2 ha hb hc hD
  | 3 => ev_stdExprO_3 ha hb hc hD
  | 4 => ev_stdExprO_4 ha hb hc hD
  | 5 => ev_stdExprO_5 ha hb hc hD
  | 6 => ev_stdExprO_6 ha hb hc hD
  | 7 => ev_stdExprO_7 ha hb hc hD
  | 8 => ev_stdExprO_8 ha hb hc hD
  | 9 => ev_stdExprO_9 ha hb hc hD
  | 10 => ev_stdExprO_10 ha hb hc hD
  | 11 => ev_stdExprO_11 ha hb hc hD

end QED.TotalProof.Lbl

end
