/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactAtom

/-!
# Set (e), master I₄: rational representatives of the P1 weights

Each rational coefficient in the reciprocal partial fractions is
evaluated in the positive coordinate.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Rational coefficients of the polynomial and simple-pole weights. -/
def i4ExactWeightData (j : I4OuterSector) (g : I4OuterWeightGroup) :
    List (I4ExactRational × I4OuterWeight) :=
  let Z := i4ExactOuterRoot .left
  let C := i4ExactOuterRoot .right
  let C₂ := C.mul C
  let Z₂ := Z.mul Z
  let D : I4ExactRational := ⟨[1], [1, 2]⟩
  let A (q : ℚ) (r : I4ExactRational) := (I4ExactRational.constant q).div r
  let B (q : ℚ) (r s : I4ExactRational) := ((I4ExactRational.constant q).mul r).div s
  match j, g with
  | .low, .a => [(A (-1) (C.mul D), .pole .left), (A 1 (D.mul Z), .pole .right)]
  | .low, .b => [(A 3 (C₂.mul Z₂), .poly true)]
  | .low, .bZero => [(A (-3) (C₂.mul Z₂), .pole .one), (A (-3) (C₂.mul Z₂), .poly false)]
  | .low, .bLeft => [(A 3 C₂, .pole .left), (A 3 (C₂.mul Z), .poly false)]
  | .low, .bRight => [(A 3 Z₂, .pole .right), (A 3 (C.mul Z₂), .poly false)]
  | .low, .bProd =>
    [(B 3 Z (C₂.mul D), .pole .left), (B (-3) C (D.mul Z₂), .pole .right),
      (A (-3) (C₂.mul Z₂), .poly false)]
  | .low, .jLeft | .low, .jLeftComp | .low, .jRight | .low, .jRightComp => []
  | .mid, .a => [(A (-1) (C.mul D), .pole .left), (A 1 (C.mul D), .pole .right)]
  | .mid, .b => [(A 3 (C₂.mul Z), .poly false)]
  | .mid, .bZero => [(A (-3) (C₂.mul Z), .pole .one)]
  | .mid, .bLeft => [(A 3 C₂, .pole .left)]
  | .mid, .bRight => [(A 3 (C.mul Z), .pole .right)]
  | .mid, .bProd => [(B 3 Z (C₂.mul D), .pole .left), (A (-3) (D.mul Z), .pole .right)]
  | .mid, .jLeft => [(A 1 (C.mul D), .pole .left), (A (-1) (C.mul D), .pole .right)]
  | .mid, .jLeftComp => [(A 1 (C.mul Z), .pole .right)]
  | .mid, .jRight | .mid, .jRightComp => []
  | .high, .a => [(A (-1) (D.mul Z), .pole .left), (A 1 (C.mul D), .pole .right)]
  | .high, .b => [(A (-3) (C₂.mul Z₂), .poly true), (A 3 (C₂.mul Z₂), .poly false)]
  | .high, .bZero => [(A 3 (C₂.mul Z₂), .poly false)]
  | .high, .bLeft => [(A 3 (C.mul Z), .pole .left), (A (-3) (C₂.mul Z), .poly false)]
  | .high, .bRight => [(A 3 (C.mul Z), .pole .right), (A (-3) (C.mul Z₂), .poly false)]
  | .high, .bProd =>
    [(A 3 (C.mul D), .pole .left), (A (-3) (D.mul Z), .pole .right),
      (A 3 (C₂.mul Z₂), .poly false)]
  | .high, .jLeft => [(A 1 (C.mul D), .pole .left), (A (-1) (C.mul D), .pole .right)]
  | .high, .jLeftComp => [(A 1 (C.mul Z), .pole .right)]
  | .high, .jRight => [(A 1 (D.mul Z), .pole .left), (A (-1) (D.mul Z), .pole .right)]
  | .high, .jRightComp => [(A 1 (C.mul Z), .pole .left)]

theorem i4_exact_weight_data_sound {y : ℝ} (hy : 0 < y)
    (j : I4OuterSector) (g : I4OuterWeightGroup) :
    ((i4ExactWeightData j g).map fun q => (q.1.value y, q.2)) =
      i4OuterWeightData j g (y / (1 + 2 * y)) := by
  have hD : (⟨[1], [1, 2]⟩ : I4ExactRational).value y = 1 - 2 * (y / (1 + 2 * y)) := by
    simp [I4ExactRational.value, I4ExactPolynomial.value]
    rw [mul_comm (2 : ℝ) y]
    field_simp [show 1 + y * 2 ≠ 0 by positivity]
    ring
  cases j <;> cases g <;> simp [i4ExactWeightData, i4OuterWeightData, hD,
    i4_exact_outer_root_value hy, I4OuterRoot.value, i4_exact_rational_value_constant,
    i4_exact_rational_value_div, i4_exact_rational_value_mul, pow_two]

end QED.ThreeLoopE

end
