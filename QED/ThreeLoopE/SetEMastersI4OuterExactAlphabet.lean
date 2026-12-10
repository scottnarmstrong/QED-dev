/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactFactorWeight

/-!
# Set (e), master I₄: rational representatives of the P1 alphabet

The positive parameter maps to the lower half ray by
`z = y / (1 + 2 * y)`. In this coordinate all the affine roots,
argument coefficients and complement coefficients are rational
functions with rational polynomial representatives.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Rational representatives of the five roots on the lower half ray. -/
def i4ExactOuterRoot : I4OuterRoot → I4ExactRational
  | .zero => .constant 0
  | .left => ⟨[0, 1], [1, 2]⟩
  | .right => ⟨[1, 1], [1, 2]⟩
  | .one => .constant 1
  | .prod => ⟨[0, 1, 1], [1, 4, 4]⟩

theorem i4_exact_outer_root_value {y : ℝ} (hy : 0 < y) (r : I4OuterRoot) :
    (i4ExactOuterRoot r).value y = r.value (y / (1 + 2 * y)) := by
  have hn : 1 + y * 2 ≠ 0 := by positivity
  cases r with
  | zero => simp [i4ExactOuterRoot, I4OuterRoot.value, i4_exact_rational_value_constant]
  | one => simp [i4ExactOuterRoot, I4OuterRoot.value, i4_exact_rational_value_constant]
  | left =>
    simp [i4ExactOuterRoot, I4OuterRoot.value, I4ExactRational.value, I4ExactPolynomial.value]
    ring_nf
  | right =>
    simp [i4ExactOuterRoot, I4OuterRoot.value, I4ExactRational.value, I4ExactPolynomial.value]
    rw [mul_comm (2 : ℝ) y]
    field_simp [hn]
    ring
  | prod =>
    simp [i4ExactOuterRoot, I4OuterRoot.value, I4ExactRational.value, I4ExactPolynomial.value]
    have h : 1 + y * (4 + y * 4) = (1 + y * 2) ^ 2 := by ring
    rw [h]
    field_simp [show 1 + y * 2 ≠ 0 by positivity]
    ring

/-- Checked affine factors of the P1 dilogarithm arguments. -/
def i4ExactArgData (a : I4OuterArg) : I4ExactRational × List (ℤ × I4ExactRational) :=
  let Z := i4ExactOuterRoot .left
  let C := i4ExactOuterRoot .right
  let K := i4ExactOuterRoot .prod
  let o := i4ExactOuterRoot .zero
  let i := i4ExactOuterRoot .one
  match a with
  | .p => (i, [(1, o)])
  | .d => (i, [(-1, o), (1, K)])
  | .dp => (i, [(2, o), (-1, Z), (-1, C)])
  | .dps => (K, [(1, o), (-1, Z), (-1, C)])
  | .pz => (Z.neg, [(-1, Z)])
  | .pzs => (Z, [(-1, Z), (1, i)])
  | .dz => (Z.neg.div C, [(1, o), (-1, Z)])
  | .dzs => ((Z.mul Z).neg, [(-1, Z)])
  | .pc => (C.neg, [(-1, C)])
  | .pcs => (C, [(-1, C), (1, i)])
  | .dc => (C.neg.div Z, [(1, o), (-1, C)])
  | .dcs => ((C.mul C).neg, [(-1, C)])
  | .pd => (.constant (-1), [(-1, Z), (-1, C), (1, K)])
  | .pds => (i, [(-1, Z), (-1, C), (1, i), (1, K)])

/-- Checked affine factors of the complements of the P1 arguments. -/
def i4ExactCompData (a : I4OuterArg) : I4ExactRational × List (ℤ × I4ExactRational) :=
  let Z := i4ExactOuterRoot .left
  let C := i4ExactOuterRoot .right
  let K := i4ExactOuterRoot .prod
  let o := i4ExactOuterRoot .zero
  let i := i4ExactOuterRoot .one
  match a with
  | .p => (.constant (-1), [(1, i)])
  | .d => (K, [(-1, o)])
  | .dp => (.constant (-1), [(-1, Z), (-1, C), (1, K)])
  | .dps => (i, [(-1, Z), (-1, C), (1, i), (1, K)])
  | .pz => (i, [(1, o), (-1, Z)])
  | .pzs => (C, [(1, o), (-1, Z)])
  | .dz => (i.div C, [(-1, Z), (1, K)])
  | .dzs => (i, [(-1, Z), (1, K)])
  | .pc => (i, [(1, o), (-1, C)])
  | .pcs => (Z, [(1, o), (-1, C)])
  | .dc => (i.div Z, [(-1, C), (1, K)])
  | .dcs => (i, [(-1, C), (1, K)])
  | .pd => (i, [(2, o), (-1, Z), (-1, C)])
  | .pds => (K, [(1, o), (-1, Z), (-1, C)])

theorem i4_exact_arg_data_sound {y : ℝ} (hy : 0 < y) (a : I4OuterArg) :
    ((i4ExactArgData a).1.value y, i4ExactRealFactors y (i4ExactArgData a).2) =
      i4OuterArgData a (y / (1 + 2 * y)) := by
  cases a <;> simp [i4ExactArgData, i4OuterArgData, i4ExactRealFactors,
    i4_exact_outer_root_value hy, I4OuterRoot.value, i4_exact_rational_value_neg,
    i4_exact_rational_value_mul, i4_exact_rational_value_div, i4_exact_rational_value_constant,
    pow_two]

theorem i4_exact_comp_data_sound {y : ℝ} (hy : 0 < y) (a : I4OuterArg) :
    ((i4ExactCompData a).1.value y, i4ExactRealFactors y (i4ExactCompData a).2) =
      i4OuterCompData a (y / (1 + 2 * y)) := by
  cases a <;> simp [i4ExactCompData, i4OuterCompData, i4ExactRealFactors,
    i4_exact_outer_root_value hy, I4OuterRoot.value, i4_exact_rational_value_div,
    i4_exact_rational_value_constant]

end QED.ThreeLoopE

end
