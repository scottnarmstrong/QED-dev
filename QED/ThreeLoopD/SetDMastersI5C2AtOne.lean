/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Prim
public import QED.Polylog.HPLAlt4Rel
public import QED.Polylog.HPLAlt5Rel
public import QED.Polylog.HPLValues
public import QED.Polylog.HPLValues3
public import QED.Polylog.HPLValues4
public import QED.Polylog.HPLValues5
public import QED.Polylog.HPLValuesAlt4
public import QED.Polylog.HPLValuesAlt5A
public import QED.Polylog.HPLValuesAlt5B
public import QED.Polylog.HPLValuesTrailing

/-!
# The finite-radius endpoint of the second radial primitive
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private noncomputable def i5Phi2EndpointForm (x : ℝ) : ℝ :=
    (((((((4 / 3 * x ^ 2 * π ^ 2 + 2 * x ^ 2 * zeta3) / x) + (((-1 / 6 * x ^ 2 * π ^ 2 - 26 * x ^ 2
      + 1 / 6 * π ^ 2 + 26) / x * hpl [negOne] x) + ((-40 * x ^ 2 - 2 / 3 * x * π ^ 2 - 2 * x *
      zeta3 - 66 * x) / x * hpl [zero] x))) + (((-7 / 6 * x * π ^ 2 - 2 * x * zeta3 + 66 * x + 1 /
      2 * π ^ 2 + 2 * zeta3 + 40) / x * ((1 - x) * hpl [one] x)) + (((16 * x ^ 2 - 16) / x * hpl
      [negOne, negOne] x) + ((4 * x ^ 2 + 4 * x) / x * hpl [negOne, zero] x)))) + ((((10 * x ^ 2 -
      10) / x * hpl [negOne, one] x) + (((1 / 6 * x ^ 2 * π ^ 2 + 20 * x ^ 2 + 26 * x + 1 / 6 * π ^
      2 + 26) / x * hpl [zero, negOne] x) + ((-8 * x ^ 2 - 2 / 3 * x * π ^ 2 - 4 * x) / x * hpl
      [zero, zero] x))) + (((-4 * x ^ 2 - 2 / 3 * x * π ^ 2 - 38 * x + 40) / x * hpl [zero, one] x)
      + (((-10 * x - 10) / x * ((1 - x) * hpl [one, negOne] x)) + ((44 * x + 2 / 3 * π ^ 2 + 4) / x
      * ((1 - x) * hpl [one, zero] x)))))) + (((((-2 / 3 * x * π ^ 2 + 60 * x + 2 / 3 * π ^ 2 + 48)
      / x * ((1 - x) * hpl [one, one] x)) + (((-2 * x ^ 2 + 2) / x * hpl [negOne, negOne, zero] x)
      + ((-4 * x ^ 2 + 4) / x * hpl [negOne, negOne, one] x))) + (((-2 * x ^ 2 + 2) / x * hpl
      [negOne, zero, negOne] x) + (((-3 * x ^ 2 - 8 * x - 5) / x * hpl [negOne, zero, zero] x) +
      ((2 * x ^ 2 - 8 * x - 10) / x * hpl [negOne, zero, one] x)))) + ((((-4 * x ^ 2 + 4) / x * hpl
      [negOne, one, negOne] x) + (((2 * x ^ 2 - 8 * x - 10) / x * hpl [negOne, one, zero] x) + ((12
      * x ^ 2 - 12) / x * hpl [negOne, one, one] x))) + ((((-20 * x ^ 2 - 4 * x - 16) / x * hpl
      [zero, negOne, negOne] x) + ((8 * x) / x * hpl [zero, negOne, zero] x)) + (((6 * x ^ 2 + 8 *
      x - 10) / x * hpl [zero, negOne, one] x) + ((24 * x ^ 2 - 28 * x + 26) / x * hpl [zero, zero,
      negOne] x)))))) + ((((((5 * x ^ 2 + 21 * x) / x * hpl [zero, zero, zero] x) + (((2 * x ^ 2 -
      10 * x + 32) / x * hpl [zero, zero, one] x) + ((6 * x ^ 2 + 8 * x - 10) / x * hpl [zero, one,
      negOne] x))) + (((2 * x ^ 2 - 2 / 3 * x * π ^ 2 + 14 * x + 12) / x * hpl [zero, one, zero] x)
      + (((20 * x ^ 2 - 16 * x + 48) / x * hpl [zero, one, one] x) + ((4 * x + 4) / x * ((1 - x) *
      hpl [one, negOne, negOne] x))))) + ((((-2 * x - 10) / x * ((1 - x) * hpl [one, negOne, zero]
      x)) + (((-12 * x - 12) / x * ((1 - x) * hpl [one, negOne, one] x)) + ((-42 * x + 26) / x *
      ((1 - x) * hpl [one, zero, negOne] x)))) + ((((6 * x - 16) / x * ((1 - x) * hpl [one, zero,
      zero] x)) + ((8 * x + 20) / x * ((1 - x) * hpl [one, zero, one] x))) + (((-12 * x - 12) / x *
      ((1 - x) * hpl [one, one, negOne] x)) + ((32 * x - 4) / x * ((1 - x) * hpl [one, one, zero]
      x)))))) + (((((28 * x + 28) / x * ((1 - x) * hpl [one, one, one] x)) + (((4 * x ^ 2 - 4) / x
      * hpl [negOne, zero, zero, one] x) + ((-4 * x ^ 2 + 4) / x * hpl [negOne, one, zero, zero]
      x))) + (((2 * x ^ 2 + 2) / x * hpl [zero, negOne, negOne, zero] x) + (((4 * x ^ 2 + 4) / x *
      hpl [zero, negOne, negOne, one] x) + ((2 * x ^ 2 + 2) / x * hpl [zero, negOne, zero, negOne]
      x)))) + ((((-x ^ 2 - 4 * x - 5) / x * hpl [zero, negOne, zero, zero] x) + (((-2 * x ^ 2 - 10)
      / x * hpl [zero, negOne, zero, one] x) + ((4 * x ^ 2 + 4) / x * hpl [zero, negOne, one,
      negOne] x))) + ((((-2 * x ^ 2 - 10) / x * hpl [zero, negOne, one, zero] x) + ((-12 * x ^ 2 -
      12) / x * hpl [zero, negOne, one, one] x)) + (((-16 * x ^ 2 + 36 * x - 16) / x * hpl [zero,
      zero, negOne, negOne] x) + ((3 * x ^ 2 - 22 * x + 3) / x * hpl [zero, zero, negOne, zero]
      x))))))) + (((((((4 * x ^ 2 - 16 * x - 4) / x * hpl [zero, zero, negOne, one] x) + (((8 * x ^
      2 - 50 * x + 20) / x * hpl [zero, zero, zero, negOne] x) + ((19 * x) / x * hpl [zero, zero,
      zero, zero] x))) + (((-7 * x ^ 2 - 4 * x + 17) / x * hpl [zero, zero, zero, one] x) + (((4 *
      x ^ 2 - 16 * x - 4) / x * hpl [zero, zero, one, negOne] x) + ((-3 * x ^ 2 + 12 * x + 9) / x *
      hpl [zero, zero, one, zero] x)))) + ((((6 * x ^ 2 - 8 * x + 30) / x * hpl [zero, zero, one,
      one] x) + (((4 * x ^ 2 + 4) / x * hpl [zero, one, negOne, negOne] x) + ((-2 * x ^ 2 - 10) / x
      * hpl [zero, one, negOne, zero] x))) + (((-12 * x ^ 2 - 12) / x * hpl [zero, one, negOne,
      one] x) + (((-24 * x + 8) / x * hpl [zero, one, zero, negOne] x) + ((3 * x ^ 2 + 28 * x - 1)
      / x * hpl [zero, one, zero, zero] x))))) + (((((8 * x ^ 2 + 20) / x * hpl [zero, one, zero,
      one] x) + (((-12 * x ^ 2 - 12) / x * hpl [zero, one, one, negOne] x) + ((4 * x ^ 2 + 16 * x +
      8) / x * hpl [zero, one, one, zero] x))) + (((28 * x ^ 2 + 28) / x * hpl [zero, one, one,
      one] x) + (((4 * x + 4) / x * ((1 - x) * hpl [one, negOne, zero, zero] x)) + ((36 * x - 36) /
      x * ((1 - x) * hpl [one, zero, negOne, negOne] x))))) + ((((-6 * x + 22) / x * ((1 - x) * hpl
      [one, zero, negOne, zero] x)) + (((-16 * x + 16) / x * ((1 - x) * hpl [one, zero, negOne,
      one] x)) + ((-26 * x + 50) / x * ((1 - x) * hpl [one, zero, zero, negOne] x)))) + ((((-5 * x
      - 19) / x * ((1 - x) * hpl [one, zero, zero, zero] x)) + ((4 * x - 4) / x * ((1 - x) * hpl
      [one, zero, zero, one] x))) + (((-16 * x + 16) / x * ((1 - x) * hpl [one, zero, one, negOne]
      x)) + ((4 * x - 12) / x * ((1 - x) * hpl [one, zero, one, zero] x))))))) + ((((((-8 * x + 8)
      / x * ((1 - x) * hpl [one, zero, one, one] x)) + (((-24 * x + 24) / x * ((1 - x) * hpl [one,
      one, zero, negOne] x)) + ((4 * x - 20) / x * ((1 - x) * hpl [one, one, zero, zero] x)))) +
      (((16 * x - 16) / x * ((1 - x) * hpl [one, one, one, zero] x)) + (((8 * x) / x * hpl [zero,
      negOne, zero, zero, one] x) + ((-8 * x) / x * hpl [zero, negOne, one, zero, zero] x)))) +
      ((((4 * x) / x * hpl [zero, zero, negOne, zero, zero] x) + (((8 * x) / x * hpl [zero, zero,
      negOne, zero, one] x) + ((8 * x) / x * hpl [zero, zero, negOne, one, zero] x))) + ((((8 * x)
      / x * hpl [zero, zero, zero, negOne, one] x) + ((-12 * x) / x * hpl [zero, zero, zero, zero,
      negOne] x)) + (((-24 * x) / x * hpl [zero, zero, zero, zero, one] x) + ((8 * x) / x * hpl
      [zero, zero, zero, one, negOne] x))))) + (((((-12 * x) / x * hpl [zero, zero, zero, one,
      zero] x) + (((-24 * x) / x * hpl [zero, zero, zero, one, one] x) + ((8 * x) / x * hpl [zero,
      zero, one, negOne, zero] x))) + (((-8 * x) / x * hpl [zero, zero, one, zero, negOne] x) +
      (((4 * x) / x * hpl [zero, zero, one, zero, zero] x) + ((-12 * x) / x * hpl [zero, zero, one,
      zero, one] x)))) + ((((-4 * x) / x * hpl [zero, zero, one, one, zero] x) + (((-8 * x) / x *
      hpl [zero, one, negOne, zero, zero] x) + ((-16 * x) / x * hpl [zero, one, zero, negOne, zero]
      x))) + ((((-24 * x) / x * hpl [zero, one, zero, zero, negOne] x) + ((24 * x) / x * hpl [zero,
      one, zero, zero, zero] x)) + (((8 * x) / x * hpl [zero, one, zero, one, zero] x) + ((16 * x)
      / x * hpl [zero, one, one, zero, zero] x)))))))

private theorem i5Phi2_eq_endpointForm {x : ℝ} (hx : x ≠ 0) :
    i5Phi2 x = i5Phi2EndpointForm x := by
  unfold i5Phi2 i5Phi2EndpointForm i5Phi2N0 i5Phi2N1 i5Phi2N2
  field_simp
  ring

private theorem i5Phi2EndpointForm_continuous : ContinuousOn i5Phi2EndpointForm (Ioc 0 1) := by
  unfold i5Phi2EndpointForm
  exact (
    (((((((i5_cont_coef (p := fun x => 4 / 3 * x ^ 2 * π ^ 2 + 2 * x ^ 2 * zeta3) (by
      fun_prop))).add (((i5_cont_coef (p := fun x => -1 / 6 * x ^ 2 * π ^ 2 - 26 * x ^ 2 + 1 / 6 *
      π ^ 2 + 26) (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [])).add
      ((i5_cont_coef (p := fun x => -40 * x ^ 2 - 2 / 3 * x * π ^ 2 - 2 * x * zeta3 - 66 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [])))).add (((i5_cont_coef (p := fun x
      => -7 / 6 * x * π ^ 2 - 2 * x * zeta3 + 66 * x + 1 / 2 * π ^ 2 + 2 * zeta3 + 40) (by
      fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one])).add (((i5_cont_coef (p := fun x => 16 * x
      ^ 2 - 16) (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [negOne])).add
      ((i5_cont_coef (p := fun x => 4 * x ^ 2 + 4 * x) (by fun_prop)).mul (i13_contOn_hpl (a :=
      negOne) (by decide) [zero]))))).add ((((i5_cont_coef (p := fun x => 10 * x ^ 2 - 10) (by
      fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [one])).add (((i5_cont_coef (p :=
      fun x => 1 / 6 * x ^ 2 * π ^ 2 + 20 * x ^ 2 + 26 * x + 1 / 6 * π ^ 2 + 26) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne])).add ((i5_cont_coef (p := fun x => -8 * x ^
      2 - 2 / 3 * x * π ^ 2 - 4 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide)
      [zero])))).add (((i5_cont_coef (p := fun x => -4 * x ^ 2 - 2 / 3 * x * π ^ 2 - 38 * x + 40)
      (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one])).add (((i5_cont_coef (p :=
      fun x => -10 * x - 10) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, negOne])).add
      ((i5_cont_coef (p := fun x => 44 * x + 2 / 3 * π ^ 2 + 4) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, zero])))))).add (((((i5_cont_coef (p := fun x => -2 / 3 * x
      * π ^ 2 + 60 * x + 2 / 3 * π ^ 2 + 48) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one,
      one])).add (((i5_cont_coef (p := fun x => -2 * x ^ 2 + 2) (by fun_prop)).mul (i13_contOn_hpl
      (a := negOne) (by decide) [negOne, zero])).add ((i5_cont_coef (p := fun x => -4 * x ^ 2 + 4)
      (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [negOne, one])))).add
      (((i5_cont_coef (p := fun x => -2 * x ^ 2 + 2) (by fun_prop)).mul (i13_contOn_hpl (a :=
      negOne) (by decide) [zero, negOne])).add (((i5_cont_coef (p := fun x => -3 * x ^ 2 - 8 * x -
      5) (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [zero, zero])).add
      ((i5_cont_coef (p := fun x => 2 * x ^ 2 - 8 * x - 10) (by fun_prop)).mul (i13_contOn_hpl (a
      := negOne) (by decide) [zero, one]))))).add ((((i5_cont_coef (p := fun x => -4 * x ^ 2 + 4)
      (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [one, negOne])).add
      (((i5_cont_coef (p := fun x => 2 * x ^ 2 - 8 * x - 10) (by fun_prop)).mul (i13_contOn_hpl (a
      := negOne) (by decide) [one, zero])).add ((i5_cont_coef (p := fun x => 12 * x ^ 2 - 12) (by
      fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [one, one])))).add ((((i5_cont_coef
      (p := fun x => -20 * x ^ 2 - 4 * x - 16) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [negOne, negOne])).add ((i5_cont_coef (p := fun x => 8 * x) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, zero]))).add (((i5_cont_coef (p := fun x =>
      6 * x ^ 2 + 8 * x - 10) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [negOne,
      one])).add ((i5_cont_coef (p := fun x => 24 * x ^ 2 - 28 * x + 26) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [zero, negOne]))))))).add ((((((i5_cont_coef (p :=
      fun x => 5 * x ^ 2 + 21 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide)
      [zero, zero])).add (((i5_cont_coef (p := fun x => 2 * x ^ 2 - 10 * x + 32) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [zero, one])).add ((i5_cont_coef (p := fun x => 6 * x
      ^ 2 + 8 * x - 10) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one,
      negOne])))).add (((i5_cont_coef (p := fun x => 2 * x ^ 2 - 2 / 3 * x * π ^ 2 + 14 * x + 12)
      (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, zero])).add (((i5_cont_coef
      (p := fun x => 20 * x ^ 2 - 16 * x + 48) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [one, one])).add ((i5_cont_coef (p := fun x => 4 * x + 4) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, negOne, negOne]))))).add ((((i5_cont_coef (p := fun x => -2
      * x - 10) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, negOne, zero])).add
      (((i5_cont_coef (p := fun x => -12 * x - 12) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl
      [one, negOne, one])).add ((i5_cont_coef (p := fun x => -42 * x + 26) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, zero, negOne])))).add ((((i5_cont_coef (p := fun x => 6 * x
      - 16) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, zero])).add ((i5_cont_coef
      (p := fun x => 8 * x + 20) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero,
      one]))).add (((i5_cont_coef (p := fun x => -12 * x - 12) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, one, negOne])).add ((i5_cont_coef (p := fun x => 32 * x -
      4) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, one, zero])))))).add
      (((((i5_cont_coef (p := fun x => 28 * x + 28) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl
      [one, one, one])).add (((i5_cont_coef (p := fun x => 4 * x ^ 2 - 4) (by fun_prop)).mul
      (i13_contOn_hpl (a := negOne) (by decide) [zero, zero, one])).add ((i5_cont_coef (p := fun x
      => -4 * x ^ 2 + 4) (by fun_prop)).mul (i13_contOn_hpl (a := negOne) (by decide) [one, zero,
      zero])))).add (((i5_cont_coef (p := fun x => 2 * x ^ 2 + 2) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, negOne, zero])).add (((i5_cont_coef (p :=
      fun x => 4 * x ^ 2 + 4) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [negOne,
      negOne, one])).add ((i5_cont_coef (p := fun x => 2 * x ^ 2 + 2) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, zero, negOne]))))).add ((((i5_cont_coef (p
      := fun x => -x ^ 2 - 4 * x - 5) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide)
      [negOne, zero, zero])).add (((i5_cont_coef (p := fun x => -2 * x ^ 2 - 10) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, zero, one])).add ((i5_cont_coef (p := fun x
      => 4 * x ^ 2 + 4) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [negOne, one,
      negOne])))).add ((((i5_cont_coef (p := fun x => -2 * x ^ 2 - 10) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, one, zero])).add ((i5_cont_coef (p := fun x
      => -12 * x ^ 2 - 12) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [negOne, one,
      one]))).add (((i5_cont_coef (p := fun x => -16 * x ^ 2 + 36 * x - 16) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [zero, negOne, negOne])).add ((i5_cont_coef (p := fun
      x => 3 * x ^ 2 - 22 * x + 3) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide)
      [zero, negOne, zero])))))))).add (((((((i5_cont_coef (p := fun x => 4 * x ^ 2 - 16 * x - 4)
      (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, negOne, one])).add
      (((i5_cont_coef (p := fun x => 8 * x ^ 2 - 50 * x + 20) (by fun_prop)).mul (i13_contOn_hpl (a
      := zero) (by decide) [zero, zero, negOne])).add ((i5_cont_coef (p := fun x => 19 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, zero, zero])))).add
      (((i5_cont_coef (p := fun x => -7 * x ^ 2 - 4 * x + 17) (by fun_prop)).mul (i13_contOn_hpl (a
      := zero) (by decide) [zero, zero, one])).add (((i5_cont_coef (p := fun x => 4 * x ^ 2 - 16 *
      x - 4) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, one, negOne])).add
      ((i5_cont_coef (p := fun x => -3 * x ^ 2 + 12 * x + 9) (by fun_prop)).mul (i13_contOn_hpl (a
      := zero) (by decide) [zero, one, zero]))))).add ((((i5_cont_coef (p := fun x => 6 * x ^ 2 - 8
      * x + 30) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, one, one])).add
      (((i5_cont_coef (p := fun x => 4 * x ^ 2 + 4) (by fun_prop)).mul (i13_contOn_hpl (a := zero)
      (by decide) [one, negOne, negOne])).add ((i5_cont_coef (p := fun x => -2 * x ^ 2 - 10) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, negOne, zero])))).add
      (((i5_cont_coef (p := fun x => -12 * x ^ 2 - 12) (by fun_prop)).mul (i13_contOn_hpl (a :=
      zero) (by decide) [one, negOne, one])).add (((i5_cont_coef (p := fun x => -24 * x + 8) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, zero, negOne])).add
      ((i5_cont_coef (p := fun x => 3 * x ^ 2 + 28 * x - 1) (by fun_prop)).mul (i13_contOn_hpl (a
      := zero) (by decide) [one, zero, zero])))))).add (((((i5_cont_coef (p := fun x => 8 * x ^ 2 +
      20) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, zero, one])).add
      (((i5_cont_coef (p := fun x => -12 * x ^ 2 - 12) (by fun_prop)).mul (i13_contOn_hpl (a :=
      zero) (by decide) [one, one, negOne])).add ((i5_cont_coef (p := fun x => 4 * x ^ 2 + 16 * x +
      8) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, one, zero])))).add
      (((i5_cont_coef (p := fun x => 28 * x ^ 2 + 28) (by fun_prop)).mul (i13_contOn_hpl (a :=
      zero) (by decide) [one, one, one])).add (((i5_cont_coef (p := fun x => 4 * x + 4) (by
      fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, negOne, zero, zero])).add ((i5_cont_coef (p
      := fun x => 36 * x - 36) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, negOne,
      negOne]))))).add ((((i5_cont_coef (p := fun x => -6 * x + 22) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, zero, negOne, zero])).add (((i5_cont_coef (p := fun x =>
      -16 * x + 16) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, negOne, one])).add
      ((i5_cont_coef (p := fun x => -26 * x + 50) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl
      [one, zero, zero, negOne])))).add ((((i5_cont_coef (p := fun x => -5 * x - 19) (by
      fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, zero, zero])).add ((i5_cont_coef (p :=
      fun x => 4 * x - 4) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, zero,
      one]))).add (((i5_cont_coef (p := fun x => -16 * x + 16) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, zero, one, negOne])).add ((i5_cont_coef (p := fun x => 4 *
      x - 12) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, zero, one, zero]))))))).add
      ((((((i5_cont_coef (p := fun x => -8 * x + 8) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl
      [one, zero, one, one])).add (((i5_cont_coef (p := fun x => -24 * x + 24) (by fun_prop)).mul
      (i13_contOn_one_sub_mul_hpl [one, one, zero, negOne])).add ((i5_cont_coef (p := fun x => 4 *
      x - 20) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl [one, one, zero, zero])))).add
      (((i5_cont_coef (p := fun x => 16 * x - 16) (by fun_prop)).mul (i13_contOn_one_sub_mul_hpl
      [one, one, one, zero])).add (((i5_cont_coef (p := fun x => 8 * x) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [negOne, zero, zero, one])).add ((i5_cont_coef (p :=
      fun x => -8 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [negOne, one,
      zero, zero]))))).add ((((i5_cont_coef (p := fun x => 4 * x) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [zero, negOne, zero, zero])).add (((i5_cont_coef (p
      := fun x => 8 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, negOne,
      zero, one])).add ((i5_cont_coef (p := fun x => 8 * x) (by fun_prop)).mul (i13_contOn_hpl (a
      := zero) (by decide) [zero, negOne, one, zero])))).add ((((i5_cont_coef (p := fun x => 8 * x)
      (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, zero, negOne, one])).add
      ((i5_cont_coef (p := fun x => -12 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [zero, zero, zero, negOne]))).add (((i5_cont_coef (p := fun x => -24 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, zero, zero, one])).add
      ((i5_cont_coef (p := fun x => 8 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [zero, zero, one, negOne])))))).add (((((i5_cont_coef (p := fun x => -12 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, zero, one, zero])).add
      (((i5_cont_coef (p := fun x => -24 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [zero, zero, one, one])).add ((i5_cont_coef (p := fun x => 8 * x) (by fun_prop)).mul
      (i13_contOn_hpl (a := zero) (by decide) [zero, one, negOne, zero])))).add (((i5_cont_coef (p
      := fun x => -8 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, one,
      zero, negOne])).add (((i5_cont_coef (p := fun x => 4 * x) (by fun_prop)).mul (i13_contOn_hpl
      (a := zero) (by decide) [zero, one, zero, zero])).add ((i5_cont_coef (p := fun x => -12 * x)
      (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [zero, one, zero, one]))))).add
      ((((i5_cont_coef (p := fun x => -4 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [zero, one, one, zero])).add (((i5_cont_coef (p := fun x => -8 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, negOne, zero, zero])).add
      ((i5_cont_coef (p := fun x => -16 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [one, zero, negOne, zero])))).add ((((i5_cont_coef (p := fun x => -24 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, zero, zero, negOne])).add
      ((i5_cont_coef (p := fun x => 24 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [one, zero, zero, zero]))).add (((i5_cont_coef (p := fun x => 8 * x) (by
      fun_prop)).mul (i13_contOn_hpl (a := zero) (by decide) [one, zero, one, zero])).add
      ((i5_cont_coef (p := fun x => 16 * x) (by fun_prop)).mul (i13_contOn_hpl (a := zero) (by
      decide) [one, one, zero, zero]))))))))
  )

/-- The factor `1 - ξ` removes the endpoint divergence of the words starting with `1`. -/
theorem continuousOn_i5Phi2 : ContinuousOn i5Phi2 (Ioc 0 1) :=
  i5Phi2EndpointForm_continuous.congr fun _ hx => i5Phi2_eq_endpointForm hx.1.ne'

/-- The value of the second radial primitive at the finite-radius endpoint. -/
theorem i5Phi2_one : i5Phi2 1 = 29 / 40 * π ^ 4 - 25 / 6 * π ^ 2 * zeta3 -
    4 * π ^ 2 * Real.log 2 + 19 / 3 * π ^ 2 + 38 * zeta3 + 49 / 2 * zeta5 := by
  rw [i5Phi2_eq_endpointForm one_ne_zero]
  unfold i5Phi2EndpointForm
  norm_num only [one_pow, div_one, mul_one, one_mul, sub_self, zero_mul, mul_zero, add_zero,
    zero_add]
  simp only [hpl_zero_at_one, hpl_negOne_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_zero_at_one,
    hpl_zero_one_at_one, hpl_negOne_zero_zero_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_one_zero_at_one, hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_zero_at_one,
    hpl_zero_negOne_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_zero_zero_at_one,
    hpl_zero_zero_one_at_one, hpl_zero_one_negOne_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_one_at_one, hpl_zero_negOne_negOne_zero_at_one, hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_zero_negOne_at_one, hpl_zero_negOne_zero_zero_at_one,
    hpl_zero_negOne_zero_one_at_one, hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_zero_at_one, hpl_zero_negOne_one_one_at_one,
    hpl_zero_zero_negOne_negOne_at_one, hpl_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_negOne_one_at_one, hpl_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_zero_at_one, hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_negOne_at_one,
    hpl_zero_zero_one_zero_at_one, hpl_zero_zero_one_one_at_one, hpl_zero_one_negOne_negOne_at_one,
    hpl_zero_one_negOne_zero_at_one, hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_one_one_negOne_at_one, hpl_zero_one_one_zero_at_one, hpl_zero_one_one_one_at_one,
    hpl_zero_negOne_zero_zero_one_at_one, hpl_zero_negOne_one_zero_zero_at_one,
    hpl_zero_zero_negOne_zero_zero_at_one, hpl_zero_zero_negOne_zero_one_at_one,
    hpl_zero_zero_negOne_one_zero_at_one, hpl_zero_zero_zero_negOne_one_at_one,
    hpl_zero_zero_zero_zero_negOne_at_one, hpl_zero_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_negOne_at_one, hpl_zero_zero_zero_one_zero_at_one,
    hpl_zero_zero_zero_one_one_at_one, hpl_zero_zero_one_negOne_zero_at_one,
    hpl_zero_zero_one_zero_negOne_at_one, hpl_zero_zero_one_zero_zero_at_one,
    hpl_zero_zero_one_zero_one_at_one, hpl_zero_zero_one_one_zero_at_one,
    hpl_zero_one_negOne_zero_zero_at_one, hpl_zero_one_zero_negOne_zero_at_one,
    hpl_zero_one_zero_zero_negOne_at_one, hpl_zero_one_zero_zero_zero_at_one,
    hpl_zero_one_zero_one_zero_at_one, hpl_zero_one_one_zero_zero_at_one]
  ring

end QED.ThreeLoopD
