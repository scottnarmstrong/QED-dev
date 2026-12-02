/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2HPL
public import QED.Polylog.HPLCalculus

/-!
# Harmonic polylogarithm primitive for the second radial expression
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Coefficient of `ξ ^ 0` in `ξ Φ₂`. -/
noncomputable def i5Phi2N0 (x : ℝ) : ℝ :=
    (((((((1 / 6 * π ^ 2 + 26) * hpl [negOne] x) + ((1 / 2 * π ^ 2 + 2 * zeta3 + 40) * hpl [one]
      x)) + (((-16) * hpl [negOne, negOne] x) + ((-10) * hpl [negOne, one] x))) + ((((1 / 6 * π ^ 2
      + 26) * hpl [zero, negOne] x) + ((40) * hpl [zero, one] x)) + (((-10) * hpl [one, negOne] x)
      + (((2 / 3 * π ^ 2 + 4) * hpl [one, zero] x) + ((2 / 3 * π ^ 2 + 48) * hpl [one, one] x)))))
      + (((((2) * hpl [negOne, negOne, zero] x) + ((4) * hpl [negOne, negOne, one] x)) + (((2) *
      hpl [negOne, zero, negOne] x) + ((-5) * hpl [negOne, zero, zero] x))) + ((((-10) * hpl
      [negOne, zero, one] x) + ((4) * hpl [negOne, one, negOne] x)) + (((-10) * hpl [negOne, one,
      zero] x) + (((-12) * hpl [negOne, one, one] x) + ((-16) * hpl [zero, negOne, negOne] x))))))
      + ((((((-10) * hpl [zero, negOne, one] x) + ((26) * hpl [zero, zero, negOne] x)) + (((32) *
      hpl [zero, zero, one] x) + ((-10) * hpl [zero, one, negOne] x))) + ((((12) * hpl [zero, one,
      zero] x) + ((48) * hpl [zero, one, one] x)) + (((4) * hpl [one, negOne, negOne] x) + (((-10)
      * hpl [one, negOne, zero] x) + ((-12) * hpl [one, negOne, one] x))))) + (((((26) * hpl [one,
      zero, negOne] x) + ((-16) * hpl [one, zero, zero] x)) + (((20) * hpl [one, zero, one] x) +
      ((-12) * hpl [one, one, negOne] x))) + ((((-4) * hpl [one, one, zero] x) + ((28) * hpl [one,
      one, one] x)) + (((-4) * hpl [negOne, zero, zero, one] x) + (((4) * hpl [negOne, one, zero,
      zero] x) + ((2) * hpl [zero, negOne, negOne, zero] x))))))) + (((((((4) * hpl [zero, negOne,
      negOne, one] x) + ((2) * hpl [zero, negOne, zero, negOne] x)) + (((-5) * hpl [zero, negOne,
      zero, zero] x) + ((-10) * hpl [zero, negOne, zero, one] x))) + ((((4) * hpl [zero, negOne,
      one, negOne] x) + ((-10) * hpl [zero, negOne, one, zero] x)) + (((-12) * hpl [zero, negOne,
      one, one] x) + (((-16) * hpl [zero, zero, negOne, negOne] x) + ((3) * hpl [zero, zero,
      negOne, zero] x))))) + (((((-4) * hpl [zero, zero, negOne, one] x) + ((20) * hpl [zero, zero,
      zero, negOne] x)) + (((17) * hpl [zero, zero, zero, one] x) + ((-4) * hpl [zero, zero, one,
      negOne] x))) + ((((9) * hpl [zero, zero, one, zero] x) + ((30) * hpl [zero, zero, one, one]
      x)) + (((4) * hpl [zero, one, negOne, negOne] x) + (((-10) * hpl [zero, one, negOne, zero] x)
      + ((-12) * hpl [zero, one, negOne, one] x)))))) + ((((((8) * hpl [zero, one, zero, negOne] x)
      + ((-1) * hpl [zero, one, zero, zero] x)) + (((20) * hpl [zero, one, zero, one] x) + ((-12) *
      hpl [zero, one, one, negOne] x))) + ((((8) * hpl [zero, one, one, zero] x) + ((28) * hpl
      [zero, one, one, one] x)) + (((4) * hpl [one, negOne, zero, zero] x) + (((-36) * hpl [one,
      zero, negOne, negOne] x) + ((22) * hpl [one, zero, negOne, zero] x))))) + (((((16) * hpl
      [one, zero, negOne, one] x) + ((50) * hpl [one, zero, zero, negOne] x)) + (((-19) * hpl [one,
      zero, zero, zero] x) + (((-4) * hpl [one, zero, zero, one] x) + ((16) * hpl [one, zero, one,
      negOne] x)))) + ((((-12) * hpl [one, zero, one, zero] x) + ((8) * hpl [one, zero, one, one]
      x)) + (((24) * hpl [one, one, zero, negOne] x) + (((-20) * hpl [one, one, zero, zero] x) +
      ((-16) * hpl [one, one, one, zero] x)))))))

/-- Derivative of `i5Phi2N0`. -/
noncomputable def i5Phi2dN0 (x : ℝ) : ℝ :=
    (((((((1 / 6 * π ^ 2 + 26) * (negOne.kernel x * hpl [] x)) + ((1 / 2 * π ^ 2 + 2 * zeta3 + 40)
      * (one.kernel x * hpl [] x))) + (((-16) * (negOne.kernel x * hpl [negOne] x)) + ((-10) *
      (negOne.kernel x * hpl [one] x)))) + ((((1 / 6 * π ^ 2 + 26) * (zero.kernel x * hpl [negOne]
      x)) + ((40) * (zero.kernel x * hpl [one] x))) + (((-10) * (one.kernel x * hpl [negOne] x)) +
      (((2 / 3 * π ^ 2 + 4) * (one.kernel x * hpl [zero] x)) + ((2 / 3 * π ^ 2 + 48) * (one.kernel
      x * hpl [one] x)))))) + (((((2) * (negOne.kernel x * hpl [negOne, zero] x)) + ((4) *
      (negOne.kernel x * hpl [negOne, one] x))) + (((2) * (negOne.kernel x * hpl [zero, negOne] x))
      + ((-5) * (negOne.kernel x * hpl [zero, zero] x)))) + ((((-10) * (negOne.kernel x * hpl
      [zero, one] x)) + ((4) * (negOne.kernel x * hpl [one, negOne] x))) + (((-10) * (negOne.kernel
      x * hpl [one, zero] x)) + (((-12) * (negOne.kernel x * hpl [one, one] x)) + ((-16) *
      (zero.kernel x * hpl [negOne, negOne] x))))))) + ((((((-10) * (zero.kernel x * hpl [negOne,
      one] x)) + ((26) * (zero.kernel x * hpl [zero, negOne] x))) + (((32) * (zero.kernel x * hpl
      [zero, one] x)) + ((-10) * (zero.kernel x * hpl [one, negOne] x)))) + ((((12) * (zero.kernel
      x * hpl [one, zero] x)) + ((48) * (zero.kernel x * hpl [one, one] x))) + (((4) * (one.kernel
      x * hpl [negOne, negOne] x)) + (((-10) * (one.kernel x * hpl [negOne, zero] x)) + ((-12) *
      (one.kernel x * hpl [negOne, one] x)))))) + (((((26) * (one.kernel x * hpl [zero, negOne] x))
      + ((-16) * (one.kernel x * hpl [zero, zero] x))) + (((20) * (one.kernel x * hpl [zero, one]
      x)) + ((-12) * (one.kernel x * hpl [one, negOne] x)))) + ((((-4) * (one.kernel x * hpl [one,
      zero] x)) + ((28) * (one.kernel x * hpl [one, one] x))) + (((-4) * (negOne.kernel x * hpl
      [zero, zero, one] x)) + (((4) * (negOne.kernel x * hpl [one, zero, zero] x)) + ((2) *
      (zero.kernel x * hpl [negOne, negOne, zero] x)))))))) + (((((((4) * (zero.kernel x * hpl
      [negOne, negOne, one] x)) + ((2) * (zero.kernel x * hpl [negOne, zero, negOne] x))) + (((-5)
      * (zero.kernel x * hpl [negOne, zero, zero] x)) + ((-10) * (zero.kernel x * hpl [negOne,
      zero, one] x)))) + ((((4) * (zero.kernel x * hpl [negOne, one, negOne] x)) + ((-10) *
      (zero.kernel x * hpl [negOne, one, zero] x))) + (((-12) * (zero.kernel x * hpl [negOne, one,
      one] x)) + (((-16) * (zero.kernel x * hpl [zero, negOne, negOne] x)) + ((3) * (zero.kernel x
      * hpl [zero, negOne, zero] x)))))) + (((((-4) * (zero.kernel x * hpl [zero, negOne, one] x))
      + ((20) * (zero.kernel x * hpl [zero, zero, negOne] x))) + (((17) * (zero.kernel x * hpl
      [zero, zero, one] x)) + ((-4) * (zero.kernel x * hpl [zero, one, negOne] x)))) + ((((9) *
      (zero.kernel x * hpl [zero, one, zero] x)) + ((30) * (zero.kernel x * hpl [zero, one, one]
      x))) + (((4) * (zero.kernel x * hpl [one, negOne, negOne] x)) + (((-10) * (zero.kernel x *
      hpl [one, negOne, zero] x)) + ((-12) * (zero.kernel x * hpl [one, negOne, one] x))))))) +
      ((((((8) * (zero.kernel x * hpl [one, zero, negOne] x)) + ((-1) * (zero.kernel x * hpl [one,
      zero, zero] x))) + (((20) * (zero.kernel x * hpl [one, zero, one] x)) + ((-12) * (zero.kernel
      x * hpl [one, one, negOne] x)))) + ((((8) * (zero.kernel x * hpl [one, one, zero] x)) + ((28)
      * (zero.kernel x * hpl [one, one, one] x))) + (((4) * (one.kernel x * hpl [negOne, zero,
      zero] x)) + (((-36) * (one.kernel x * hpl [zero, negOne, negOne] x)) + ((22) * (one.kernel x
      * hpl [zero, negOne, zero] x)))))) + (((((16) * (one.kernel x * hpl [zero, negOne, one] x)) +
      ((50) * (one.kernel x * hpl [zero, zero, negOne] x))) + (((-19) * (one.kernel x * hpl [zero,
      zero, zero] x)) + (((-4) * (one.kernel x * hpl [zero, zero, one] x)) + ((16) * (one.kernel x
      * hpl [zero, one, negOne] x))))) + ((((-12) * (one.kernel x * hpl [zero, one, zero] x)) +
      ((8) * (one.kernel x * hpl [zero, one, one] x))) + (((24) * (one.kernel x * hpl [one, zero,
      negOne] x)) + (((-20) * (one.kernel x * hpl [one, zero, zero] x)) + ((-16) * (one.kernel x *
      hpl [one, one, zero] x))))))))

theorem hasDerivAt_i5Phi2N0 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i5Phi2N0 (i5Phi2dN0 x) x := by
  unfold i5Phi2N0 i5Phi2dN0
  exact (
    ((((((((hasDerivAt_hpl_cons negOne [] hx).const_mul (1 / 6 * π ^ 2 + 26))).add
      (((hasDerivAt_hpl_cons one [] hx).const_mul (1 / 2 * π ^ 2 + 2 * zeta3 + 40)))).add
      ((((hasDerivAt_hpl_cons negOne [negOne] hx).const_mul (-16))).add (((hasDerivAt_hpl_cons
      negOne [one] hx).const_mul (-10))))).add (((((hasDerivAt_hpl_cons zero [negOne] hx).const_mul
      (1 / 6 * π ^ 2 + 26))).add (((hasDerivAt_hpl_cons zero [one] hx).const_mul (40)))).add
      ((((hasDerivAt_hpl_cons one [negOne] hx).const_mul (-10))).add ((((hasDerivAt_hpl_cons one
      [zero] hx).const_mul (2 / 3 * π ^ 2 + 4))).add (((hasDerivAt_hpl_cons one [one] hx).const_mul
      (2 / 3 * π ^ 2 + 48))))))).add ((((((hasDerivAt_hpl_cons negOne [negOne, zero] hx).const_mul
      (2))).add (((hasDerivAt_hpl_cons negOne [negOne, one] hx).const_mul (4)))).add
      ((((hasDerivAt_hpl_cons negOne [zero, negOne] hx).const_mul (2))).add (((hasDerivAt_hpl_cons
      negOne [zero, zero] hx).const_mul (-5))))).add (((((hasDerivAt_hpl_cons negOne [zero, one]
      hx).const_mul (-10))).add (((hasDerivAt_hpl_cons negOne [one, negOne] hx).const_mul
      (4)))).add ((((hasDerivAt_hpl_cons negOne [one, zero] hx).const_mul (-10))).add
      ((((hasDerivAt_hpl_cons negOne [one, one] hx).const_mul (-12))).add (((hasDerivAt_hpl_cons
      zero [negOne, negOne] hx).const_mul (-16)))))))).add (((((((hasDerivAt_hpl_cons zero [negOne,
      one] hx).const_mul (-10))).add (((hasDerivAt_hpl_cons zero [zero, negOne] hx).const_mul
      (26)))).add ((((hasDerivAt_hpl_cons zero [zero, one] hx).const_mul (32))).add
      (((hasDerivAt_hpl_cons zero [one, negOne] hx).const_mul (-10))))).add
      (((((hasDerivAt_hpl_cons zero [one, zero] hx).const_mul (12))).add (((hasDerivAt_hpl_cons
      zero [one, one] hx).const_mul (48)))).add ((((hasDerivAt_hpl_cons one [negOne, negOne]
      hx).const_mul (4))).add ((((hasDerivAt_hpl_cons one [negOne, zero] hx).const_mul (-10))).add
      (((hasDerivAt_hpl_cons one [negOne, one] hx).const_mul (-12))))))).add
      ((((((hasDerivAt_hpl_cons one [zero, negOne] hx).const_mul (26))).add (((hasDerivAt_hpl_cons
      one [zero, zero] hx).const_mul (-16)))).add ((((hasDerivAt_hpl_cons one [zero, one]
      hx).const_mul (20))).add (((hasDerivAt_hpl_cons one [one, negOne] hx).const_mul (-12))))).add
      (((((hasDerivAt_hpl_cons one [one, zero] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons one
      [one, one] hx).const_mul (28)))).add ((((hasDerivAt_hpl_cons negOne [zero, zero, one]
      hx).const_mul (-4))).add ((((hasDerivAt_hpl_cons negOne [one, zero, zero] hx).const_mul
      (4))).add (((hasDerivAt_hpl_cons zero [negOne, negOne, zero] hx).const_mul (2))))))))).add
      ((((((((hasDerivAt_hpl_cons zero [negOne, negOne, one] hx).const_mul (4))).add
      (((hasDerivAt_hpl_cons zero [negOne, zero, negOne] hx).const_mul (2)))).add
      ((((hasDerivAt_hpl_cons zero [negOne, zero, zero] hx).const_mul (-5))).add
      (((hasDerivAt_hpl_cons zero [negOne, zero, one] hx).const_mul (-10))))).add
      (((((hasDerivAt_hpl_cons zero [negOne, one, negOne] hx).const_mul (4))).add
      (((hasDerivAt_hpl_cons zero [negOne, one, zero] hx).const_mul (-10)))).add
      ((((hasDerivAt_hpl_cons zero [negOne, one, one] hx).const_mul (-12))).add
      ((((hasDerivAt_hpl_cons zero [zero, negOne, negOne] hx).const_mul (-16))).add
      (((hasDerivAt_hpl_cons zero [zero, negOne, zero] hx).const_mul (3))))))).add
      ((((((hasDerivAt_hpl_cons zero [zero, negOne, one] hx).const_mul (-4))).add
      (((hasDerivAt_hpl_cons zero [zero, zero, negOne] hx).const_mul (20)))).add
      ((((hasDerivAt_hpl_cons zero [zero, zero, one] hx).const_mul (17))).add
      (((hasDerivAt_hpl_cons zero [zero, one, negOne] hx).const_mul (-4))))).add
      (((((hasDerivAt_hpl_cons zero [zero, one, zero] hx).const_mul (9))).add
      (((hasDerivAt_hpl_cons zero [zero, one, one] hx).const_mul (30)))).add
      ((((hasDerivAt_hpl_cons zero [one, negOne, negOne] hx).const_mul (4))).add
      ((((hasDerivAt_hpl_cons zero [one, negOne, zero] hx).const_mul (-10))).add
      (((hasDerivAt_hpl_cons zero [one, negOne, one] hx).const_mul (-12)))))))).add
      (((((((hasDerivAt_hpl_cons zero [one, zero, negOne] hx).const_mul (8))).add
      (((hasDerivAt_hpl_cons zero [one, zero, zero] hx).const_mul (-1)))).add
      ((((hasDerivAt_hpl_cons zero [one, zero, one] hx).const_mul (20))).add (((hasDerivAt_hpl_cons
      zero [one, one, negOne] hx).const_mul (-12))))).add (((((hasDerivAt_hpl_cons zero [one, one,
      zero] hx).const_mul (8))).add (((hasDerivAt_hpl_cons zero [one, one, one] hx).const_mul
      (28)))).add ((((hasDerivAt_hpl_cons one [negOne, zero, zero] hx).const_mul (4))).add
      ((((hasDerivAt_hpl_cons one [zero, negOne, negOne] hx).const_mul (-36))).add
      (((hasDerivAt_hpl_cons one [zero, negOne, zero] hx).const_mul (22))))))).add
      ((((((hasDerivAt_hpl_cons one [zero, negOne, one] hx).const_mul (16))).add
      (((hasDerivAt_hpl_cons one [zero, zero, negOne] hx).const_mul (50)))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, zero] hx).const_mul (-19))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, one] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons
      one [zero, one, negOne] hx).const_mul (16)))))).add (((((hasDerivAt_hpl_cons one [zero, one,
      zero] hx).const_mul (-12))).add (((hasDerivAt_hpl_cons one [zero, one, one] hx).const_mul
      (8)))).add ((((hasDerivAt_hpl_cons one [one, zero, negOne] hx).const_mul (24))).add
      ((((hasDerivAt_hpl_cons one [one, zero, zero] hx).const_mul (-20))).add
      (((hasDerivAt_hpl_cons one [one, one, zero] hx).const_mul (-16)))))))))
  )

/-- Coefficient of `ξ ^ 1` in `ξ Φ₂`. -/
noncomputable def i5Phi2N1 (x : ℝ) : ℝ :=
    (((((((-2 / 3 * π ^ 2 - 2 * zeta3 - 66) * hpl [zero] x) + ((-5 / 3 * π ^ 2 - 4 * zeta3 + 26) *
      hpl [one] x)) + (((4) * hpl [negOne, zero] x) + ((26) * hpl [zero, negOne] x))) + ((((-2 / 3
      * π ^ 2 - 4) * hpl [zero, zero] x) + ((-2 / 3 * π ^ 2 - 38) * hpl [zero, one] x)) + (((-2 / 3
      * π ^ 2 + 40) * hpl [one, zero] x) + (((-4 / 3 * π ^ 2 + 12) * hpl [one, one] x) + ((-8) *
      hpl [negOne, zero, zero] x))))) + (((((-8) * hpl [negOne, zero, one] x) + ((-8) * hpl
      [negOne, one, zero] x)) + (((-4) * hpl [zero, negOne, negOne] x) + ((8) * hpl [zero, negOne,
      zero] x))) + ((((8) * hpl [zero, negOne, one] x) + ((-28) * hpl [zero, zero, negOne] x)) +
      (((21) * hpl [zero, zero, zero] x) + (((-10) * hpl [zero, zero, one] x) + ((8) * hpl [zero,
      one, negOne] x)))))) + ((((((-2 / 3 * π ^ 2 + 14) * hpl [zero, one, zero] x) + ((-16) * hpl
      [zero, one, one] x)) + (((8) * hpl [one, negOne, zero] x) + ((-68) * hpl [one, zero, negOne]
      x))) + ((((22) * hpl [one, zero, zero] x) + ((-12) * hpl [one, zero, one] x)) + (((36) * hpl
      [one, one, zero] x) + (((-4) * hpl [zero, negOne, zero, zero] x) + ((36) * hpl [zero, zero,
      negOne, negOne] x))))) + (((((-22) * hpl [zero, zero, negOne, zero] x) + ((-16) * hpl [zero,
      zero, negOne, one] x)) + (((-50) * hpl [zero, zero, zero, negOne] x) + ((19) * hpl [zero,
      zero, zero, zero] x))) + ((((-4) * hpl [zero, zero, zero, one] x) + ((-16) * hpl [zero, zero,
      one, negOne] x)) + (((12) * hpl [zero, zero, one, zero] x) + (((-8) * hpl [zero, zero, one,
      one] x) + ((-24) * hpl [zero, one, zero, negOne] x))))))) + (((((((28) * hpl [zero, one,
      zero, zero] x) + ((16) * hpl [zero, one, one, zero] x)) + (((72) * hpl [one, zero, negOne,
      negOne] x) + ((-28) * hpl [one, zero, negOne, zero] x))) + ((((-32) * hpl [one, zero, negOne,
      one] x) + ((-76) * hpl [one, zero, zero, negOne] x)) + (((14) * hpl [one, zero, zero, zero]
      x) + (((8) * hpl [one, zero, zero, one] x) + ((-32) * hpl [one, zero, one, negOne] x))))) +
      (((((16) * hpl [one, zero, one, zero] x) + ((-16) * hpl [one, zero, one, one] x)) + (((-48) *
      hpl [one, one, zero, negOne] x) + ((24) * hpl [one, one, zero, zero] x))) + ((((32) * hpl
      [one, one, one, zero] x) + ((8) * hpl [zero, negOne, zero, zero, one] x)) + (((-8) * hpl
      [zero, negOne, one, zero, zero] x) + (((4) * hpl [zero, zero, negOne, zero, zero] x) + ((8) *
      hpl [zero, zero, negOne, zero, one] x)))))) + ((((((8) * hpl [zero, zero, negOne, one, zero]
      x) + ((8) * hpl [zero, zero, zero, negOne, one] x)) + (((-12) * hpl [zero, zero, zero, zero,
      negOne] x) + ((-24) * hpl [zero, zero, zero, zero, one] x))) + ((((8) * hpl [zero, zero,
      zero, one, negOne] x) + ((-12) * hpl [zero, zero, zero, one, zero] x)) + (((-24) * hpl [zero,
      zero, zero, one, one] x) + (((8) * hpl [zero, zero, one, negOne, zero] x) + ((-8) * hpl
      [zero, zero, one, zero, negOne] x))))) + (((((4) * hpl [zero, zero, one, zero, zero] x) +
      ((-12) * hpl [zero, zero, one, zero, one] x)) + (((-4) * hpl [zero, zero, one, one, zero] x)
      + ((-8) * hpl [zero, one, negOne, zero, zero] x))) + ((((-16) * hpl [zero, one, zero, negOne,
      zero] x) + ((-24) * hpl [zero, one, zero, zero, negOne] x)) + (((24) * hpl [zero, one, zero,
      zero, zero] x) + (((8) * hpl [zero, one, zero, one, zero] x) + ((16) * hpl [zero, one, one,
      zero, zero] x)))))))

/-- Derivative of `i5Phi2N1`. -/
noncomputable def i5Phi2dN1 (x : ℝ) : ℝ :=
    (((((((-2 / 3 * π ^ 2 - 2 * zeta3 - 66) * (zero.kernel x * hpl [] x)) + ((-5 / 3 * π ^ 2 - 4 *
      zeta3 + 26) * (one.kernel x * hpl [] x))) + (((4) * (negOne.kernel x * hpl [zero] x)) + ((26)
      * (zero.kernel x * hpl [negOne] x)))) + ((((-2 / 3 * π ^ 2 - 4) * (zero.kernel x * hpl [zero]
      x)) + ((-2 / 3 * π ^ 2 - 38) * (zero.kernel x * hpl [one] x))) + (((-2 / 3 * π ^ 2 + 40) *
      (one.kernel x * hpl [zero] x)) + (((-4 / 3 * π ^ 2 + 12) * (one.kernel x * hpl [one] x)) +
      ((-8) * (negOne.kernel x * hpl [zero, zero] x)))))) + (((((-8) * (negOne.kernel x * hpl
      [zero, one] x)) + ((-8) * (negOne.kernel x * hpl [one, zero] x))) + (((-4) * (zero.kernel x *
      hpl [negOne, negOne] x)) + ((8) * (zero.kernel x * hpl [negOne, zero] x)))) + ((((8) *
      (zero.kernel x * hpl [negOne, one] x)) + ((-28) * (zero.kernel x * hpl [zero, negOne] x))) +
      (((21) * (zero.kernel x * hpl [zero, zero] x)) + (((-10) * (zero.kernel x * hpl [zero, one]
      x)) + ((8) * (zero.kernel x * hpl [one, negOne] x))))))) + ((((((-2 / 3 * π ^ 2 + 14) *
      (zero.kernel x * hpl [one, zero] x)) + ((-16) * (zero.kernel x * hpl [one, one] x))) + (((8)
      * (one.kernel x * hpl [negOne, zero] x)) + ((-68) * (one.kernel x * hpl [zero, negOne] x))))
      + ((((22) * (one.kernel x * hpl [zero, zero] x)) + ((-12) * (one.kernel x * hpl [zero, one]
      x))) + (((36) * (one.kernel x * hpl [one, zero] x)) + (((-4) * (zero.kernel x * hpl [negOne,
      zero, zero] x)) + ((36) * (zero.kernel x * hpl [zero, negOne, negOne] x)))))) + (((((-22) *
      (zero.kernel x * hpl [zero, negOne, zero] x)) + ((-16) * (zero.kernel x * hpl [zero, negOne,
      one] x))) + (((-50) * (zero.kernel x * hpl [zero, zero, negOne] x)) + ((19) * (zero.kernel x
      * hpl [zero, zero, zero] x)))) + ((((-4) * (zero.kernel x * hpl [zero, zero, one] x)) +
      ((-16) * (zero.kernel x * hpl [zero, one, negOne] x))) + (((12) * (zero.kernel x * hpl [zero,
      one, zero] x)) + (((-8) * (zero.kernel x * hpl [zero, one, one] x)) + ((-24) * (zero.kernel x
      * hpl [one, zero, negOne] x)))))))) + (((((((28) * (zero.kernel x * hpl [one, zero, zero] x))
      + ((16) * (zero.kernel x * hpl [one, one, zero] x))) + (((72) * (one.kernel x * hpl [zero,
      negOne, negOne] x)) + ((-28) * (one.kernel x * hpl [zero, negOne, zero] x)))) + ((((-32) *
      (one.kernel x * hpl [zero, negOne, one] x)) + ((-76) * (one.kernel x * hpl [zero, zero,
      negOne] x))) + (((14) * (one.kernel x * hpl [zero, zero, zero] x)) + (((8) * (one.kernel x *
      hpl [zero, zero, one] x)) + ((-32) * (one.kernel x * hpl [zero, one, negOne] x)))))) +
      (((((16) * (one.kernel x * hpl [zero, one, zero] x)) + ((-16) * (one.kernel x * hpl [zero,
      one, one] x))) + (((-48) * (one.kernel x * hpl [one, zero, negOne] x)) + ((24) * (one.kernel
      x * hpl [one, zero, zero] x)))) + ((((32) * (one.kernel x * hpl [one, one, zero] x)) + ((8) *
      (zero.kernel x * hpl [negOne, zero, zero, one] x))) + (((-8) * (zero.kernel x * hpl [negOne,
      one, zero, zero] x)) + (((4) * (zero.kernel x * hpl [zero, negOne, zero, zero] x)) + ((8) *
      (zero.kernel x * hpl [zero, negOne, zero, one] x))))))) + ((((((8) * (zero.kernel x * hpl
      [zero, negOne, one, zero] x)) + ((8) * (zero.kernel x * hpl [zero, zero, negOne, one] x))) +
      (((-12) * (zero.kernel x * hpl [zero, zero, zero, negOne] x)) + ((-24) * (zero.kernel x * hpl
      [zero, zero, zero, one] x)))) + ((((8) * (zero.kernel x * hpl [zero, zero, one, negOne] x)) +
      ((-12) * (zero.kernel x * hpl [zero, zero, one, zero] x))) + (((-24) * (zero.kernel x * hpl
      [zero, zero, one, one] x)) + (((8) * (zero.kernel x * hpl [zero, one, negOne, zero] x)) +
      ((-8) * (zero.kernel x * hpl [zero, one, zero, negOne] x)))))) + (((((4) * (zero.kernel x *
      hpl [zero, one, zero, zero] x)) + ((-12) * (zero.kernel x * hpl [zero, one, zero, one] x))) +
      (((-4) * (zero.kernel x * hpl [zero, one, one, zero] x)) + ((-8) * (zero.kernel x * hpl [one,
      negOne, zero, zero] x)))) + ((((-16) * (zero.kernel x * hpl [one, zero, negOne, zero] x)) +
      ((-24) * (zero.kernel x * hpl [one, zero, zero, negOne] x))) + (((24) * (zero.kernel x * hpl
      [one, zero, zero, zero] x)) + (((8) * (zero.kernel x * hpl [one, zero, one, zero] x)) + ((16)
      * (zero.kernel x * hpl [one, one, zero, zero] x))))))))

theorem hasDerivAt_i5Phi2N1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i5Phi2N1 (i5Phi2dN1 x) x := by
  unfold i5Phi2N1 i5Phi2dN1
  exact (
    ((((((((hasDerivAt_hpl_cons zero [] hx).const_mul (-2 / 3 * π ^ 2 - 2 * zeta3 - 66))).add
      (((hasDerivAt_hpl_cons one [] hx).const_mul (-5 / 3 * π ^ 2 - 4 * zeta3 + 26)))).add
      ((((hasDerivAt_hpl_cons negOne [zero] hx).const_mul (4))).add (((hasDerivAt_hpl_cons zero
      [negOne] hx).const_mul (26))))).add (((((hasDerivAt_hpl_cons zero [zero] hx).const_mul (-2 /
      3 * π ^ 2 - 4))).add (((hasDerivAt_hpl_cons zero [one] hx).const_mul (-2 / 3 * π ^ 2 -
      38)))).add ((((hasDerivAt_hpl_cons one [zero] hx).const_mul (-2 / 3 * π ^ 2 + 40))).add
      ((((hasDerivAt_hpl_cons one [one] hx).const_mul (-4 / 3 * π ^ 2 + 12))).add
      (((hasDerivAt_hpl_cons negOne [zero, zero] hx).const_mul (-8))))))).add
      ((((((hasDerivAt_hpl_cons negOne [zero, one] hx).const_mul (-8))).add (((hasDerivAt_hpl_cons
      negOne [one, zero] hx).const_mul (-8)))).add ((((hasDerivAt_hpl_cons zero [negOne, negOne]
      hx).const_mul (-4))).add (((hasDerivAt_hpl_cons zero [negOne, zero] hx).const_mul (8))))).add
      (((((hasDerivAt_hpl_cons zero [negOne, one] hx).const_mul (8))).add (((hasDerivAt_hpl_cons
      zero [zero, negOne] hx).const_mul (-28)))).add ((((hasDerivAt_hpl_cons zero [zero, zero]
      hx).const_mul (21))).add ((((hasDerivAt_hpl_cons zero [zero, one] hx).const_mul (-10))).add
      (((hasDerivAt_hpl_cons zero [one, negOne] hx).const_mul (8)))))))).add
      (((((((hasDerivAt_hpl_cons zero [one, zero] hx).const_mul (-2 / 3 * π ^ 2 + 14))).add
      (((hasDerivAt_hpl_cons zero [one, one] hx).const_mul (-16)))).add ((((hasDerivAt_hpl_cons one
      [negOne, zero] hx).const_mul (8))).add (((hasDerivAt_hpl_cons one [zero, negOne]
      hx).const_mul (-68))))).add (((((hasDerivAt_hpl_cons one [zero, zero] hx).const_mul
      (22))).add (((hasDerivAt_hpl_cons one [zero, one] hx).const_mul (-12)))).add
      ((((hasDerivAt_hpl_cons one [one, zero] hx).const_mul (36))).add ((((hasDerivAt_hpl_cons zero
      [negOne, zero, zero] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons zero [zero, negOne,
      negOne] hx).const_mul (36))))))).add ((((((hasDerivAt_hpl_cons zero [zero, negOne, zero]
      hx).const_mul (-22))).add (((hasDerivAt_hpl_cons zero [zero, negOne, one] hx).const_mul
      (-16)))).add ((((hasDerivAt_hpl_cons zero [zero, zero, negOne] hx).const_mul (-50))).add
      (((hasDerivAt_hpl_cons zero [zero, zero, zero] hx).const_mul (19))))).add
      (((((hasDerivAt_hpl_cons zero [zero, zero, one] hx).const_mul (-4))).add
      (((hasDerivAt_hpl_cons zero [zero, one, negOne] hx).const_mul (-16)))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, zero] hx).const_mul (12))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, one] hx).const_mul (-8))).add (((hasDerivAt_hpl_cons
      zero [one, zero, negOne] hx).const_mul (-24))))))))).add ((((((((hasDerivAt_hpl_cons zero
      [one, zero, zero] hx).const_mul (28))).add (((hasDerivAt_hpl_cons zero [one, one, zero]
      hx).const_mul (16)))).add ((((hasDerivAt_hpl_cons one [zero, negOne, negOne] hx).const_mul
      (72))).add (((hasDerivAt_hpl_cons one [zero, negOne, zero] hx).const_mul (-28))))).add
      (((((hasDerivAt_hpl_cons one [zero, negOne, one] hx).const_mul (-32))).add
      (((hasDerivAt_hpl_cons one [zero, zero, negOne] hx).const_mul (-76)))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, zero] hx).const_mul (14))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, one] hx).const_mul (8))).add (((hasDerivAt_hpl_cons
      one [zero, one, negOne] hx).const_mul (-32))))))).add ((((((hasDerivAt_hpl_cons one [zero,
      one, zero] hx).const_mul (16))).add (((hasDerivAt_hpl_cons one [zero, one, one] hx).const_mul
      (-16)))).add ((((hasDerivAt_hpl_cons one [one, zero, negOne] hx).const_mul (-48))).add
      (((hasDerivAt_hpl_cons one [one, zero, zero] hx).const_mul (24))))).add
      (((((hasDerivAt_hpl_cons one [one, one, zero] hx).const_mul (32))).add (((hasDerivAt_hpl_cons
      zero [negOne, zero, zero, one] hx).const_mul (8)))).add ((((hasDerivAt_hpl_cons zero [negOne,
      one, zero, zero] hx).const_mul (-8))).add ((((hasDerivAt_hpl_cons zero [zero, negOne, zero,
      zero] hx).const_mul (4))).add (((hasDerivAt_hpl_cons zero [zero, negOne, zero, one]
      hx).const_mul (8)))))))).add (((((((hasDerivAt_hpl_cons zero [zero, negOne, one, zero]
      hx).const_mul (8))).add (((hasDerivAt_hpl_cons zero [zero, zero, negOne, one] hx).const_mul
      (8)))).add ((((hasDerivAt_hpl_cons zero [zero, zero, zero, negOne] hx).const_mul (-12))).add
      (((hasDerivAt_hpl_cons zero [zero, zero, zero, one] hx).const_mul (-24))))).add
      (((((hasDerivAt_hpl_cons zero [zero, zero, one, negOne] hx).const_mul (8))).add
      (((hasDerivAt_hpl_cons zero [zero, zero, one, zero] hx).const_mul (-12)))).add
      ((((hasDerivAt_hpl_cons zero [zero, zero, one, one] hx).const_mul (-24))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, negOne, zero] hx).const_mul (8))).add
      (((hasDerivAt_hpl_cons zero [zero, one, zero, negOne] hx).const_mul (-8))))))).add
      ((((((hasDerivAt_hpl_cons zero [zero, one, zero, zero] hx).const_mul (4))).add
      (((hasDerivAt_hpl_cons zero [zero, one, zero, one] hx).const_mul (-12)))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, one, zero] hx).const_mul (-4))).add
      (((hasDerivAt_hpl_cons zero [one, negOne, zero, zero] hx).const_mul (-8))))).add
      (((((hasDerivAt_hpl_cons zero [one, zero, negOne, zero] hx).const_mul (-16))).add
      (((hasDerivAt_hpl_cons zero [one, zero, zero, negOne] hx).const_mul (-24)))).add
      ((((hasDerivAt_hpl_cons zero [one, zero, zero, zero] hx).const_mul (24))).add
      ((((hasDerivAt_hpl_cons zero [one, zero, one, zero] hx).const_mul (8))).add
      (((hasDerivAt_hpl_cons zero [one, one, zero, zero] hx).const_mul (16)))))))))
  )

/-- Coefficient of `ξ ^ 2` in `ξ Φ₂`. -/
noncomputable def i5Phi2N2 (x : ℝ) : ℝ :=
    (((((((4 / 3 * π ^ 2 + 2 * zeta3)) + ((-1 / 6 * π ^ 2 - 26) * hpl [negOne] x)) + (((-40) * hpl
      [zero] x) + ((7 / 6 * π ^ 2 + 2 * zeta3 - 66) * hpl [one] x))) + ((((16) * hpl [negOne,
      negOne] x) + ((4) * hpl [negOne, zero] x)) + (((10) * hpl [negOne, one] x) + (((1 / 6 * π ^ 2
      + 20) * hpl [zero, negOne] x) + ((-8) * hpl [zero, zero] x))))) + (((((-4) * hpl [zero, one]
      x) + ((10) * hpl [one, negOne] x)) + (((-44) * hpl [one, zero] x) + (((2 / 3 * π ^ 2 - 60) *
      hpl [one, one] x) + ((-2) * hpl [negOne, negOne, zero] x)))) + ((((-4) * hpl [negOne, negOne,
      one] x) + ((-2) * hpl [negOne, zero, negOne] x)) + (((-3) * hpl [negOne, zero, zero] x) +
      (((2) * hpl [negOne, zero, one] x) + ((-4) * hpl [negOne, one, negOne] x)))))) + ((((((2) *
      hpl [negOne, one, zero] x) + ((12) * hpl [negOne, one, one] x)) + (((-20) * hpl [zero,
      negOne, negOne] x) + ((6) * hpl [zero, negOne, one] x))) + ((((24) * hpl [zero, zero, negOne]
      x) + ((5) * hpl [zero, zero, zero] x)) + (((2) * hpl [zero, zero, one] x) + (((6) * hpl
      [zero, one, negOne] x) + ((2) * hpl [zero, one, zero] x))))) + (((((20) * hpl [zero, one,
      one] x) + ((-4) * hpl [one, negOne, negOne] x)) + (((2) * hpl [one, negOne, zero] x) + (((12)
      * hpl [one, negOne, one] x) + ((42) * hpl [one, zero, negOne] x)))) + ((((-6) * hpl [one,
      zero, zero] x) + ((-8) * hpl [one, zero, one] x)) + (((12) * hpl [one, one, negOne] x) +
      (((-32) * hpl [one, one, zero] x) + ((-28) * hpl [one, one, one] x))))))) + (((((((4) * hpl
      [negOne, zero, zero, one] x) + ((-4) * hpl [negOne, one, zero, zero] x)) + (((2) * hpl [zero,
      negOne, negOne, zero] x) + ((4) * hpl [zero, negOne, negOne, one] x))) + ((((2) * hpl [zero,
      negOne, zero, negOne] x) + ((-1) * hpl [zero, negOne, zero, zero] x)) + (((-2) * hpl [zero,
      negOne, zero, one] x) + (((4) * hpl [zero, negOne, one, negOne] x) + ((-2) * hpl [zero,
      negOne, one, zero] x))))) + (((((-12) * hpl [zero, negOne, one, one] x) + ((-16) * hpl [zero,
      zero, negOne, negOne] x)) + (((3) * hpl [zero, zero, negOne, zero] x) + (((4) * hpl [zero,
      zero, negOne, one] x) + ((8) * hpl [zero, zero, zero, negOne] x)))) + ((((-7) * hpl [zero,
      zero, zero, one] x) + ((4) * hpl [zero, zero, one, negOne] x)) + (((-3) * hpl [zero, zero,
      one, zero] x) + (((6) * hpl [zero, zero, one, one] x) + ((4) * hpl [zero, one, negOne,
      negOne] x)))))) + ((((((-2) * hpl [zero, one, negOne, zero] x) + ((-12) * hpl [zero, one,
      negOne, one] x)) + (((3) * hpl [zero, one, zero, zero] x) + (((8) * hpl [zero, one, zero,
      one] x) + ((-12) * hpl [zero, one, one, negOne] x)))) + ((((4) * hpl [zero, one, one, zero]
      x) + ((28) * hpl [zero, one, one, one] x)) + (((-4) * hpl [one, negOne, zero, zero] x) +
      (((-36) * hpl [one, zero, negOne, negOne] x) + ((6) * hpl [one, zero, negOne, zero] x))))) +
      (((((16) * hpl [one, zero, negOne, one] x) + ((26) * hpl [one, zero, zero, negOne] x)) +
      (((5) * hpl [one, zero, zero, zero] x) + (((-4) * hpl [one, zero, zero, one] x) + ((16) * hpl
      [one, zero, one, negOne] x)))) + ((((-4) * hpl [one, zero, one, zero] x) + ((8) * hpl [one,
      zero, one, one] x)) + (((24) * hpl [one, one, zero, negOne] x) + (((-4) * hpl [one, one,
      zero, zero] x) + ((-16) * hpl [one, one, one, zero] x)))))))

/-- Derivative of `i5Phi2N2`. -/
noncomputable def i5Phi2dN2 (x : ℝ) : ℝ :=
    ((((((0) + ((-1 / 6 * π ^ 2 - 26) * (negOne.kernel x * hpl [] x))) + (((-40) * (zero.kernel x *
      hpl [] x)) + ((7 / 6 * π ^ 2 + 2 * zeta3 - 66) * (one.kernel x * hpl [] x)))) + ((((16) *
      (negOne.kernel x * hpl [negOne] x)) + ((4) * (negOne.kernel x * hpl [zero] x))) + (((10) *
      (negOne.kernel x * hpl [one] x)) + (((1 / 6 * π ^ 2 + 20) * (zero.kernel x * hpl [negOne] x))
      + ((-8) * (zero.kernel x * hpl [zero] x)))))) + (((((-4) * (zero.kernel x * hpl [one] x)) +
      ((10) * (one.kernel x * hpl [negOne] x))) + (((-44) * (one.kernel x * hpl [zero] x)) + (((2 /
      3 * π ^ 2 - 60) * (one.kernel x * hpl [one] x)) + ((-2) * (negOne.kernel x * hpl [negOne,
      zero] x))))) + ((((-4) * (negOne.kernel x * hpl [negOne, one] x)) + ((-2) * (negOne.kernel x
      * hpl [zero, negOne] x))) + (((-3) * (negOne.kernel x * hpl [zero, zero] x)) + (((2) *
      (negOne.kernel x * hpl [zero, one] x)) + ((-4) * (negOne.kernel x * hpl [one, negOne]
      x))))))) + ((((((2) * (negOne.kernel x * hpl [one, zero] x)) + ((12) * (negOne.kernel x * hpl
      [one, one] x))) + (((-20) * (zero.kernel x * hpl [negOne, negOne] x)) + ((6) * (zero.kernel x
      * hpl [negOne, one] x)))) + ((((24) * (zero.kernel x * hpl [zero, negOne] x)) + ((5) *
      (zero.kernel x * hpl [zero, zero] x))) + (((2) * (zero.kernel x * hpl [zero, one] x)) + (((6)
      * (zero.kernel x * hpl [one, negOne] x)) + ((2) * (zero.kernel x * hpl [one, zero] x)))))) +
      (((((20) * (zero.kernel x * hpl [one, one] x)) + ((-4) * (one.kernel x * hpl [negOne, negOne]
      x))) + (((2) * (one.kernel x * hpl [negOne, zero] x)) + (((12) * (one.kernel x * hpl [negOne,
      one] x)) + ((42) * (one.kernel x * hpl [zero, negOne] x))))) + ((((-6) * (one.kernel x * hpl
      [zero, zero] x)) + ((-8) * (one.kernel x * hpl [zero, one] x))) + (((12) * (one.kernel x *
      hpl [one, negOne] x)) + (((-32) * (one.kernel x * hpl [one, zero] x)) + ((-28) * (one.kernel
      x * hpl [one, one] x)))))))) + (((((((4) * (negOne.kernel x * hpl [zero, zero, one] x)) +
      ((-4) * (negOne.kernel x * hpl [one, zero, zero] x))) + (((2) * (zero.kernel x * hpl [negOne,
      negOne, zero] x)) + ((4) * (zero.kernel x * hpl [negOne, negOne, one] x)))) + ((((2) *
      (zero.kernel x * hpl [negOne, zero, negOne] x)) + ((-1) * (zero.kernel x * hpl [negOne, zero,
      zero] x))) + (((-2) * (zero.kernel x * hpl [negOne, zero, one] x)) + (((4) * (zero.kernel x *
      hpl [negOne, one, negOne] x)) + ((-2) * (zero.kernel x * hpl [negOne, one, zero] x)))))) +
      (((((-12) * (zero.kernel x * hpl [negOne, one, one] x)) + ((-16) * (zero.kernel x * hpl
      [zero, negOne, negOne] x))) + (((3) * (zero.kernel x * hpl [zero, negOne, zero] x)) + (((4) *
      (zero.kernel x * hpl [zero, negOne, one] x)) + ((8) * (zero.kernel x * hpl [zero, zero,
      negOne] x))))) + ((((-7) * (zero.kernel x * hpl [zero, zero, one] x)) + ((4) * (zero.kernel x
      * hpl [zero, one, negOne] x))) + (((-3) * (zero.kernel x * hpl [zero, one, zero] x)) + (((6)
      * (zero.kernel x * hpl [zero, one, one] x)) + ((4) * (zero.kernel x * hpl [one, negOne,
      negOne] x))))))) + ((((((-2) * (zero.kernel x * hpl [one, negOne, zero] x)) + ((-12) *
      (zero.kernel x * hpl [one, negOne, one] x))) + (((3) * (zero.kernel x * hpl [one, zero, zero]
      x)) + (((8) * (zero.kernel x * hpl [one, zero, one] x)) + ((-12) * (zero.kernel x * hpl [one,
      one, negOne] x))))) + ((((4) * (zero.kernel x * hpl [one, one, zero] x)) + ((28) *
      (zero.kernel x * hpl [one, one, one] x))) + (((-4) * (one.kernel x * hpl [negOne, zero, zero]
      x)) + (((-36) * (one.kernel x * hpl [zero, negOne, negOne] x)) + ((6) * (one.kernel x * hpl
      [zero, negOne, zero] x)))))) + (((((16) * (one.kernel x * hpl [zero, negOne, one] x)) + ((26)
      * (one.kernel x * hpl [zero, zero, negOne] x))) + (((5) * (one.kernel x * hpl [zero, zero,
      zero] x)) + (((-4) * (one.kernel x * hpl [zero, zero, one] x)) + ((16) * (one.kernel x * hpl
      [zero, one, negOne] x))))) + ((((-4) * (one.kernel x * hpl [zero, one, zero] x)) + ((8) *
      (one.kernel x * hpl [zero, one, one] x))) + (((24) * (one.kernel x * hpl [one, zero, negOne]
      x)) + (((-4) * (one.kernel x * hpl [one, zero, zero] x)) + ((-16) * (one.kernel x * hpl [one,
      one, zero] x))))))))

theorem hasDerivAt_i5Phi2N2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i5Phi2N2 (i5Phi2dN2 x) x := by
  unfold i5Phi2N2 i5Phi2dN2
  exact (
    (((((((hasDerivAt_const x (4 / 3 * π ^ 2 + 2 * zeta3))).add (((hasDerivAt_hpl_cons negOne []
      hx).const_mul (-1 / 6 * π ^ 2 - 26)))).add ((((hasDerivAt_hpl_cons zero [] hx).const_mul
      (-40))).add (((hasDerivAt_hpl_cons one [] hx).const_mul (7 / 6 * π ^ 2 + 2 * zeta3 -
      66))))).add (((((hasDerivAt_hpl_cons negOne [negOne] hx).const_mul (16))).add
      (((hasDerivAt_hpl_cons negOne [zero] hx).const_mul (4)))).add ((((hasDerivAt_hpl_cons negOne
      [one] hx).const_mul (10))).add ((((hasDerivAt_hpl_cons zero [negOne] hx).const_mul (1 / 6 * π
      ^ 2 + 20))).add (((hasDerivAt_hpl_cons zero [zero] hx).const_mul (-8))))))).add
      ((((((hasDerivAt_hpl_cons zero [one] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons one
      [negOne] hx).const_mul (10)))).add ((((hasDerivAt_hpl_cons one [zero] hx).const_mul
      (-44))).add ((((hasDerivAt_hpl_cons one [one] hx).const_mul (2 / 3 * π ^ 2 - 60))).add
      (((hasDerivAt_hpl_cons negOne [negOne, zero] hx).const_mul (-2)))))).add
      (((((hasDerivAt_hpl_cons negOne [negOne, one] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons
      negOne [zero, negOne] hx).const_mul (-2)))).add ((((hasDerivAt_hpl_cons negOne [zero, zero]
      hx).const_mul (-3))).add ((((hasDerivAt_hpl_cons negOne [zero, one] hx).const_mul (2))).add
      (((hasDerivAt_hpl_cons negOne [one, negOne] hx).const_mul (-4)))))))).add
      (((((((hasDerivAt_hpl_cons negOne [one, zero] hx).const_mul (2))).add (((hasDerivAt_hpl_cons
      negOne [one, one] hx).const_mul (12)))).add ((((hasDerivAt_hpl_cons zero [negOne, negOne]
      hx).const_mul (-20))).add (((hasDerivAt_hpl_cons zero [negOne, one] hx).const_mul (6))))).add
      (((((hasDerivAt_hpl_cons zero [zero, negOne] hx).const_mul (24))).add (((hasDerivAt_hpl_cons
      zero [zero, zero] hx).const_mul (5)))).add ((((hasDerivAt_hpl_cons zero [zero, one]
      hx).const_mul (2))).add ((((hasDerivAt_hpl_cons zero [one, negOne] hx).const_mul (6))).add
      (((hasDerivAt_hpl_cons zero [one, zero] hx).const_mul (2))))))).add ((((((hasDerivAt_hpl_cons
      zero [one, one] hx).const_mul (20))).add (((hasDerivAt_hpl_cons one [negOne, negOne]
      hx).const_mul (-4)))).add ((((hasDerivAt_hpl_cons one [negOne, zero] hx).const_mul (2))).add
      ((((hasDerivAt_hpl_cons one [negOne, one] hx).const_mul (12))).add (((hasDerivAt_hpl_cons one
      [zero, negOne] hx).const_mul (42)))))).add (((((hasDerivAt_hpl_cons one [zero, zero]
      hx).const_mul (-6))).add (((hasDerivAt_hpl_cons one [zero, one] hx).const_mul (-8)))).add
      ((((hasDerivAt_hpl_cons one [one, negOne] hx).const_mul (12))).add ((((hasDerivAt_hpl_cons
      one [one, zero] hx).const_mul (-32))).add (((hasDerivAt_hpl_cons one [one, one] hx).const_mul
      (-28))))))))).add ((((((((hasDerivAt_hpl_cons negOne [zero, zero, one] hx).const_mul
      (4))).add (((hasDerivAt_hpl_cons negOne [one, zero, zero] hx).const_mul (-4)))).add
      ((((hasDerivAt_hpl_cons zero [negOne, negOne, zero] hx).const_mul (2))).add
      (((hasDerivAt_hpl_cons zero [negOne, negOne, one] hx).const_mul (4))))).add
      (((((hasDerivAt_hpl_cons zero [negOne, zero, negOne] hx).const_mul (2))).add
      (((hasDerivAt_hpl_cons zero [negOne, zero, zero] hx).const_mul (-1)))).add
      ((((hasDerivAt_hpl_cons zero [negOne, zero, one] hx).const_mul (-2))).add
      ((((hasDerivAt_hpl_cons zero [negOne, one, negOne] hx).const_mul (4))).add
      (((hasDerivAt_hpl_cons zero [negOne, one, zero] hx).const_mul (-2))))))).add
      ((((((hasDerivAt_hpl_cons zero [negOne, one, one] hx).const_mul (-12))).add
      (((hasDerivAt_hpl_cons zero [zero, negOne, negOne] hx).const_mul (-16)))).add
      ((((hasDerivAt_hpl_cons zero [zero, negOne, zero] hx).const_mul (3))).add
      ((((hasDerivAt_hpl_cons zero [zero, negOne, one] hx).const_mul (4))).add
      (((hasDerivAt_hpl_cons zero [zero, zero, negOne] hx).const_mul (8)))))).add
      (((((hasDerivAt_hpl_cons zero [zero, zero, one] hx).const_mul (-7))).add
      (((hasDerivAt_hpl_cons zero [zero, one, negOne] hx).const_mul (4)))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, zero] hx).const_mul (-3))).add
      ((((hasDerivAt_hpl_cons zero [zero, one, one] hx).const_mul (6))).add (((hasDerivAt_hpl_cons
      zero [one, negOne, negOne] hx).const_mul (4)))))))).add (((((((hasDerivAt_hpl_cons zero [one,
      negOne, zero] hx).const_mul (-2))).add (((hasDerivAt_hpl_cons zero [one, negOne, one]
      hx).const_mul (-12)))).add ((((hasDerivAt_hpl_cons zero [one, zero, zero] hx).const_mul
      (3))).add ((((hasDerivAt_hpl_cons zero [one, zero, one] hx).const_mul (8))).add
      (((hasDerivAt_hpl_cons zero [one, one, negOne] hx).const_mul (-12)))))).add
      (((((hasDerivAt_hpl_cons zero [one, one, zero] hx).const_mul (4))).add (((hasDerivAt_hpl_cons
      zero [one, one, one] hx).const_mul (28)))).add ((((hasDerivAt_hpl_cons one [negOne, zero,
      zero] hx).const_mul (-4))).add ((((hasDerivAt_hpl_cons one [zero, negOne, negOne]
      hx).const_mul (-36))).add (((hasDerivAt_hpl_cons one [zero, negOne, zero] hx).const_mul
      (6))))))).add ((((((hasDerivAt_hpl_cons one [zero, negOne, one] hx).const_mul (16))).add
      (((hasDerivAt_hpl_cons one [zero, zero, negOne] hx).const_mul (26)))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, zero] hx).const_mul (5))).add
      ((((hasDerivAt_hpl_cons one [zero, zero, one] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons
      one [zero, one, negOne] hx).const_mul (16)))))).add (((((hasDerivAt_hpl_cons one [zero, one,
      zero] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons one [zero, one, one] hx).const_mul
      (8)))).add ((((hasDerivAt_hpl_cons one [one, zero, negOne] hx).const_mul (24))).add
      ((((hasDerivAt_hpl_cons one [one, zero, zero] hx).const_mul (-4))).add (((hasDerivAt_hpl_cons
      one [one, one, zero] hx).const_mul (-16)))))))))
  )


/-- The primitive in the variable `ξ`. -/
noncomputable def i5Phi2 (x : ℝ) : ℝ := i5Phi2N0 x / x + i5Phi2N1 x + x * i5Phi2N2 x

/-- Derivative of the primitive in the variable `ξ`. -/
noncomputable def i5Phi2D (x : ℝ) : ℝ :=
  (i5Phi2dN0 x * x - i5Phi2N0 x) / x ^ 2 + i5Phi2dN1 x + (i5Phi2N2 x + x * i5Phi2dN2 x)

theorem hasDerivAt_i5Phi2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i5Phi2 (i5Phi2D x) x := by
  have h := (((hasDerivAt_i5Phi2N0 hx).div (hasDerivAt_id' x) hx.1.ne').add
      (hasDerivAt_i5Phi2N1 hx)).add ((hasDerivAt_id' x).mul (hasDerivAt_i5Phi2N2 hx))
  exact h.congr_deriv (by unfold i5Phi2D; ring)

private theorem i5Phi2D_scaled {x : ℝ} (hx : x ≠ 0) :
    i5Phi2D x * (-x ^ 2 / (1 - x ^ 2)) =
      (i5Phi2N0 x - x * i5Phi2dN0 x - x ^ 2 * i5Phi2dN1 x -
        x ^ 2 * i5Phi2N2 x - x ^ 3 * i5Phi2dN2 x) / (1 - x ^ 2) := by
  unfold i5Phi2D
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

private theorem i5C2_inv_sub (x : ℝ) : (x - 1)⁻¹ = -(1 - x)⁻¹ := by
  rw [show x - 1 = -(1 - x) by ring, inv_neg]

/-- Chain rule relating the primitive to the shuffled radial coefficient. -/
theorem i5Phi2D_mul_eq_linear {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i5Phi2D x * (-x ^ 2 / (1 - x ^ 2)) = i5G2Linear x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hx2 : 1 + x ≠ 0 := by linarith [hx.1]
  have hx3 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have h3x : (3 * x - 3)⁻¹ = -(1 - x)⁻¹ / 3 := by
    rw [show 3 * x - 3 = (-3) * (1 - x) by ring, mul_inv_rev]
    ring
  rw [i5Phi2D_scaled hx0, div_eq_iff hx3]
  unfold i5Phi2N0 i5Phi2N2 i5Phi2dN0 i5Phi2dN1 i5Phi2dN2 i5G2Linear
  simp only [kernel_zero, kernel_one, kernel_negOne, hpl_nil, div_eq_mul_inv, i5C2_inv_sub, h3x,
    one_mul]
  let c0 : ℝ :=
    ((((((40 * x ^ 2 + 2 / 3 * x * π ^ 2 + 2 * x * zeta3 + 66 * x)) + (((-1 / 6 * x ^ 2 * π ^ 2 -
      20 * x ^ 2 - 26 * x - 1 / 6 * π ^ 2 - 26) * hpl [negOne] x) + ((8 * x ^ 2 + 2 / 3 * x * π ^ 2
      + 4 * x) * hpl [zero] x))) + ((((4 * x ^ 2 + 2 / 3 * x * π ^ 2 + 38 * x - 40) * hpl [one] x)
      + ((20 * x ^ 2 + 4 * x + 16) * hpl [negOne, negOne] x)) + (((-8 * x) * hpl [negOne, zero] x)
      + ((-6 * x ^ 2 - 8 * x + 10) * hpl [negOne, one] x)))) + (((((-24 * x ^ 2 + 28 * x - 26) *
      hpl [zero, negOne] x) + ((-5 * x ^ 2 - 21 * x) * hpl [zero, zero] x)) + (((-2 * x ^ 2 + 10 *
      x - 32) * hpl [zero, one] x) + ((-6 * x ^ 2 - 8 * x + 10) * hpl [one, negOne] x))) + ((((-2 *
      x ^ 2 + 2 / 3 * x * π ^ 2 - 14 * x - 12) * hpl [one, zero] x) + ((-20 * x ^ 2 + 16 * x - 48)
      * hpl [one, one] x)) + (((-2 * x ^ 2 - 2) * hpl [negOne, negOne, zero] x) + ((-4 * x ^ 2 - 4)
      * hpl [negOne, negOne, one] x))))) + (((((-2 * x ^ 2 - 2) * hpl [negOne, zero, negOne] x) +
      (((x ^ 2 + 4 * x + 5) * hpl [negOne, zero, zero] x) + ((2 * x ^ 2 + 10) * hpl [negOne, zero,
      one] x))) + ((((-4 * x ^ 2 - 4) * hpl [negOne, one, negOne] x) + ((2 * x ^ 2 + 10) * hpl
      [negOne, one, zero] x)) + (((12 * x ^ 2 + 12) * hpl [negOne, one, one] x) + ((16 * x ^ 2 - 36
      * x + 16) * hpl [zero, negOne, negOne] x)))) + (((((-3 * x ^ 2 + 22 * x - 3) * hpl [zero,
      negOne, zero] x) + ((-4 * x ^ 2 + 16 * x + 4) * hpl [zero, negOne, one] x)) + (((-8 * x ^ 2 +
      50 * x - 20) * hpl [zero, zero, negOne] x) + ((-19 * x) * hpl [zero, zero, zero] x))) + ((((7
      * x ^ 2 + 4 * x - 17) * hpl [zero, zero, one] x) + ((-4 * x ^ 2 + 16 * x + 4) * hpl [zero,
      one, negOne] x)) + (((3 * x ^ 2 - 12 * x - 9) * hpl [zero, one, zero] x) + ((-6 * x ^ 2 + 8 *
      x - 30) * hpl [zero, one, one] x)))))) + ((((((-4 * x ^ 2 - 4) * hpl [one, negOne, negOne] x)
      + (((2 * x ^ 2 + 10) * hpl [one, negOne, zero] x) + ((12 * x ^ 2 + 12) * hpl [one, negOne,
      one] x))) + ((((24 * x - 8) * hpl [one, zero, negOne] x) + ((-3 * x ^ 2 - 28 * x + 1) * hpl
      [one, zero, zero] x)) + (((-8 * x ^ 2 - 20) * hpl [one, zero, one] x) + ((12 * x ^ 2 + 12) *
      hpl [one, one, negOne] x)))) + (((((-4 * x ^ 2 - 16 * x - 8) * hpl [one, one, zero] x) +
      ((-28 * x ^ 2 - 28) * hpl [one, one, one] x)) + (((-8 * x) * hpl [negOne, zero, zero, one] x)
      + ((8 * x) * hpl [negOne, one, zero, zero] x))) + ((((-4 * x) * hpl [zero, negOne, zero,
      zero] x) + ((-8 * x) * hpl [zero, negOne, zero, one] x)) + (((-8 * x) * hpl [zero, negOne,
      one, zero] x) + ((-8 * x) * hpl [zero, zero, negOne, one] x))))) + ((((((12 * x) * hpl [zero,
      zero, zero, negOne] x) + ((24 * x) * hpl [zero, zero, zero, one] x)) + (((-8 * x) * hpl
      [zero, zero, one, negOne] x) + ((12 * x) * hpl [zero, zero, one, zero] x))) + ((((24 * x) *
      hpl [zero, zero, one, one] x) + ((-8 * x) * hpl [zero, one, negOne, zero] x)) + (((8 * x) *
      hpl [zero, one, zero, negOne] x) + ((-4 * x) * hpl [zero, one, zero, zero] x)))) + (((((12 *
      x) * hpl [zero, one, zero, one] x) + ((4 * x) * hpl [zero, one, one, zero] x)) + (((8 * x) *
      hpl [one, negOne, zero, zero] x) + ((16 * x) * hpl [one, zero, negOne, zero] x))) + ((((24 *
      x) * hpl [one, zero, zero, negOne] x) + ((-24 * x) * hpl [one, zero, zero, zero] x)) + (((-8
      * x) * hpl [one, zero, one, zero] x) + ((-16 * x) * hpl [one, one, zero, zero] x))))))
  let c1 : ℝ :=
    ((((((7 / 6 * x ^ 2 * π ^ 2 + 2 * x ^ 2 * zeta3 - 66 * x ^ 2 - 1 / 2 * x * π ^ 2 - 2 * x *
      zeta3 - 40 * x)) + (((10 * x ^ 2 + 10 * x) * hpl [negOne] x) + ((-44 * x ^ 2 - 2 / 3 * x * π
      ^ 2 - 4 * x) * hpl [zero] x))) + (((2 / 3 * x ^ 2 * π ^ 2 - 60 * x ^ 2 - 2 / 3 * x * π ^ 2 -
      48 * x) * hpl [one] x) + (((-4 * x ^ 2 - 4 * x) * hpl [negOne, negOne] x) + ((2 * x ^ 2 + 10
      * x) * hpl [negOne, zero] x)))) + ((((12 * x ^ 2 + 12 * x) * hpl [negOne, one] x) + (((42 * x
      ^ 2 - 26 * x) * hpl [zero, negOne] x) + ((-6 * x ^ 2 + 16 * x) * hpl [zero, zero] x))) +
      (((-8 * x ^ 2 - 20 * x) * hpl [zero, one] x) + (((12 * x ^ 2 + 12 * x) * hpl [one, negOne] x)
      + ((-40 * x ^ 2 - 2 / 3 * x * π ^ 2 + 4 * x - 2 / 3 * π ^ 2 + 8) * hpl [one, zero] x))))) +
      (((((-28 * x ^ 2 - 28 * x) * hpl [one, one] x) + (((-4 * x ^ 2 - 4 * x) * hpl [negOne, zero,
      zero] x) + ((-36 * x ^ 2 + 36 * x) * hpl [zero, negOne, negOne] x))) + (((6 * x ^ 2 - 22 * x)
      * hpl [zero, negOne, zero] x) + (((16 * x ^ 2 - 16 * x) * hpl [zero, negOne, one] x) + ((26 *
      x ^ 2 - 50 * x) * hpl [zero, zero, negOne] x)))) + ((((5 * x ^ 2 + 19 * x) * hpl [zero, zero,
      zero] x) + (((-x ^ 2 - 8 * x - 15) * hpl [zero, zero, one] x) + ((16 * x ^ 2 - 16 * x) * hpl
      [zero, one, negOne] x))) + (((-4 * x ^ 2 + 12 * x) * hpl [zero, one, zero] x) + (((8 * x ^ 2
      - 8 * x) * hpl [zero, one, one] x) + ((24 * x ^ 2 - 24 * x) * hpl [one, zero, negOne] x))))))
      + ((((((-7 * x ^ 2 + 32 * x + 15) * hpl [one, zero, zero] x) + (((-16 * x ^ 2 + 16 * x) * hpl
      [one, one, zero] x) + ((4 * x ^ 2 + 8 * x + 4) * hpl [negOne, zero, zero, one] x))) + (((-4 *
      x ^ 2 - 8 * x - 4) * hpl [negOne, one, zero, zero] x) + (((-x ^ 2 + 4 * x + 5) * hpl [zero,
      negOne, zero, zero] x) + ((-2 * x ^ 2 + 8 * x + 10) * hpl [zero, negOne, zero, one] x)))) +
      ((((-2 * x ^ 2 + 8 * x + 10) * hpl [zero, negOne, one, zero] x) + (((4 * x ^ 2 + 8 * x + 4) *
      hpl [zero, zero, negOne, one] x) + ((8 * x ^ 2 - 12 * x - 20) * hpl [zero, zero, zero,
      negOne] x))) + (((-7 * x ^ 2 - 24 * x - 17) * hpl [zero, zero, zero, one] x) + (((4 * x ^ 2 +
      8 * x + 4) * hpl [zero, zero, one, negOne] x) + ((-3 * x ^ 2 - 12 * x - 9) * hpl [zero, zero,
      one, zero] x))))) + (((((6 * x ^ 2 - 24 * x - 30) * hpl [zero, zero, one, one] x) + (((-2 * x
      ^ 2 + 8 * x + 10) * hpl [zero, one, negOne, zero] x) + ((-8 * x - 8) * hpl [zero, one, zero,
      negOne] x))) + (((3 * x ^ 2 + 4 * x + 1) * hpl [zero, one, zero, zero] x) + (((8 * x ^ 2 - 12
      * x - 20) * hpl [zero, one, zero, one] x) + ((4 * x ^ 2 - 4 * x - 8) * hpl [zero, one, one,
      zero] x)))) + ((((-4 * x ^ 2 - 8 * x - 4) * hpl [one, negOne, zero, zero] x) + (((6 * x ^ 2 -
      16 * x - 22) * hpl [one, zero, negOne, zero] x) + ((26 * x ^ 2 - 24 * x - 50) * hpl [one,
      zero, zero, negOne] x))) + (((5 * x ^ 2 + 24 * x + 19) * hpl [one, zero, zero, zero] x) +
      (((-4 * x ^ 2 + 8 * x + 12) * hpl [one, zero, one, zero] x) + ((-4 * x ^ 2 + 16 * x + 20) *
      hpl [one, one, zero, zero] x))))))
  let c2 : ℝ :=
    ((((1 / 6 * x ^ 2 * π ^ 2 + 26 * x ^ 2 - 1 / 6 * x * π ^ 2 - 26 * x)) + (((-16 * x ^ 2 + 16 *
      x) * hpl [negOne] x) + ((-4 * x ^ 2) * hpl [zero] x))) + ((((-10 * x ^ 2 + 10 * x) * hpl
      [one] x) + ((2 * x ^ 2 - 2 * x) * hpl [negOne, zero] x)) + (((4 * x ^ 2 - 4 * x) * hpl
      [negOne, one] x) + ((2 * x ^ 2 - 2 * x) * hpl [zero, negOne] x)))) + ((((3 * x ^ 2 + 5 * x) *
      hpl [zero, zero] x) + (((-2 * x ^ 2 + 10 * x) * hpl [zero, one] x) + ((4 * x ^ 2 - 4 * x) *
      hpl [one, negOne] x))) + ((((-2 * x ^ 2 + 10 * x) * hpl [one, zero] x) + ((-12 * x ^ 2 + 12 *
      x) * hpl [one, one] x)) + (((-4 * x ^ 2 + 4 * x) * hpl [zero, zero, one] x) + ((4 * x ^ 2 - 4
      * x) * hpl [one, zero, zero] x))))
  linear_combination (norm := (dsimp only [c0, c1, c2]; ring))
    c0 * mul_inv_cancel₀ hx0 + c1 * mul_inv_cancel₀ hx1 +
    c2 * mul_inv_cancel₀ hx2

end QED.ThreeLoopD
