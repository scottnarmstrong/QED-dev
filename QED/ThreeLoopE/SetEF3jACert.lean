/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jANum

/-!
# The photon-damped row of the letter `A` of f3j

After the integration over the line `5` the numerator of the row over the lines `3, 4` is
`(d + 2) N₀ + 4 N₁`, where `N₀, N₁` are the coefficients of `u` and `u x` in `jsPh .A`. One
integration by parts in the inner line reduces it to the bare numerator of `a₂` in f2b (`cert`).
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j.LetA

open QED.Algebra.IBPCert Engine Engine.CPoly Engine.Rainbow LetC LetD

/-! ### The photon-damped row -/

/-- The coefficient of `u x ^ n`. -/
def coefU (n : ℤ) (l : LinComb) : LinComb := l.filterMap fun t => match t.1 with
  | [i, j, k, a, c, b] =>
    bif intIsZero (Int.sub i 1) && intIsZero (Int.sub a n) then some ([0, j, k, 0, c, b], t.2)
      else none
  | _ => none

/-- `N₀`, the coefficient of `u` in the photon-damped row. -/
def ph0 : LinComb := coefU 0 (jsPh .A)

/-- `N₁`, the coefficient of `u x` in the photon-damped row. -/
def ph1 : LinComb := coefU 1 (jsPh .A)

theorem jsPh_A : jsPh .A = LinComb.add (jpMul [([1, 0, 0, 0, 0, 0], [1])] ph0)
    (jpMul [([1, 0, 0, 1, 0, 0], [1])] ph1) := by decide +kernel

theorem shapePh0 : ShapeD ph0 := by unfold ShapeD; decide +kernel

theorem shapePh1 : ShapeD ph1 := by unfold ShapeD; decide +kernel

/-- `4 (d + 2) (d - 2) ^ 2 = 32 (s + 1) (s - 1) ^ 2` with `s = d / 2`. -/
def cH : CPoly := [([], 32), ([1], -32), ([2], -32), ([3], 32)]

/-- The certificate: `(d + 2) N₀ + 4 N₁` is `8 (d + 2) (d - 2) ^ 2` times the bare numerator of `a₂`
in f2b up to one integration by parts. -/
def cert : LetterCert where
  data := add (mul [([], 2), ([1], 2)] (dat ph0)) (smul 4 (dat ph1))
  kNum := smul 2 cH
  kDen := [([], 1)]
  value := valueP
  prim := [(1, smul (-1) (mul cH valueP))]
  mult := []

theorem cert_check : cert.check table = true := by decide +kernel

end QED.ThreeLoopE.SetEF3j.LetA
