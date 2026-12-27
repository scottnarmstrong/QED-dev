/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Polylog.Basic
import QED.FourLoop.Quadrature.EtaCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group III, decimals: the constants

Generated file. The numbers in the start conditions of the closed system and in the final formula
are combinations of `π ^ 2`, `log 2`, `ζ(3)`, `ζ(5)` and `Li 4 (1 / 2)`. Here each of them is
given as an integer divided by `2 ^ 330`, with an error of at most `2 ^ (-330)`:

* `total_near`: `3072 · 3 · a1SixSetE`;
* `startOne_near`, `startThree_near`, `startSix_near`: the three start values, without the factor
  `vertexNorm 4`.

The enclosures of the five numbers come from
`QED.FourLoop.Quadrature.EtaCert`, which the kernel evaluates.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.FourLoop.SetThree.Num.Constants

/-- `2 ^ 330 · 3072 · 3 · a1SixSetE`, rounded. -/
def totalInt : ℤ :=
  18242303039080 * 10 ^ 90 +
    242518784463073633157612347797352642174973454384108828522218359526809999105503712986094989

/-- `2 ^ 330` times the first start value without the factor `vertexNorm 4`, rounded. -/
def startOneInt : ℤ :=
  3550731 * 10 ^ 90 +
    696076318059046269849216917800898002322878591617574302932483689933765220654583625287375087

/-- `2 ^ 330` times the second start value without the factor `vertexNorm 4`, rounded. -/
def startThreeInt : ℤ :=
  -(4472149 * 10 ^ 90 +
    331118835946552226716248462430526024304171551633336971379280995545411117699780719454700026)

/-- `2 ^ 330` times the third start value without the factor `vertexNorm 4`, rounded. -/
def startSixInt : ℤ :=
  825780013048361532405380246714059203515582875941031499934028033796461441414094767668823801210734

/-- Bounds of a product of two positive numbers. -/
private theorem mul_mem {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) ((ha.trans hx.1).trans hx.2)⟩

/-- The closed form in terms of `π ^ 2` and the values of the polylogarithms. -/
private theorem closed : QED.ThreeLoop.a1SixSetE =
    20 / 3 * Li 4 (1 / 2) + 5 / 18 * (log 2 * log 2 * (log 2 * log 2)) -
      5 / 18 * (π ^ 2 * (log 2 * log 2)) - 22 / 3 * (π ^ 2 * log 2) - 139 / 2160 * (π ^ 2 * π ^ 2) +
      103 / 72 * (π ^ 2 * zeta3) + 23 / 6 * π ^ 2 + 241 / 24 * zeta3 - 235 / 24 * zeta5 -
      101 / 64 := by
  unfold QED.ThreeLoop.a1SixSetE Li zeta3 zeta5
  ring

/-- The power in parts which `norm_num` evaluates. -/
private theorem two_pow : (2 : ℝ) ^ 330 = (2 ^ 200) ^ 1 * 2 ^ 130 := by
  rw [← pow_mul, ← pow_add]

/-- **The constant of the final formula.** -/
theorem total_near :
    |(2 : ℝ) ^ 330 * (3072 * (3 * QED.ThreeLoop.a1SixSetE)) - (totalInt : ℝ)| ≤ 1 := by
  have hp := QFT.MomentBounds.piSq
  have hl := QFT.MomentBounds.logTwo
  have hz := QFT.MomentBounds.z3
  have hw := QFT.MomentBounds.z5
  have ha := QFT.MomentBounds.liFour
  have hll := mul_mem hl hl (by norm_num) (by norm_num)
  have h1 := mul_mem hll hll (by norm_num) (by norm_num)
  have h2 := mul_mem hp hll (by norm_num) (by norm_num)
  have h3 := mul_mem hp hl (by norm_num) (by norm_num)
  have h4 := mul_mem hp hp (by norm_num) (by norm_num)
  have h5 := mul_mem hp hz (by norm_num) (by norm_num)
  rw [two_pow, closed, totalInt, abs_le]
  push_cast
  constructor
  · linarith only [h1.1, h2.2, h3.2, h4.2, h5.1, hp.1, hz.1, hw.2, ha.1]
  · linarith only [h1.2, h2.1, h3.1, h4.1, h5.2, hp.2, hz.2, hw.1, ha.2]

/-- **The first start value.** -/
theorem startOne_near : |(2 : ℝ) ^ 330 * (1 / 616) - (startOneInt : ℝ)| ≤ 1 := by
  rw [two_pow, startOneInt, abs_le]
  push_cast
  constructor <;> norm_num

/-- **The second start value.** -/
theorem startThree_near :
    |(2 : ℝ) ^ 330 * ((3 / 8 * zeta3 - π ^ 2 * log 2 / 4) / 616) - (startThreeInt : ℝ)| ≤ 1 := by
  have hz := QFT.MomentBounds.z3
  have h := mul_mem QFT.MomentBounds.piSq QFT.MomentBounds.logTwo (by norm_num) (by norm_num)
  rw [two_pow, startThreeInt, abs_le]
  push_cast
  constructor
  · linarith only [hz.1, h.2]
  · linarith only [hz.2, h.1]

/-- **The third start value.** -/
theorem startSix_near :
    |(2 : ℝ) ^ 330 * ((π ^ 2 * log 2 / 8 + zeta3 / 16) / 2464) - (startSixInt : ℝ)| ≤ 1 := by
  have hz := QFT.MomentBounds.z3
  have h := mul_mem QFT.MomentBounds.piSq QFT.MomentBounds.logTwo (by norm_num) (by norm_num)
  rw [two_pow, startSixInt, abs_le]
  push_cast
  constructor
  · linarith only [hz.1, h.1]
  · linarith only [hz.2, h.2]

end QED.FourLoop.SetThree.Num.Constants
