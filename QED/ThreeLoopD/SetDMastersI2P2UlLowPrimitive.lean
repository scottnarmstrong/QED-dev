/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowOuter
public import QED.Polylog.HPLBasic
import QED.ThreeLoopD.SetDMastersI2P2UlLowKernelNorm
import QED.ThreeLoopD.SetDMastersI2P2UlLowNorm

/-!
# Ordinary HPL primitive for the low mixed moment

Integration by parts reduces rational coefficients to simple poles.
Their kernels prefix the corresponding HPL letters. The derivative
check uses a common denominator after collecting the leading ones.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Antiderivative with the weight-two and weight-three constants as parameters. -/
@[expose] noncomputable def i2P2Ul_lowPrim (a b t : ℝ) : ℝ :=
  (((1 / 2) * (((((((((((((((((-20) * (log t)) * (hpl [one] t)) + (((-4) * (log t)) * a)) + ((2 *
  (hpl [one] t)) * ((log t)) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * (log t)) * ((hpl [one] t)) ^ 2))
  + ((4 * (hpl [one] t)) * a)) + ((8 * t) * ((log t)) ^ 3)) + ((48 * t) * ((log t)) ^ 2)) +
  ((((-20) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one] t)) ^ 2)) + ((((-4) *
  (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + ((((-2) * (hpl [one] t)) * t)
  * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((20 * (log t)) * (hpl [one] t)) * t))))
  + (((((-1) * (hpl [negOne] t)) * (t)⁻¹) * ((((((((((((((((((((((b + ((-10) * (hpl [one] t))) +
  ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) + (b * (t) ^ 2)) + (((-8) * a) * (t) ^ 2)) + (((-6) *
  a) * t)) + (((-2) * (log t)) * a)) + (((-2) * ((hpl [one] t)) ^ 2) * (t) ^ 2)) + ((2 * t) * (a)
  ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 * ((log t)) ^ 3) * (t) ^ 2)) + ((10 * (hpl [one] t)) *
  (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) + ((37 * ((log t)) ^ 2) * (t) ^ 2)) + ((38 * (log t)) *
  t)) + ((38 * (log t)) * (t) ^ 2)) + ((((-14) * (log t)) * a) * t)) + ((((-10) * (log t)) * a) *
  (t) ^ 2)) + ((((-4) * (log t)) * (hpl [one] t)) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) +
  (((2 * (log t)) * b) * t)) + (((4 * (log t)) * (hpl [one] t)) * (t) ^ 2))))
  + (((hpl [zero, one] t) * (((((-2) * (log t)) + (t * ((log t)) ^ 2)) + (((-8) * (log t)) * t)) +
  ((2 * a) * t))) + (((hpl [zero, negOne] t) * (t)⁻¹) * (((((((((((a + (2 * (hpl [one] t))) + (56
  * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl [one] t)) * t)) + (((-4) * a) * t)) + ((2 * (hpl
  [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) + ((9 * ((log t)) ^ 2) * (t) ^ 2)) + ((32 *
  (log t)) * (t) ^ 2)) + ((58 * (log t)) * t)) + ((((-2) * (log t)) * a) * t))))
  + ((((-8) * (hpl [negOne, one] t)) * (log t)) + (((4 * (hpl [negOne, negOne] t)) * (t)⁻¹) *
  ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^ 2)) + (7 * (t) ^
  2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2)) + ((2 * (hpl [one]
  t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^ 2)) + ((13 * t) *
  ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) + ((((-6) * (log t)) * a)
  * t))) + (2 * (hpl [zero, zero, one] t)) + (((-2) * (hpl [zero, zero, negOne] t)) * (((27 +
  ((-2) * a)) + (8 * (log t))) + ((4 * (log t)) * t))))
  + ((((4 * (hpl [zero, one, one] t)) * (log t)) * t) + (((4 * (hpl [zero, one, negOne] t)) *
  (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((4 * (hpl [zero, negOne,
  one] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (5 * t)) + ((log t) * (t) ^ 2))) + ((((-4) * (hpl
  [zero, negOne, negOne] t)) * (t)⁻¹) * ((((((15 + (4 * (log t))) + (15 * (t) ^ 2)) + (26 * t)) +
  (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^ 2))) + (((2 * (hpl [negOne,
  zero, one] t)) * (t)⁻¹) * ((((4 + (4 * (t) ^ 2)) + (((-1) * t) * ((log t)) ^ 2)) + (((-2) * a) *
  t)) + ((6 * (log t)) * t))) + ((((-2) * (hpl [negOne, zero, negOne] t)) * (t)⁻¹) * (((((((15 +
  (4 * (log t))) + (6 * t)) + (15 * (t) ^ 2)) + (((-6) * a) * t)) + ((9 * t) * ((log t)) ^ 2)) +
  ((12 * (log t)) * (t) ^ 2)) + ((22 * (log t)) * t))))
  + (((((-4) * (hpl [negOne, negOne, negOne] t)) * (t)⁻¹) * (((((((-9) + (9 * (t) ^ 2)) + (12 *
  (log t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) * ((log t)) ^ 2)) + ((40
  * (log t)) * t))) + (16 * (hpl [zero, zero, zero, negOne] t)) + ((((-4) * (hpl [zero, zero, one,
  negOne] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + ((((-4) * (hpl [zero, zero, negOne,
  one] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + (((8 * (hpl [zero, zero, negOne, negOne]
  t)) * (t)⁻¹) * ((((-1) + ((-8) * t)) + (5 * (t) ^ 2)) + (((-4) * (log t)) * t))) + (((((-2) *
  (hpl [zero, one, zero, negOne] t)) * (t)⁻¹) * (1 + t)) * ((-1) + t)))
  + (((((-4) * (hpl [zero, one, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-4) * (hpl [zero,
  one, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl [zero, one, negOne, negOne] t))
  * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-2) * (hpl [zero, negOne, zero, one] t)) * (t)⁻¹) * (((-1) + (t)
  ^ 2) + (((-2) * (log t)) * t))) + (((4 * (hpl [zero, negOne, zero, negOne] t)) * (t)⁻¹) * (((-1)
  + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + ((((-4) * (hpl [zero, negOne, one, one] t)) * (t)⁻¹)
  * (1 + (t) ^ 2)))
  + (((((-8) * (hpl [zero, negOne, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl
  [zero, negOne, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + (((4 * (hpl [zero, negOne, negOne,
  negOne] t)) * (t)⁻¹) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 * (log t)) * t))) + (((8 *
  (hpl [negOne, zero, zero, negOne] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log t)) * t))) +
  ((((-4) * (hpl [negOne, zero, one, one] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log t)) * t))) +
  ((((-4) * (hpl [negOne, zero, one, negOne] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6 * t)) + ((2 *
  (log t)) * t))))
  + (((((-4) * (hpl [negOne, zero, negOne, one] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6 * t)) + ((2 *
  (log t)) * t))) + (((4 * (hpl [negOne, zero, negOne, negOne] t)) * (t)⁻¹) * (((11 + (11 * (t) ^
  2)) + (44 * t)) + ((38 * (log t)) * t))) + ((-24) * (hpl [negOne, negOne, zero, one] t)) + (((8
  * (hpl [negOne, negOne, zero, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (11 * t)) + ((8 *
  (log t)) * t))) + ((192 * (hpl [negOne, negOne, negOne, negOne] t)) * (log t)) + (8 * (hpl
  [zero, zero, zero, one, negOne] t)))
  + ((8 * (hpl [zero, zero, zero, negOne, one] t)) + (16 * (hpl [zero, zero, zero, negOne, negOne]
  t)) + (4 * (hpl [zero, zero, one, zero, negOne] t)) + ((-8) * (hpl [zero, zero, one, one,
  negOne] t)) + ((-8) * (hpl [zero, zero, one, negOne, one] t)) + ((-16) * (hpl [zero, zero, one,
  negOne, negOne] t)))
  + (((-28) * (hpl [zero, zero, negOne, zero, negOne] t)) + ((-8) * (hpl [zero, zero, negOne, one,
  one] t)) + ((-16) * (hpl [zero, zero, negOne, one, negOne] t)) + ((-16) * (hpl [zero, zero,
  negOne, negOne, one] t)) + (104 * (hpl [zero, zero, negOne, negOne, negOne] t)) + ((-64) * (hpl
  [zero, negOne, zero, negOne, negOne] t)))
  + (((-32) * (hpl [zero, negOne, negOne, zero, negOne] t)) + ((-192) * (hpl [zero, negOne,
  negOne, negOne, negOne] t)) + ((-64) * (hpl [negOne, zero, zero, negOne, negOne] t)) + (16 *
  (hpl [negOne, zero, one, one, negOne] t)) + (16 * (hpl [negOne, zero, one, negOne, one] t)) +
  (32 * (hpl [negOne, zero, one, negOne, negOne] t)))
  + (((-32) * (hpl [negOne, zero, negOne, zero, negOne] t)) + (16 * (hpl [negOne, zero, negOne,
  one, one] t)) + (32 * (hpl [negOne, zero, negOne, one, negOne] t)) + (32 * (hpl [negOne, zero,
  negOne, negOne, one] t)) + ((-336) * (hpl [negOne, zero, negOne, negOne, negOne] t)) + ((-32) *
  (hpl [negOne, negOne, zero, zero, negOne] t)))
  + ((16 * (hpl [negOne, negOne, zero, one, one] t)) + (16 * (hpl [negOne, negOne, zero, one,
  negOne] t)) + (16 * (hpl [negOne, negOne, zero, negOne, one] t)) + ((-176) * (hpl [negOne,
  negOne, zero, negOne, negOne] t)) + ((-64) * (hpl [negOne, negOne, negOne, zero, negOne] t)))

private noncomputable def lowPrimNum0 (a b t : ℝ) : ℝ :=
  (((((-1 / 2) * t) * (1 + t)) * ((-1) + t)) * ((((((((((((((((((((-20) * (hpl [one] t)) + ((-4) *
  a)) + (4 * ((hpl [one] t)) ^ 2)) + (((-16) * a) * t)) + (((-4) * t) * ((hpl [one] t)) ^ 2)) +
  ((2 * b) * t)) + ((2 * t) * (a) ^ 2)) + ((4 * (log t)) * (hpl [one] t))) + ((8 * t) * ((log t))
  ^ 3)) + ((20 * (hpl [one] t)) * t)) + ((74 * t) * ((log t)) ^ 2)) + ((76 * (log t)) * t)) +
  ((((-26) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one] t)) ^ 2)) + ((((-4) *
  (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + ((((-2) * (hpl [one] t)) * t)
  * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((24 * (log t)) * (hpl [one] t)) * t)))

private theorem hasDerivAt_lowPrimPart0 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((1 / 2) * (((((((((((((((((-20) * (log t)) * (hpl [one] t)) + (((-4) *
    (log t)) * a)) + ((2 * (hpl [one] t)) * ((log t)) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * (log
    t)) * ((hpl [one] t)) ^ 2)) + ((4 * (hpl [one] t)) * a)) + ((8 * t) * ((log t)) ^ 3)) + ((48 *
    t) * ((log t)) ^ 2)) + ((((-20) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one]
    t)) ^ 2)) + ((((-4) * (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) +
    ((((-2) * (hpl [one] t)) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((20 * (log
    t)) * (hpl [one] t)) * t))))
      (lowPrimNum0 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have h0 :=
    ((hasDerivAt_const t ((1 / 2) : ℝ)).mul (((((((((((((((((hasDerivAt_const t ((-20) : ℝ)).mul
    dL).mul d1).add (((hasDerivAt_const t ((-4) : ℝ)).mul dL).mul (hasDerivAt_const t (a :
    ℝ)))).add (((hasDerivAt_const t (2 : ℝ)).mul d1).mul (dL.pow 2))).add (((hasDerivAt_const t (2
    : ℝ)).mul dt).mul ((hasDerivAt_const t (a : ℝ)).pow 2))).add (((hasDerivAt_const t (4 :
    ℝ)).mul dL).mul (d1.pow 2))).add (((hasDerivAt_const t (4 : ℝ)).mul d1).mul (hasDerivAt_const
    t (a : ℝ)))).add (((hasDerivAt_const t (8 : ℝ)).mul dt).mul (dL.pow 3))).add
    (((hasDerivAt_const t (48 : ℝ)).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t ((-20) :
    ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)).add ((((hasDerivAt_const t ((-4) :
    ℝ)).mul dL).mul dt).mul (d1.pow 2))).add ((((hasDerivAt_const t ((-4) : ℝ)).mul d1).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add ((((hasDerivAt_const t ((-3) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t ((-2) :
    ℝ)).mul d1).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t (2 : ℝ)).mul dL).mul
    (hasDerivAt_const t (b : ℝ))).mul dt)).add ((((hasDerivAt_const t (20 : ℝ)).mul dL).mul
    d1).mul dt)))
  refine h0.congr_deriv ?_
  simp only [kernel_one, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, zero_mul,
    mul_zero, zero_add, add_zero]
  unfold lowPrimNum0
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum1 (a b t : ℝ) : ℝ :=
  ((((hpl [negOne] t) * (1 + t)) * ((-1) + t)) * ((((((((((((((((((((((-1) * b) + ((-2) * ((hpl
  [one] t)) ^ 2)) + (4 * a)) + (10 * (hpl [one] t))) + (28 * t)) + (28 * (t) ^ 2)) + (b * (t) ^
  2)) + (((-18) * a) * (t) ^ 2)) + (((-14) * a) * t)) + (((-2) * ((hpl [one] t)) ^ 2) * (t) ^ 2))
  + ((2 * (log t)) * a)) + ((2 * b) * t)) + ((4 * ((log t)) ^ 3) * (t) ^ 2)) + ((12 * t) * ((log
  t)) ^ 2)) + ((18 * (hpl [one] t)) * (t) ^ 2)) + ((49 * ((log t)) ^ 2) * (t) ^ 2)) + ((74 * (log
  t)) * t)) + ((108 * (log t)) * (t) ^ 2)) + ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-6) * (log
  t)) * a) * t)) + (((4 * (log t)) * (hpl [one] t)) * (t) ^ 2))) + ((t * ((-1) + t)) *
  ((((((((((((((((((((((b + ((-10) * (hpl [one] t))) + ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) +
  (b * (t) ^ 2)) + (((-8) * a) * (t) ^ 2)) + (((-6) * a) * t)) + (((-2) * (log t)) * a)) + (((-2)
  * ((hpl [one] t)) ^ 2) * (t) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 *
  ((log t)) ^ 3) * (t) ^ 2)) + ((10 * (hpl [one] t)) * (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) +
  ((37 * ((log t)) ^ 2) * (t) ^ 2)) + ((38 * (log t)) * t)) + ((38 * (log t)) * (t) ^ 2)) +
  ((((-14) * (log t)) * a) * t)) + ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-4) * (log t)) *
  (hpl [one] t)) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((4 *
  (log t)) * (hpl [one] t)) * (t) ^ 2)))

private theorem hasDerivAt_lowPrimPart1 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((-1) * (hpl [negOne] t)) * (t)⁻¹) * ((((((((((((((((((((((b + ((-10) *
    (hpl [one] t))) + ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) + (b * (t) ^ 2)) + (((-8) * a) *
    (t) ^ 2)) + (((-6) * a) * t)) + (((-2) * (log t)) * a)) + (((-2) * ((hpl [one] t)) ^ 2) * (t)
    ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 * ((log t)) ^ 3) * (t) ^ 2)) +
    ((10 * (hpl [one] t)) * (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) + ((37 * ((log t)) ^ 2) * (t)
    ^ 2)) + ((38 * (log t)) * t)) + ((38 * (log t)) * (t) ^ 2)) + ((((-14) * (log t)) * a) * t)) +
    ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-4) * (log t)) * (hpl [one] t)) * t)) + ((((-3) *
    a) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((4 * (log t)) * (hpl [one] t)) *
    (t) ^ 2))))
      (lowPrimNum1 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have dm := hasDerivAt_hpl_cons negOne [] ht
  have h0 :=
    ((((hasDerivAt_const t ((-1) : ℝ)).mul dm).mul dR).mul (((((((((((((((((((((((hasDerivAt_const
    t (b : ℝ)).add ((hasDerivAt_const t ((-10) : ℝ)).mul d1)).add ((hasDerivAt_const t ((-6) :
    ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const t (2 : ℝ)).mul (d1.pow 2))).add
    ((hasDerivAt_const t (b : ℝ)).mul (dt.pow 2))).add (((hasDerivAt_const t ((-8) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add (((hasDerivAt_const t ((-6) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add (((hasDerivAt_const t ((-2) : ℝ)).mul dL).mul
    (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((-2) : ℝ)).mul (d1.pow 2)).mul
    (dt.pow 2))).add (((hasDerivAt_const t (2 : ℝ)).mul dt).mul ((hasDerivAt_const t (a : ℝ)).pow
    2))).add (((hasDerivAt_const t (4 : ℝ)).mul dt).mul (dL.pow 3))).add (((hasDerivAt_const t (4
    : ℝ)).mul (dL.pow 3)).mul (dt.pow 2))).add (((hasDerivAt_const t (10 : ℝ)).mul d1).mul (dt.pow
    2))).add (((hasDerivAt_const t (37 : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t
    (37 : ℝ)).mul (dL.pow 2)).mul (dt.pow 2))).add (((hasDerivAt_const t (38 : ℝ)).mul dL).mul
    dt)).add (((hasDerivAt_const t (38 : ℝ)).mul dL).mul (dt.pow 2))).add ((((hasDerivAt_const t
    ((-14) : ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)).add ((((hasDerivAt_const t
    ((-10) : ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add
    ((((hasDerivAt_const t ((-4) : ℝ)).mul dL).mul d1).mul dt)).add ((((hasDerivAt_const t ((-3) :
    ℝ)).mul (hasDerivAt_const t (a : ℝ))).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t (2 :
    ℝ)).mul dL).mul (hasDerivAt_const t (b : ℝ))).mul dt)).add ((((hasDerivAt_const t (4 : ℝ)).mul
    dL).mul d1).mul (dt.pow 2))))
  refine h0.congr_deriv ?_
  simp only [kernel_one, kernel_negOne, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply,
    Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero]
  unfold lowPrimNum1
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum2 (a _b t : ℝ) : ℝ :=
  ((((((-1) * (hpl [zero, one] t)) * t) * (1 + t)) * ((-1) + t)) * (((((-2) + ((-8) * t)) + (t *
  ((log t)) ^ 2)) + (((-6) * (log t)) * t)) + ((2 * a) * t))) + ((((((-1) * (hpl [one] t)) * t) *
  (1 + t)) * ((-1) + t)) * (((((-2) * (log t)) + (t * ((log t)) ^ 2)) + (((-8) * (log t)) * t)) +
  ((2 * a) * t))) + (((((-1) * (hpl [zero, negOne] t)) * (1 + t)) * ((-1) + t)) * (((((((((((-1) *
  a) + ((-2) * (hpl [one] t))) + (30 * (t) ^ 2)) + (60 * t)) + (((-7) * a) * (t) ^ 2)) + (((-2) *
  a) * t)) + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((9 * ((log t)) ^ 2) * (t) ^ 2)) + ((12 * (log t))
  * t)) + ((50 * (log t)) * (t) ^ 2))) + (((((-1) * (hpl [negOne] t)) * (1 + t)) * ((-1) + t)) *
  (((((((((((a + (2 * (hpl [one] t))) + (56 * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl [one]
  t)) * t)) + (((-4) * a) * t)) + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) +
  ((9 * ((log t)) ^ 2) * (t) ^ 2)) + ((32 * (log t)) * (t) ^ 2)) + ((58 * (log t)) * t)) + ((((-2)
  * (log t)) * a) * t)))

private theorem hasDerivAt_lowPrimPart2 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((hpl [zero, one] t) * (((((-2) * (log t)) + (t * ((log t)) ^ 2)) +
    (((-8) * (log t)) * t)) + ((2 * a) * t))) + (((hpl [zero, negOne] t) * (t)⁻¹) * (((((((((((a +
    (2 * (hpl [one] t))) + (56 * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl [one] t)) * t)) +
    (((-4) * a) * t)) + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) + ((9 *
    ((log t)) ^ 2) * (t) ^ 2)) + ((32 * (log t)) * (t) ^ 2)) + ((58 * (log t)) * t)) + ((((-2) *
    (log t)) * a) * t))))
      (lowPrimNum2 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have d01 := hasDerivAt_hpl_cons zero [one] ht
  have d0m := hasDerivAt_hpl_cons zero [negOne] ht
  have h0 :=
    (d01.mul (((((hasDerivAt_const t ((-2) : ℝ)).mul dL).add (dt.mul (dL.pow 2))).add
    (((hasDerivAt_const t ((-8) : ℝ)).mul dL).mul dt)).add (((hasDerivAt_const t (2 : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)))
  have h1 :=
    ((d0m.mul dR).mul ((((((((((((hasDerivAt_const t (a : ℝ)).add ((hasDerivAt_const t (2 :
    ℝ)).mul d1)).add ((hasDerivAt_const t (56 : ℝ)).mul dt)).add (((hasDerivAt_const t ((-7) :
    ℝ)).mul (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add (((hasDerivAt_const t ((-4) :
    ℝ)).mul d1).mul dt)).add (((hasDerivAt_const t ((-4) : ℝ)).mul (hasDerivAt_const t (a :
    ℝ))).mul dt)).add (((hasDerivAt_const t (2 : ℝ)).mul d1).mul (dt.pow 2))).add
    (((hasDerivAt_const t (6 : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t (9 : ℝ)).mul
    (dL.pow 2)).mul (dt.pow 2))).add (((hasDerivAt_const t (32 : ℝ)).mul dL).mul (dt.pow 2))).add
    (((hasDerivAt_const t (58 : ℝ)).mul dL).mul dt)).add ((((hasDerivAt_const t ((-2) : ℝ)).mul
    dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)))
  refine (h0.add h1).congr_deriv ?_
  simp only [kernel_zero, kernel_one, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply,
    Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  unfold lowPrimNum2
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum3 (a b t : ℝ) : ℝ :=
  ((((8 * (hpl [negOne, one] t)) * t) * (1 + t)) * ((-1) + t)) + ((((8 * (log t)) * (hpl [one] t))
  * (t) ^ 2) * ((-1) + t)) + (((((-4) * (hpl [negOne, negOne] t)) * (1 + t)) * ((-1) + t)) *
  (((((((((((((15 + ((-3) * ((log t)) ^ 2)) + ((-2) * (log t))) + (2 * (hpl [one] t))) + (2 * a))
  + (17 * t)) + (24 * (t) ^ 2)) + (((-6) * a) * t)) + (((-2) * a) * (t) ^ 2)) + ((2 * (hpl [one]
  t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) + ((7 * ((log t)) ^ 2) * (t) ^ 2)) + ((26 * (log
  t)) * t)) + ((33 * (log t)) * (t) ^ 2))) + (((((-4) * (hpl [negOne] t)) * t) * ((-1) + t)) *
  ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^ 2)) + (7 * (t) ^
  2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2)) + ((2 * (hpl [one]
  t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^ 2)) + ((13 * t) *
  ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) + ((((-6) * (log t)) * a)
  * t))) + (((((-2) * (hpl [zero, one] t)) * t) * (1 + t)) * ((-1) + t)) + (((((8 * (hpl [zero,
  zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) * ((2 + t) + ((log t) * t))) + (((((2 * (hpl
  [zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) * (((27 + ((-2) * a)) + (8 * (log t))) + ((4 *
  (log t)) * t)))

private theorem hasDerivAt_lowPrimPart3 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (((-8) * (hpl [negOne, one] t)) * (log t)) + (((4 * (hpl [negOne, negOne]
    t)) * (t)⁻¹) * ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^
    2)) + (7 * (t) ^ 2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2))
    + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^
    2)) + ((13 * t) * ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) +
    ((((-6) * (log t)) * a) * t))) + (2 * (hpl [zero, zero, one] t)) + (((-2) * (hpl [zero, zero,
    negOne] t)) * (((27 + ((-2) * a)) + (8 * (log t))) + ((4 * (log t)) * t))))
      (lowPrimNum3 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have dm1 := hasDerivAt_hpl_cons negOne [one] ht
  have dmm := hasDerivAt_hpl_cons negOne [negOne] ht
  have d001 := hasDerivAt_hpl_cons zero [zero, one] ht
  have d00m := hasDerivAt_hpl_cons zero [zero, negOne] ht
  have h0 :=
    (((hasDerivAt_const t ((-8) : ℝ)).mul dm1).mul dL)
  have h1 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul dmm).mul dR).mul ((((((((((((((((hasDerivAt_const t ((-7)
    : ℝ)).add ((hasDerivAt_const t ((-2) : ℝ)).mul d1)).add ((hasDerivAt_const t ((-2) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const t (3 : ℝ)).mul (dL.pow 2))).add
    ((hasDerivAt_const t (7 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (8 : ℝ)).mul dL)).add
    ((hasDerivAt_const t (b : ℝ)).mul dt)).add (((hasDerivAt_const t ((-5) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add (((hasDerivAt_const t ((-2) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add (((hasDerivAt_const t (2 : ℝ)).mul d1).mul
    (dt.pow 2))).add (((hasDerivAt_const t (2 : ℝ)).mul dt).mul (dL.pow 3))).add
    (((hasDerivAt_const t (7 : ℝ)).mul (dL.pow 2)).mul (dt.pow 2))).add (((hasDerivAt_const t (13
    : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t (19 : ℝ)).mul dL).mul dt)).add
    (((hasDerivAt_const t (19 : ℝ)).mul dL).mul (dt.pow 2))).add ((((hasDerivAt_const t ((-6) :
    ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)))
  have h2 :=
    ((hasDerivAt_const t (2 : ℝ)).mul d001)
  have h3 :=
    (((hasDerivAt_const t ((-2) : ℝ)).mul d00m).mul ((((hasDerivAt_const t (27 : ℝ)).add
    ((hasDerivAt_const t ((-2) : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const t
    (8 : ℝ)).mul dL)).add (((hasDerivAt_const t (4 : ℝ)).mul dL).mul dt)))
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  simp only [kernel_zero, kernel_one, kernel_negOne, hpl_nil, mul_one, Pi.mul_apply,
    Pi.pow_apply, Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero]
  unfold lowPrimNum3
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum4 (a _b t : ℝ) : ℝ :=
  ((((((-4) * (hpl [zero, one, one] t)) * (t) ^ 2) * (1 + (log t))) * (1 + t)) * ((-1) + t)) +
  ((((((-2) * (log t)) * ((hpl [one] t)) ^ 2) * (t) ^ 2) * (1 + t)) * ((-1) + t)) + (((((-4) *
  (hpl [zero, one, negOne] t)) * (1 + t)) * ((-1) + t)) * (((-2) + (3 * (t) ^ 2)) + ((log t) * (t)
  ^ 2))) + ((((((-4) * (hpl [negOne] t)) * (hpl [one] t)) * (1 + t)) * ((-1) + t)) * (((2 + (2 *
  (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((((-8) * (hpl [negOne, one] t)) * t) * (1 + t))
  * ((-1) + t)) + (((((-4) * (hpl [zero, negOne, one] t)) * (1 + t)) * ((-1) + t)) * (((-2) + (3 *
  (t) ^ 2)) + ((log t) * (t) ^ 2))) + ((((4 * (hpl [zero, negOne, negOne] t)) * (1 + t)) * ((-1) +
  t)) * (((((-11) + ((-4) * (log t))) + (6 * t)) + (30 * (t) ^ 2)) + ((15 * (log t)) * (t) ^ 2)))
  + ((((4 * (hpl [negOne, negOne] t)) * (1 + t)) * ((-1) + t)) * ((((((15 + (4 * (log t))) + (15 *
  (t) ^ 2)) + (26 * t)) + (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^ 2)))
  + (((((-4) * (hpl [negOne, zero, one] t)) * (1 + t)) * ((-1) + t)) * ((((-2) + (2 * (t) ^ 2)) +
  (3 * t)) + (((-1) * (log t)) * t))) + (((((-2) * (hpl [zero, one] t)) * t) * ((-1) + t)) * ((((4
  + (4 * (t) ^ 2)) + (((-1) * t) * ((log t)) ^ 2)) + (((-2) * a) * t)) + ((6 * (log t)) * t))) +
  ((((2 * (hpl [negOne, zero, negOne] t)) * (1 + t)) * ((-1) + t)) * ((((((-11) + ((-4) * (log
  t))) + (22 * t)) + (27 * (t) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) + ((18 * (log t)) * t))) +
  ((((2 * (hpl [zero, negOne] t)) * t) * ((-1) + t)) * (((((((15 + (4 * (log t))) + (6 * t)) + (15
  * (t) ^ 2)) + (((-6) * a) * t)) + ((9 * t) * ((log t)) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) +
  ((22 * (log t)) * t)))

private theorem hasDerivAt_lowPrimPart4 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (((4 * (hpl [zero, one, one] t)) * (log t)) * t) + (((4 * (hpl [zero,
    one, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((4 *
    (hpl [zero, negOne, one] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (5 * t)) + ((log t) * (t) ^
    2))) + ((((-4) * (hpl [zero, negOne, negOne] t)) * (t)⁻¹) * ((((((15 + (4 * (log t))) + (15 *
    (t) ^ 2)) + (26 * t)) + (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^
    2))) + (((2 * (hpl [negOne, zero, one] t)) * (t)⁻¹) * ((((4 + (4 * (t) ^ 2)) + (((-1) * t) *
    ((log t)) ^ 2)) + (((-2) * a) * t)) + ((6 * (log t)) * t))) + ((((-2) * (hpl [negOne, zero,
    negOne] t)) * (t)⁻¹) * (((((((15 + (4 * (log t))) + (6 * t)) + (15 * (t) ^ 2)) + (((-6) * a) *
    t)) + ((9 * t) * ((log t)) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) + ((22 * (log t)) * t))))
      (lowPrimNum4 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d011 := hasDerivAt_hpl_cons zero [one, one] ht
  have d01m := hasDerivAt_hpl_cons zero [one, negOne] ht
  have d0m1 := hasDerivAt_hpl_cons zero [negOne, one] ht
  have d0mm := hasDerivAt_hpl_cons zero [negOne, negOne] ht
  have dm01 := hasDerivAt_hpl_cons negOne [zero, one] ht
  have dm0m := hasDerivAt_hpl_cons negOne [zero, negOne] ht
  have h0 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul d011).mul dL).mul dt)
  have h1 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul d01m).mul dR).mul ((((hasDerivAt_const t (2 : ℝ)).add
    ((hasDerivAt_const t (2 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (3 : ℝ)).mul dt)).add
    (dL.mul (dt.pow 2))))
  have h2 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul d0m1).mul dR).mul ((((hasDerivAt_const t (2 : ℝ)).add
    ((hasDerivAt_const t (2 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (5 : ℝ)).mul dt)).add
    (dL.mul (dt.pow 2))))
  have h3 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d0mm).mul dR).mul (((((((hasDerivAt_const t (15 :
    ℝ)).add ((hasDerivAt_const t (4 : ℝ)).mul dL)).add ((hasDerivAt_const t (15 : ℝ)).mul (dt.pow
    2))).add ((hasDerivAt_const t (26 : ℝ)).mul dt)).add (((hasDerivAt_const t ((-2) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add (((hasDerivAt_const t (6 : ℝ)).mul dL).mul dt)).add
    (((hasDerivAt_const t (15 : ℝ)).mul dL).mul (dt.pow 2))))
  have h4 :=
    ((((hasDerivAt_const t (2 : ℝ)).mul dm01).mul dR).mul (((((hasDerivAt_const t (4 : ℝ)).add
    ((hasDerivAt_const t (4 : ℝ)).mul (dt.pow 2))).add (((hasDerivAt_const t ((-1) : ℝ)).mul
    dt).mul (dL.pow 2))).add (((hasDerivAt_const t ((-2) : ℝ)).mul (hasDerivAt_const t (a :
    ℝ))).mul dt)).add (((hasDerivAt_const t (6 : ℝ)).mul dL).mul dt)))
  have h5 :=
    ((((hasDerivAt_const t ((-2) : ℝ)).mul dm0m).mul dR).mul ((((((((hasDerivAt_const t (15 :
    ℝ)).add ((hasDerivAt_const t (4 : ℝ)).mul dL)).add ((hasDerivAt_const t (6 : ℝ)).mul dt)).add
    ((hasDerivAt_const t (15 : ℝ)).mul (dt.pow 2))).add (((hasDerivAt_const t ((-6) : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add (((hasDerivAt_const t (9 : ℝ)).mul dt).mul (dL.pow
    2))).add (((hasDerivAt_const t (12 : ℝ)).mul dL).mul (dt.pow 2))).add (((hasDerivAt_const t
    (22 : ℝ)).mul dL).mul dt)))
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [i2P2Ul_low_lead_11 ht, i2P2Ul_low_lead_1m ht, kernel_zero, kernel_negOne, mul_one,
    Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add,
    add_zero]
  unfold lowPrimNum4
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum5 (a _b t : ℝ) : ℝ :=
  ((((4 * (hpl [negOne, negOne, negOne] t)) * (1 + t)) * ((-1) + t)) * (((((21 + ((-12) * (log
  t))) + (21 * (t) ^ 2)) + (40 * t)) + ((12 * (log t)) * (t) ^ 2)) + ((40 * (log t)) * t))) +
  ((((4 * (hpl [negOne, negOne] t)) * t) * ((-1) + t)) * (((((((-9) + (9 * (t) ^ 2)) + (12 * (log
  t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) * ((log t)) ^ 2)) + ((40 *
  (log t)) * t))) + (((((-16) * (hpl [zero, zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) +
  ((((4 * (hpl [zero, zero, one, negOne] t)) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + ((((2 *
  (hpl [zero, one, negOne] t)) * (1 + t)) * ((-1) + t)) * (((-1) + (t) ^ 2) + ((-6) * t))) + ((((4
  * (hpl [zero, zero, negOne, one] t)) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + ((((2 * (hpl
  [zero, negOne, one] t)) * (1 + t)) * ((-1) + t)) * (((-1) + (t) ^ 2) + ((-6) * t))) + (((((-8) *
  (hpl [zero, zero, negOne, negOne] t)) * (1 + t)) * ((-1) + t)) * ((1 + ((-4) * t)) + (5 * (t) ^
  2))) + (((((-8) * (hpl [zero, negOne, negOne] t)) * (1 + t)) * ((-1) + t)) * ((((-1) + ((-8) *
  t)) + (5 * (t) ^ 2)) + (((-4) * (log t)) * t))) + ((((2 * (hpl [zero, one, zero, negOne] t)) *
  (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + ((((2 * (hpl [zero, negOne] t)) * (hpl [one] t)) * ((1
  + t)) ^ 2) * (((-1) + t)) ^ 2)

private theorem hasDerivAt_lowPrimPart5 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((-4) * (hpl [negOne, negOne, negOne] t)) * (t)⁻¹) * (((((((-9) + (9 *
    (t) ^ 2)) + (12 * (log t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) *
    ((log t)) ^ 2)) + ((40 * (log t)) * t))) + (16 * (hpl [zero, zero, zero, negOne] t)) + ((((-4)
    * (hpl [zero, zero, one, negOne] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + ((((-4) *
    (hpl [zero, zero, negOne, one] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + (((8 * (hpl
    [zero, zero, negOne, negOne] t)) * (t)⁻¹) * ((((-1) + ((-8) * t)) + (5 * (t) ^ 2)) + (((-4) *
    (log t)) * t))) + (((((-2) * (hpl [zero, one, zero, negOne] t)) * (t)⁻¹) * (1 + t)) * ((-1) +
    t)))
      (lowPrimNum5 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have dmmm := hasDerivAt_hpl_cons negOne [negOne, negOne] ht
  have d000m := hasDerivAt_hpl_cons zero [zero, zero, negOne] ht
  have d001m := hasDerivAt_hpl_cons zero [zero, one, negOne] ht
  have d00m1 := hasDerivAt_hpl_cons zero [zero, negOne, one] ht
  have d00mm := hasDerivAt_hpl_cons zero [zero, negOne, negOne] ht
  have d010m := hasDerivAt_hpl_cons zero [one, zero, negOne] ht
  have h0 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul dmmm).mul dR).mul (((((((hasDerivAt_const t ((-9) :
    ℝ)).add ((hasDerivAt_const t (9 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (12 : ℝ)).mul
    dL)).add (((hasDerivAt_const t ((-8) : ℝ)).mul (hasDerivAt_const t (a : ℝ))).mul dt)).add
    (((hasDerivAt_const t (12 : ℝ)).mul dL).mul (dt.pow 2))).add (((hasDerivAt_const t (20 :
    ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t (40 : ℝ)).mul dL).mul dt)))
  have h1 :=
    ((hasDerivAt_const t (16 : ℝ)).mul d000m)
  have h2 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d001m).mul dR).mul (((hasDerivAt_const t ((-1) :
    ℝ)).add (dt.pow 2)).add ((hasDerivAt_const t ((-3) : ℝ)).mul dt)))
  have h3 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d00m1).mul dR).mul (((hasDerivAt_const t ((-1) :
    ℝ)).add (dt.pow 2)).add ((hasDerivAt_const t ((-3) : ℝ)).mul dt)))
  have h4 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul d00mm).mul dR).mul ((((hasDerivAt_const t ((-1) : ℝ)).add
    ((hasDerivAt_const t ((-8) : ℝ)).mul dt)).add ((hasDerivAt_const t (5 : ℝ)).mul (dt.pow
    2))).add (((hasDerivAt_const t ((-4) : ℝ)).mul dL).mul dt)))
  have h5 :=
    (((((hasDerivAt_const t ((-2) : ℝ)).mul d010m).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    dt)).mul ((hasDerivAt_const t ((-1) : ℝ)).add dt))
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [i2P2Ul_low_lead_10m ht, kernel_zero, kernel_negOne, mul_one, Pi.mul_apply,
    Pi.pow_apply, Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero]
  unfold lowPrimNum5
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum6 (_a _b t : ℝ) : ℝ :=
  (((4 * (hpl [zero, one, one, negOne] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2) + (((((2 * (hpl
  [negOne] t)) * ((hpl [one] t)) ^ 2) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((4 * (hpl
  [zero, one, negOne, one] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2) + (((8 * (hpl [zero, one,
  negOne, negOne] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2) + (((((8 * (hpl [negOne, negOne] t)) *
  (hpl [one] t)) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((((-8) * (hpl [negOne, one, negOne]
  t)) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((((-8) * (hpl [negOne, negOne, one] t)) * (1 +
  t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((2 * (hpl [zero, negOne, zero, one] t)) * (((-1) + t)) ^
  3) * (1 + t)) + ((((2 * (hpl [negOne, zero, one] t)) * (1 + t)) * ((-1) + t)) * (((-1) + (t) ^
  2) + (((-2) * (log t)) * t))) + (((((-4) * (hpl [zero, negOne, zero, negOne] t)) * (1 + t)) *
  ((-1) + t)) * ((1 + (5 * t)) + (5 * (t) ^ 2))) + (((((-4) * (hpl [negOne, zero, negOne] t)) * (1
  + t)) * ((-1) + t)) * (((-1) + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + (((4 * (hpl [zero,
  negOne, one, one] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2)

private theorem hasDerivAt_lowPrimPart6 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((-4) * (hpl [zero, one, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) +
    ((((-4) * (hpl [zero, one, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl [zero,
    one, negOne, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-2) * (hpl [zero, negOne, zero, one]
    t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-2) * (log t)) * t))) + (((4 * (hpl [zero, negOne, zero,
    negOne] t)) * (t)⁻¹) * (((-1) + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + ((((-4) * (hpl [zero,
    negOne, one, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)))
      (lowPrimNum6 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d011m := hasDerivAt_hpl_cons zero [one, one, negOne] ht
  have d01m1 := hasDerivAt_hpl_cons zero [one, negOne, one] ht
  have d01mm := hasDerivAt_hpl_cons zero [one, negOne, negOne] ht
  have d0m01 := hasDerivAt_hpl_cons zero [negOne, zero, one] ht
  have d0m0m := hasDerivAt_hpl_cons zero [negOne, zero, negOne] ht
  have d0m11 := hasDerivAt_hpl_cons zero [negOne, one, one] ht
  have h0 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d011m).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  have h1 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d01m1).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  have h2 :=
    ((((hasDerivAt_const t ((-8) : ℝ)).mul d01mm).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  have h3 :=
    ((((hasDerivAt_const t ((-2) : ℝ)).mul d0m01).mul dR).mul (((hasDerivAt_const t ((-1) :
    ℝ)).add (dt.pow 2)).add (((hasDerivAt_const t ((-2) : ℝ)).mul dL).mul dt)))
  have h4 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul d0m0m).mul dR).mul (((hasDerivAt_const t ((-1) : ℝ)).add
    ((hasDerivAt_const t (5 : ℝ)).mul (dt.pow 2))).add (((hasDerivAt_const t (5 : ℝ)).mul dL).mul
    dt)))
  have h5 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul d0m11).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [i2P2Ul_low_lead_11m ht, i2P2Ul_low_lead_1m1 ht, i2P2Ul_low_lead_1mm ht,
    kernel_zero, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.inv_apply, zero_mul,
    zero_add, one_mul]
  unfold lowPrimNum6
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum7 (_a _b t : ℝ) : ℝ :=
  (((8 * (hpl [zero, negOne, one, negOne] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2) + ((((8 * (hpl
  [negOne, one, negOne] t)) * (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((8 * (hpl [zero, negOne,
  negOne, one] t)) * ((1 + t)) ^ 2) * (((-1) + t)) ^ 2) + ((((8 * (hpl [negOne, negOne, one] t)) *
  (1 + t)) * (1 + (t) ^ 2)) * ((-1) + t)) + (((((-4) * (hpl [zero, negOne, negOne, negOne] t)) *
  (1 + t)) * ((-1) + t)) * (((-21) + (16 * t)) + (21 * (t) ^ 2))) + (((((-4) * (hpl [negOne,
  negOne, negOne] t)) * (1 + t)) * ((-1) + t)) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 * (log
  t)) * t))) + (((((-8) * (hpl [negOne, zero, zero, negOne] t)) * (1 + t)) * ((-1) + t)) * (((-1)
  + (t) ^ 2) + (2 * t))) + (((((-8) * (hpl [zero, zero, negOne] t)) * t) * ((-1) + t)) * ((1 + (t)
  ^ 2) + ((2 * (log t)) * t))) + ((((4 * (hpl [negOne, zero, one, one] t)) * (1 + t)) * ((-1) +
  t)) * (((-1) + (t) ^ 2) + (2 * t))) + ((((4 * (hpl [zero, one, one] t)) * t) * ((-1) + t)) * ((1
  + (t) ^ 2) + ((2 * (log t)) * t))) + ((((4 * (hpl [negOne, zero, one, negOne] t)) * (1 + t)) *
  ((-1) + t)) * (((-1) + (t) ^ 2) + (2 * t))) + ((((4 * (hpl [zero, one, negOne] t)) * t) * ((-1)
  + t)) * (((1 + (t) ^ 2) + (6 * t)) + ((2 * (log t)) * t)))

private theorem hasDerivAt_lowPrimPart7 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((-8) * (hpl [zero, negOne, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2))
    + ((((-8) * (hpl [zero, negOne, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + (((4 * (hpl
    [zero, negOne, negOne, negOne] t)) * (t)⁻¹) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 *
    (log t)) * t))) + (((8 * (hpl [negOne, zero, zero, negOne] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2
    * (log t)) * t))) + ((((-4) * (hpl [negOne, zero, one, one] t)) * (t)⁻¹) * ((1 + (t) ^ 2) +
    ((2 * (log t)) * t))) + ((((-4) * (hpl [negOne, zero, one, negOne] t)) * (t)⁻¹) * (((1 + (t) ^
    2) + (6 * t)) + ((2 * (log t)) * t))))
      (lowPrimNum7 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d0m1m := hasDerivAt_hpl_cons zero [negOne, one, negOne] ht
  have d0mm1 := hasDerivAt_hpl_cons zero [negOne, negOne, one] ht
  have d0mmm := hasDerivAt_hpl_cons zero [negOne, negOne, negOne] ht
  have dm00m := hasDerivAt_hpl_cons negOne [zero, zero, negOne] ht
  have dm011 := hasDerivAt_hpl_cons negOne [zero, one, one] ht
  have dm01m := hasDerivAt_hpl_cons negOne [zero, one, negOne] ht
  have h0 :=
    ((((hasDerivAt_const t ((-8) : ℝ)).mul d0m1m).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  have h1 :=
    ((((hasDerivAt_const t ((-8) : ℝ)).mul d0mm1).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)))
  have h2 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul d0mmm).mul dR).mul ((((hasDerivAt_const t (21 : ℝ)).add
    ((hasDerivAt_const t (21 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (40 : ℝ)).mul
    dt)).add (((hasDerivAt_const t (16 : ℝ)).mul dL).mul dt)))
  have h3 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul dm00m).mul dR).mul (((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)).add (((hasDerivAt_const t (2 : ℝ)).mul dL).mul dt)))
  have h4 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul dm011).mul dR).mul (((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)).add (((hasDerivAt_const t (2 : ℝ)).mul dL).mul dt)))
  have h5 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul dm01m).mul dR).mul ((((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)).add ((hasDerivAt_const t (6 : ℝ)).mul dt)).add (((hasDerivAt_const t (2 : ℝ)).mul
    dL).mul dt)))
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, kernel_negOne, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
    Pi.inv_apply, zero_mul, zero_add]
  unfold lowPrimNum7
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum8 (_a _b t : ℝ) : ℝ :=
  ((((4 * (hpl [negOne, zero, negOne, one] t)) * (1 + t)) * ((-1) + t)) * (((-1) + (t) ^ 2) + (2 *
  t))) + ((((4 * (hpl [zero, negOne, one] t)) * t) * ((-1) + t)) * (((1 + (t) ^ 2) + (6 * t)) +
  ((2 * (log t)) * t))) + (((((-4) * (hpl [negOne, zero, negOne, negOne] t)) * (1 + t)) * ((-1) +
  t)) * (((-11) + (11 * (t) ^ 2)) + (38 * t))) + (((((-4) * (hpl [zero, negOne, negOne] t)) * t) *
  ((-1) + t)) * (((11 + (11 * (t) ^ 2)) + (44 * t)) + ((38 * (log t)) * t))) + (((24 * (hpl
  [negOne, zero, one] t)) * (t) ^ 2) * ((-1) + t)) + (((((-16) * (hpl [negOne, negOne, zero,
  negOne] t)) * (1 + t)) * ((-1) + t)) * (((-1) + (t) ^ 2) + (4 * t))) + (((((-8) * (hpl [negOne,
  zero, negOne] t)) * t) * ((-1) + t)) * (((2 + (2 * (t) ^ 2)) + (11 * t)) + ((8 * (log t)) * t)))
  + (((((-192) * (hpl [negOne, negOne, negOne, negOne] t)) * t) * (1 + t)) * ((-1) + t)) +
  (((((-192) * (hpl [negOne, negOne, negOne] t)) * (log t)) * (t) ^ 2) * ((-1) + t)) + (((((-8) *
  (hpl [zero, zero, one, negOne] t)) * t) * (1 + t)) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart8 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((-4) * (hpl [negOne, zero, negOne, one] t)) * (t)⁻¹) * (((1 + (t) ^ 2)
    + (6 * t)) + ((2 * (log t)) * t))) + (((4 * (hpl [negOne, zero, negOne, negOne] t)) * (t)⁻¹) *
    (((11 + (11 * (t) ^ 2)) + (44 * t)) + ((38 * (log t)) * t))) + ((-24) * (hpl [negOne, negOne,
    zero, one] t)) + (((8 * (hpl [negOne, negOne, zero, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^
    2)) + (11 * t)) + ((8 * (log t)) * t))) + ((192 * (hpl [negOne, negOne, negOne, negOne] t)) *
    (log t)) + (8 * (hpl [zero, zero, zero, one, negOne] t)))
      (lowPrimNum8 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have dm0m1 := hasDerivAt_hpl_cons negOne [zero, negOne, one] ht
  have dm0mm := hasDerivAt_hpl_cons negOne [zero, negOne, negOne] ht
  have dmm01 := hasDerivAt_hpl_cons negOne [negOne, zero, one] ht
  have dmm0m := hasDerivAt_hpl_cons negOne [negOne, zero, negOne] ht
  have dmmmm := hasDerivAt_hpl_cons negOne [negOne, negOne, negOne] ht
  have d0001m := hasDerivAt_hpl_cons zero [zero, zero, one, negOne] ht
  have h0 :=
    ((((hasDerivAt_const t ((-4) : ℝ)).mul dm0m1).mul dR).mul ((((hasDerivAt_const t (1 : ℝ)).add
    (dt.pow 2)).add ((hasDerivAt_const t (6 : ℝ)).mul dt)).add (((hasDerivAt_const t (2 : ℝ)).mul
    dL).mul dt)))
  have h1 :=
    ((((hasDerivAt_const t (4 : ℝ)).mul dm0mm).mul dR).mul ((((hasDerivAt_const t (11 : ℝ)).add
    ((hasDerivAt_const t (11 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (44 : ℝ)).mul
    dt)).add (((hasDerivAt_const t (38 : ℝ)).mul dL).mul dt)))
  have h2 :=
    ((hasDerivAt_const t ((-24) : ℝ)).mul dmm01)
  have h3 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul dmm0m).mul dR).mul ((((hasDerivAt_const t (2 : ℝ)).add
    ((hasDerivAt_const t (2 : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t (11 : ℝ)).mul dt)).add
    (((hasDerivAt_const t (8 : ℝ)).mul dL).mul dt)))
  have h4 :=
    (((hasDerivAt_const t (192 : ℝ)).mul dmmmm).mul dL)
  have h5 :=
    ((hasDerivAt_const t (8 : ℝ)).mul d0001m)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, kernel_negOne, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
    Pi.inv_apply, zero_mul, zero_add]
  unfold lowPrimNum8
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum9 (_a _b t : ℝ) : ℝ :=
  (((((-8) * (hpl [zero, zero, negOne, one] t)) * t) * (1 + t)) * ((-1) + t)) + (((((-16) * (hpl
  [zero, zero, negOne, negOne] t)) * t) * (1 + t)) * ((-1) + t)) + (((((-4) * (hpl [zero, one,
  zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) + ((((8 * (hpl [zero, one, one, negOne] t)) * t)
  * (1 + t)) * ((-1) + t)) + ((((8 * (hpl [zero, one, negOne, one] t)) * t) * (1 + t)) * ((-1) +
  t)) + ((((16 * (hpl [zero, one, negOne, negOne] t)) * t) * (1 + t)) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart9 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (8 * (hpl [zero, zero, zero, negOne, one] t)) + (16 * (hpl [zero, zero,
    zero, negOne, negOne] t)) + (4 * (hpl [zero, zero, one, zero, negOne] t)) + ((-8) * (hpl
    [zero, zero, one, one, negOne] t)) + ((-8) * (hpl [zero, zero, one, negOne, one] t)) + ((-16)
    * (hpl [zero, zero, one, negOne, negOne] t)))
      (lowPrimNum9 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have d000m1 := hasDerivAt_hpl_cons zero [zero, zero, negOne, one] ht
  have d000mm := hasDerivAt_hpl_cons zero [zero, zero, negOne, negOne] ht
  have d0010m := hasDerivAt_hpl_cons zero [zero, one, zero, negOne] ht
  have d0011m := hasDerivAt_hpl_cons zero [zero, one, one, negOne] ht
  have d001m1 := hasDerivAt_hpl_cons zero [zero, one, negOne, one] ht
  have d001mm := hasDerivAt_hpl_cons zero [zero, one, negOne, negOne] ht
  have h0 :=
    ((hasDerivAt_const t (8 : ℝ)).mul d000m1)
  have h1 :=
    ((hasDerivAt_const t (16 : ℝ)).mul d000mm)
  have h2 :=
    ((hasDerivAt_const t (4 : ℝ)).mul d0010m)
  have h3 :=
    ((hasDerivAt_const t ((-8) : ℝ)).mul d0011m)
  have h4 :=
    ((hasDerivAt_const t ((-8) : ℝ)).mul d001m1)
  have h5 :=
    ((hasDerivAt_const t ((-16) : ℝ)).mul d001mm)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, zero_mul, zero_add]
  unfold lowPrimNum9
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum10 (_a _b t : ℝ) : ℝ :=
  ((((28 * (hpl [zero, negOne, zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) + ((((8 * (hpl
  [zero, negOne, one, one] t)) * t) * (1 + t)) * ((-1) + t)) + ((((16 * (hpl [zero, negOne, one,
  negOne] t)) * t) * (1 + t)) * ((-1) + t)) + ((((16 * (hpl [zero, negOne, negOne, one] t)) * t) *
  (1 + t)) * ((-1) + t)) + (((((-104) * (hpl [zero, negOne, negOne, negOne] t)) * t) * (1 + t)) *
  ((-1) + t)) + ((((64 * (hpl [negOne, zero, negOne, negOne] t)) * t) * (1 + t)) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart10 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((-28) * (hpl [zero, zero, negOne, zero, negOne] t)) + ((-8) * (hpl
    [zero, zero, negOne, one, one] t)) + ((-16) * (hpl [zero, zero, negOne, one, negOne] t)) +
    ((-16) * (hpl [zero, zero, negOne, negOne, one] t)) + (104 * (hpl [zero, zero, negOne, negOne,
    negOne] t)) + ((-64) * (hpl [zero, negOne, zero, negOne, negOne] t)))
      (lowPrimNum10 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have d00m0m := hasDerivAt_hpl_cons zero [zero, negOne, zero, negOne] ht
  have d00m11 := hasDerivAt_hpl_cons zero [zero, negOne, one, one] ht
  have d00m1m := hasDerivAt_hpl_cons zero [zero, negOne, one, negOne] ht
  have d00mm1 := hasDerivAt_hpl_cons zero [zero, negOne, negOne, one] ht
  have d00mmm := hasDerivAt_hpl_cons zero [zero, negOne, negOne, negOne] ht
  have d0m0mm := hasDerivAt_hpl_cons zero [negOne, zero, negOne, negOne] ht
  have h0 :=
    ((hasDerivAt_const t ((-28) : ℝ)).mul d00m0m)
  have h1 :=
    ((hasDerivAt_const t ((-8) : ℝ)).mul d00m11)
  have h2 :=
    ((hasDerivAt_const t ((-16) : ℝ)).mul d00m1m)
  have h3 :=
    ((hasDerivAt_const t ((-16) : ℝ)).mul d00mm1)
  have h4 :=
    ((hasDerivAt_const t (104 : ℝ)).mul d00mmm)
  have h5 :=
    ((hasDerivAt_const t ((-64) : ℝ)).mul d0m0mm)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, zero_mul, zero_add]
  unfold lowPrimNum10
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum11 (_a _b t : ℝ) : ℝ :=
  ((((32 * (hpl [negOne, negOne, zero, negOne] t)) * t) * (1 + t)) * ((-1) + t)) + ((((192 * (hpl
  [negOne, negOne, negOne, negOne] t)) * t) * (1 + t)) * ((-1) + t)) + (((64 * (hpl [zero, zero,
  negOne, negOne] t)) * (t) ^ 2) * ((-1) + t)) + ((((-16) * (hpl [zero, one, one, negOne] t)) *
  (t) ^ 2) * ((-1) + t)) + ((((-16) * (hpl [zero, one, negOne, one] t)) * (t) ^ 2) * ((-1) + t)) +
  ((((-32) * (hpl [zero, one, negOne, negOne] t)) * (t) ^ 2) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart11 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((-32) * (hpl [zero, negOne, negOne, zero, negOne] t)) + ((-192) * (hpl
    [zero, negOne, negOne, negOne, negOne] t)) + ((-64) * (hpl [negOne, zero, zero, negOne,
    negOne] t)) + (16 * (hpl [negOne, zero, one, one, negOne] t)) + (16 * (hpl [negOne, zero, one,
    negOne, one] t)) + (32 * (hpl [negOne, zero, one, negOne, negOne] t)))
      (lowPrimNum11 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have d0mm0m := hasDerivAt_hpl_cons zero [negOne, negOne, zero, negOne] ht
  have d0mmmm := hasDerivAt_hpl_cons zero [negOne, negOne, negOne, negOne] ht
  have dm00mm := hasDerivAt_hpl_cons negOne [zero, zero, negOne, negOne] ht
  have dm011m := hasDerivAt_hpl_cons negOne [zero, one, one, negOne] ht
  have dm01m1 := hasDerivAt_hpl_cons negOne [zero, one, negOne, one] ht
  have dm01mm := hasDerivAt_hpl_cons negOne [zero, one, negOne, negOne] ht
  have h0 :=
    ((hasDerivAt_const t ((-32) : ℝ)).mul d0mm0m)
  have h1 :=
    ((hasDerivAt_const t ((-192) : ℝ)).mul d0mmmm)
  have h2 :=
    ((hasDerivAt_const t ((-64) : ℝ)).mul dm00mm)
  have h3 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dm011m)
  have h4 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dm01m1)
  have h5 :=
    ((hasDerivAt_const t (32 : ℝ)).mul dm01mm)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, kernel_negOne, zero_mul, zero_add]
  unfold lowPrimNum11
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum12 (_a _b t : ℝ) : ℝ :=
  (((32 * (hpl [zero, negOne, zero, negOne] t)) * (t) ^ 2) * ((-1) + t)) + ((((-16) * (hpl [zero,
  negOne, one, one] t)) * (t) ^ 2) * ((-1) + t)) + ((((-32) * (hpl [zero, negOne, one, negOne] t))
  * (t) ^ 2) * ((-1) + t)) + ((((-32) * (hpl [zero, negOne, negOne, one] t)) * (t) ^ 2) * ((-1) +
  t)) + (((336 * (hpl [zero, negOne, negOne, negOne] t)) * (t) ^ 2) * ((-1) + t)) + (((32 * (hpl
  [negOne, zero, zero, negOne] t)) * (t) ^ 2) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart12 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((-32) * (hpl [negOne, zero, negOne, zero, negOne] t)) + (16 * (hpl
    [negOne, zero, negOne, one, one] t)) + (32 * (hpl [negOne, zero, negOne, one, negOne] t)) +
    (32 * (hpl [negOne, zero, negOne, negOne, one] t)) + ((-336) * (hpl [negOne, zero, negOne,
    negOne, negOne] t)) + ((-32) * (hpl [negOne, negOne, zero, zero, negOne] t)))
      (lowPrimNum12 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dm0m0m := hasDerivAt_hpl_cons negOne [zero, negOne, zero, negOne] ht
  have dm0m11 := hasDerivAt_hpl_cons negOne [zero, negOne, one, one] ht
  have dm0m1m := hasDerivAt_hpl_cons negOne [zero, negOne, one, negOne] ht
  have dm0mm1 := hasDerivAt_hpl_cons negOne [zero, negOne, negOne, one] ht
  have dm0mmm := hasDerivAt_hpl_cons negOne [zero, negOne, negOne, negOne] ht
  have dmm00m := hasDerivAt_hpl_cons negOne [negOne, zero, zero, negOne] ht
  have h0 :=
    ((hasDerivAt_const t ((-32) : ℝ)).mul dm0m0m)
  have h1 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dm0m11)
  have h2 :=
    ((hasDerivAt_const t (32 : ℝ)).mul dm0m1m)
  have h3 :=
    ((hasDerivAt_const t (32 : ℝ)).mul dm0mm1)
  have h4 :=
    ((hasDerivAt_const t ((-336) : ℝ)).mul dm0mmm)
  have h5 :=
    ((hasDerivAt_const t ((-32) : ℝ)).mul dmm00m)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_negOne, zero_mul, zero_add]
  unfold lowPrimNum12
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowPrimNum13 (_a _b t : ℝ) : ℝ :=
  ((((-16) * (hpl [negOne, zero, one, one] t)) * (t) ^ 2) * ((-1) + t)) + ((((-16) * (hpl [negOne,
  zero, one, negOne] t)) * (t) ^ 2) * ((-1) + t)) + ((((-16) * (hpl [negOne, zero, negOne, one]
  t)) * (t) ^ 2) * ((-1) + t)) + (((176 * (hpl [negOne, zero, negOne, negOne] t)) * (t) ^ 2) *
  ((-1) + t)) + (((64 * (hpl [negOne, negOne, zero, negOne] t)) * (t) ^ 2) * ((-1) + t))

private theorem hasDerivAt_lowPrimPart13 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (16 * (hpl [negOne, negOne, zero, one, one] t)) + (16 * (hpl [negOne,
    negOne, zero, one, negOne] t)) + (16 * (hpl [negOne, negOne, zero, negOne, one] t)) + ((-176)
    * (hpl [negOne, negOne, zero, negOne, negOne] t)) + ((-64) * (hpl [negOne, negOne, negOne,
    zero, negOne] t)))
      (lowPrimNum13 a b t / (t^2*(1-t)*(1+t))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have dmm011 := hasDerivAt_hpl_cons negOne [negOne, zero, one, one] ht
  have dmm01m := hasDerivAt_hpl_cons negOne [negOne, zero, one, negOne] ht
  have dmm0m1 := hasDerivAt_hpl_cons negOne [negOne, zero, negOne, one] ht
  have dmm0mm := hasDerivAt_hpl_cons negOne [negOne, zero, negOne, negOne] ht
  have dmmm0m := hasDerivAt_hpl_cons negOne [negOne, negOne, zero, negOne] ht
  have h0 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dmm011)
  have h1 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dmm01m)
  have h2 :=
    ((hasDerivAt_const t (16 : ℝ)).mul dmm0m1)
  have h3 :=
    ((hasDerivAt_const t ((-176) : ℝ)).mul dmm0mm)
  have h4 :=
    ((hasDerivAt_const t ((-64) : ℝ)).mul dmmm0m)
  refine ((((h0.add h1).add h2).add h3).add h4).congr_deriv ?_
  simp only [kernel_negOne, zero_mul, zero_add]
  unfold lowPrimNum13
  field_simp [ht0, ht1, htp]
  ring

private noncomputable def lowKernelMinus (a b t : ℝ) : ℝ :=
  (((-4) * (hpl [negOne, negOne] t)) * ((((-2) * a) + (3 * ((log t)) ^ 2)) + (6 * (log t)))) + ((4
  * (hpl [zero, negOne, negOne] t)) * (9 + (4 * (log t)))) + ((2 * (hpl [negOne, zero, negOne] t))
  * (9 + (4 * (log t)))) + (((-1) * (hpl [zero, negOne] t)) * a) + ((-6) * (hpl [zero, one,
  negOne] t)) + ((-6) * (hpl [zero, negOne, one] t)) + ((hpl [negOne] t) * ((b + ((-3) * a)) +
  (((-2) * (log t)) * a))) + (4 * (hpl [zero, negOne, zero, negOne] t)) + (8 * (hpl [zero, zero,
  negOne, negOne] t)) + ((-8) * (hpl [negOne, zero, zero, negOne] t)) + ((-84) * (hpl [zero,
  negOne, negOne, negOne] t)) + ((-44) * (hpl [negOne, zero, negOne, negOne] t)) + ((-6) * (hpl
  [negOne, zero, one] t)) + ((-4) * (hpl [zero, zero, one, negOne] t)) + ((-2) * (hpl [zero, one,
  zero, negOne] t)) + ((-4) * (hpl [zero, zero, negOne, one] t)) + ((-2) * (hpl [zero, negOne,
  zero, one] t)) + (4 * (hpl [zero, one, one, negOne] t)) + (4 * (hpl [zero, one, negOne, one] t))
  + (4 * (hpl [zero, negOne, one, one] t)) + (4 * (hpl [negOne, zero, one, one] t)) + (8 * (hpl
  [zero, one, negOne, negOne] t)) + (8 * (hpl [zero, negOne, one, negOne] t)) + (4 * (hpl [negOne,
  zero, one, negOne] t)) + (8 * (hpl [zero, negOne, negOne, one] t)) + (4 * (hpl [negOne, zero,
  negOne, one] t)) + ((-16) * (hpl [negOne, negOne, zero, negOne] t)) + ((48 * (hpl [negOne,
  negOne, negOne] t)) * (log t))

private noncomputable def lowKernelZero (a b t : ℝ) : ℝ :=
  ((((-1) * b) + (4 * a)) + ((2 * (log t)) * a)) + (((-16) * (hpl [negOne, negOne] t)) * (log t))
  + (28 * (hpl [zero, negOne, negOne] t)) + (8 * (hpl [negOne, zero, negOne] t)) + (((-12) * (hpl
  [zero, negOne] t)) * (2 + (log t))) + (8 * (hpl [zero, zero, negOne] t)) + ((-4) * (hpl [zero,
  one, one] t)) + ((-4) * (hpl [zero, one, negOne] t)) + ((-4) * (hpl [zero, negOne, one] t)) + (8
  * (hpl [zero, one] t)) + ((2 * (hpl [negOne] t)) * ((((-2) * a) + (3 * ((log t)) ^ 2)) + (8 *
  (log t))))

private noncomputable def lowKernelPlus (a b t : ℝ) : ℝ :=
  ((1 / 2) * (((((-2) * (a) ^ 2) + (((-2) * (log t)) * b)) + ((3 * a) * ((log t)) ^ 2)) + ((6 *
  (log t)) * a))) + (((-4) * (hpl [negOne, negOne] t)) * ((((-2) * a) + (6 * (log t))) + (7 *
  ((log t)) ^ 2))) + ((12 * (hpl [zero, negOne, negOne] t)) * (3 + (5 * (log t)))) + ((6 * (hpl
  [negOne, zero, negOne] t)) * (3 + (4 * (log t)))) + ((hpl [zero, negOne] t) * ((((-18) * (log
  t)) + ((-9) * ((log t)) ^ 2)) + (7 * a))) + ((8 * (hpl [zero, zero, negOne] t)) * (log t)) +
  (((-4) * (hpl [zero, one, one] t)) * (log t)) + (((-2) * (hpl [zero, one, negOne] t)) * (3 + (2
  * (log t)))) + (((-2) * (hpl [zero, negOne, one] t)) * (3 + (2 * (log t)))) + ((hpl [zero, one]
  t) * ((((-1) * ((log t)) ^ 2) + ((-2) * a)) + (6 * (log t)))) + ((hpl [negOne] t) * ((((b +
  ((-3) * a)) + (4 * ((log t)) ^ 3)) + (12 * ((log t)) ^ 2)) + (((-10) * (log t)) * a))) + ((-20)
  * (hpl [zero, negOne, zero, negOne] t)) + ((-40) * (hpl [zero, zero, negOne, negOne] t)) + ((-8)
  * (hpl [negOne, zero, zero, negOne] t)) + ((-84) * (hpl [zero, negOne, negOne, negOne] t)) +
  ((-44) * (hpl [negOne, zero, negOne, negOne] t)) + ((-6) * (hpl [negOne, zero, one] t)) + (4 *
  (hpl [zero, zero, one, negOne] t)) + (2 * (hpl [zero, one, zero, negOne] t)) + (4 * (hpl [zero,
  zero, negOne, one] t)) + (2 * (hpl [zero, negOne, zero, one] t)) + (4 * (hpl [zero, one, one,
  negOne] t)) + (4 * (hpl [zero, one, negOne, one] t)) + (4 * (hpl [zero, negOne, one, one] t)) +
  (4 * (hpl [negOne, zero, one, one] t)) + (8 * (hpl [zero, one, negOne, negOne] t)) + (8 * (hpl
  [zero, negOne, one, negOne] t)) + (4 * (hpl [negOne, zero, one, negOne] t)) + (8 * (hpl [zero,
  negOne, negOne, one] t)) + (4 * (hpl [negOne, zero, negOne, one] t)) + ((-16) * (hpl [negOne,
  negOne, zero, negOne] t)) + ((48 * (hpl [negOne, negOne, negOne] t)) * (log t))

private theorem lowPrimNumerator_eq (a b t : ℝ) :
    lowPrimNum0 a b t + lowPrimNum1 a b t + lowPrimNum2 a b t + lowPrimNum3 a b t + lowPrimNum4 a
    b t + lowPrimNum5 a b t + lowPrimNum6 a b t + lowPrimNum7 a b t + lowPrimNum8 a b t +
    lowPrimNum9 a b t + lowPrimNum10 a b t + lowPrimNum11 a b t + lowPrimNum12 a b t +
    lowPrimNum13 a b t =
      (1-t)^2 * (lowKernelMinus a b t + t*lowKernelZero a b t +
        t^2*lowKernelPlus a b t) := by
  unfold lowPrimNum0 lowPrimNum1 lowPrimNum2 lowPrimNum3 lowPrimNum4 lowPrimNum5 lowPrimNum6
    lowPrimNum7 lowPrimNum8 lowPrimNum9 lowPrimNum10 lowPrimNum11 lowPrimNum12 lowPrimNum13
    lowKernelMinus lowKernelZero lowKernelPlus
  ring

private theorem lowPrimKernel_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_lowKernel t =
      (1-t)/(t*(1+t)) * (lowKernelMinus (π^2/6) zeta3 t * t⁻¹ +
        lowKernelZero (π^2/6) zeta3 t + t*lowKernelPlus (π^2/6) zeta3 t) := by
  rw [i2P2Ul_lowKernel_eq_norm ht]
  unfold i2P2Ul_lowKernelNorm lowKernelMinus lowKernelZero lowKernelPlus
  congr 1
  ring

private theorem lowPrimQuotient_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u v w : ℝ) :
    ((1-t)^2 * (u + t*v + t^2*w)) / (t^2*(1-t)*(1+t)) =
      (1-t)/(t*(1+t)) * (u*t⁻¹ + v + t*w) := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  field_simp [ht0, ht1, htp]

/-- Derivative of the low-branch primitive. -/
theorem hasDerivAt_i2P2Ul_lowPrim {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2Ul_lowPrim (π^2/6) zeta3) (i2P2Ul_lowKernel t) t := by
  have h0 := hasDerivAt_lowPrimPart0 (π^2/6) zeta3 ht
  have h1 := hasDerivAt_lowPrimPart1 (π^2/6) zeta3 ht
  have h2 := hasDerivAt_lowPrimPart2 (π^2/6) zeta3 ht
  have h3 := hasDerivAt_lowPrimPart3 (π^2/6) zeta3 ht
  have h4 := hasDerivAt_lowPrimPart4 (π^2/6) zeta3 ht
  have h5 := hasDerivAt_lowPrimPart5 (π^2/6) zeta3 ht
  have h6 := hasDerivAt_lowPrimPart6 (π^2/6) zeta3 ht
  have h7 := hasDerivAt_lowPrimPart7 (π^2/6) zeta3 ht
  have h8 := hasDerivAt_lowPrimPart8 (π^2/6) zeta3 ht
  have h9 := hasDerivAt_lowPrimPart9 (π^2/6) zeta3 ht
  have h10 := hasDerivAt_lowPrimPart10 (π^2/6) zeta3 ht
  have h11 := hasDerivAt_lowPrimPart11 (π^2/6) zeta3 ht
  have h12 := hasDerivAt_lowPrimPart12 (π^2/6) zeta3 ht
  have h13 := hasDerivAt_lowPrimPart13 (π^2/6) zeta3 ht
  unfold i2P2Ul_lowPrim
  refine
    (((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add
    h10).add h11).add h12).add h13).congr_deriv ?_
  simp only [← add_div]
  rw [lowPrimNumerator_eq, lowPrimQuotient_eq ht, lowPrimKernel_eq ht]

end QED.ThreeLoopD
