/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighKernel

/-!
# Primitive of the high-branch mixed moment

The rational coefficients are integrated by parts, and each
simple-pole term prefixes its kernel letter. Leading ones and
trailing zeros are collected into ordinary logarithms.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Antiderivative with the weight-two and weight-three constants as parameters. -/
@[expose] noncomputable def i2P2Ul_highPrim (a b t : ℝ) : ℝ :=
  (((-1 / 12) * ((((((((((((((((((((((((-144) * t) + ((-8) * (log t) ^ 3)) + (36 * (log t) ^ 2)) +
  (108 * log t)) + (((-96) * b) * t)) + (((-48) * log t) * hpl [one] t)) + (((-48) * hpl [one] t)
  * (log t) ^ 2)) + (((-34) * t) * (log t) ^ 3)) + (((-24) * (log t) ^ 3) * (hpl [one] t) ^ 2)) +
  (((-10) * hpl [one] t) * (log t) ^ 4)) + ((5 * t) * (log t) ^ 4)) + ((36 * log t) * t)) + ((48 *
  log t) * a)) + ((60 * hpl [one] t) * (log t) ^ 3)) + ((66 * t) * (log t) ^ 2)) + ((96 * a) * t))
  + ((((-96) * log t) * b) * t)) + ((((-48) * log t) * a) * t)) + ((((-24) * a) * t) * (log t) ^
  2)) + (((48 * log t) * hpl [one] t) * t)) + (((48 * hpl [one] t) * a) * (log t) ^ 2)) + (((48 *
  hpl [one] t) * t) * (log t) ^ 2)) + (((192 * log t) * hpl [one] t) * b))))
  + (((((1 / 6) * hpl [negOne] t) * (t)⁻¹) * (((((((((((((((((((54 + ((-54) * (t) ^ 2)) + ((-4) *
  (log t) ^ 3)) + (9 * (log t) ^ 2)) + (24 * a)) + (36 * log t)) + (48 * b)) + (((-48) * b) * (t)
  ^ 2)) + (((-21) * (log t) ^ 2) * (t) ^ 2)) + (((-12) * t) * (log t) ^ 2)) + ((4 * (log t) ^ 3) *
  (t) ^ 2)) + ((24 * log t) * hpl [one] t)) + ((24 * log t) * a)) + ((24 * a) * (t) ^ 2)) + ((48 *
  a) * t)) + ((60 * log t) * (t) ^ 2)) + ((96 * log t) * t)) + ((((-48) * log t) * hpl [one] t) *
  t)) + ((((-24) * log t) * a) * (t) ^ 2)) + (((24 * log t) * hpl [one] t) * (t) ^ 2))))
  + ((((1 / 3) * hpl [zero, one] t) * ((((((((((-12) + ((-36) * log t)) + ((-4) * (log t) ^ 3)) +
  (12 * t)) + (45 * (log t) ^ 2)) + (48 * b)) + (((-36) * hpl [one] t) * (log t) ^ 2)) + ((12 * t)
  * (log t) ^ 2)) + ((24 * log t) * a)) + ((24 * log t) * t))) + ((((1 / 6) * hpl [zero, negOne]
  t) * (t)⁻¹) * (((((((((((18 + ((-108) * t)) + (6 * (t) ^ 2)) + (9 * (log t) ^ 2)) + (18 * log
  t)) + (((-96) * b) * t)) + (((-30) * t) * (log t) ^ 2)) + (((-12) * log t) * t)) + (((-6) * log
  t) * (t) ^ 2)) + ((3 * (log t) ^ 2) * (t) ^ 2)) + ((8 * t) * (log t) ^ 3)) + ((((-48) * log t) *
  a) * t))))
  + (((16 * hpl [negOne, one] t) * log t) + (((((-1) * hpl [negOne, negOne] t) * (t)⁻¹) * (1 + t))
  * ((((((-2) + ((-1) * (log t) ^ 2)) + ((-2) * log t)) + (2 * t)) + (t * (log t) ^ 2)) + (((-2) *
  log t) * t))) + (((-2) * hpl [zero, zero, one] t) * (((((((-8) + ((-1) * (log t) ^ 2)) + (4 *
  a)) + (4 * t)) + (15 * log t)) + (((-8) * log t) * hpl [one] t)) + ((4 * log t) * t))) + (hpl
  [zero, zero, negOne] t * (((2 + ((-5) * (log t) ^ 2)) + (8 * a)) + (10 * log t))))
  + (((12 * hpl [zero, one, one] t) * (log t) ^ 2) + (((((-4) * hpl [zero, one, negOne] t) *
  (t)⁻¹) * ((-1) + t)) * ((((-1) + log t) + t) + (log t * t))) + (((((-4) * hpl [zero, negOne,
  one] t) * (t)⁻¹) * (1 + t)) * (((1 + t) + ((-1) * log t)) + (log t * t))) + (((-2) * hpl [zero,
  negOne, negOne] t) * (2 + (log t) ^ 2)) + (((((-4) * hpl [negOne, zero, one] t) * (t)⁻¹) * (1 +
  t)) * (((1 + t) + ((-1) * log t)) + (log t * t))))
  + ((((-2) * hpl [zero, zero, zero, one] t) * ((-15) + (2 * log t))) + ((10 * hpl [zero, zero,
  zero, negOne] t) * ((-1) + log t)) + (((-8) * hpl [zero, zero, one, one] t) * log t) + (((8 *
  hpl [zero, zero, one, negOne] t) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) * log t) * t))) + (((8 *
  hpl [zero, zero, negOne, one] t) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) * log t) * t))) + ((4 *
  hpl [zero, zero, negOne, negOne] t) * log t))
  + (((8 * hpl [zero, one, zero, one] t) * log t) + (((8 * hpl [zero, negOne, zero, one] t) *
  (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) * log t) * t))) + ((((8 * hpl [negOne, zero, zero, one] t) *
  (t)⁻¹) * (1 + t)) * ((-1) + t)) + (4 * hpl [zero, zero, zero, zero, one] t) + ((-10) * hpl
  [zero, zero, zero, zero, negOne] t))
  + (((-24) * hpl [zero, zero, zero, one, one] t) + (24 * hpl [zero, zero, zero, one, negOne] t) +
  (24 * hpl [zero, zero, zero, negOne, one] t) + ((-4) * hpl [zero, zero, zero, negOne, negOne] t)
  + ((-24) * hpl [zero, zero, one, zero, one] t) + (24 * hpl [zero, zero, negOne, zero, one] t) +
  ((-16) * hpl [zero, one, zero, zero, one] t) + (16 * hpl [zero, negOne, zero, zero, one] t))

private theorem hasDerivAt_i2P2Ul_highPrim_0 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((-1 / 12) * ((((((((((((((((((((((((-144) * t) + ((-8) * (log t) ^ 3)) +
    (36 * (log t) ^ 2)) + (108 * log t)) + (((-96) * b) * t)) + (((-48) * log t) * hpl [one] t)) +
    (((-48) * hpl [one] t) * (log t) ^ 2)) + (((-34) * t) * (log t) ^ 3)) + (((-24) * (log t) ^ 3)
    * (hpl [one] t) ^ 2)) + (((-10) * hpl [one] t) * (log t) ^ 4)) + ((5 * t) * (log t) ^ 4)) +
    ((36 * log t) * t)) + ((48 * log t) * a)) + ((60 * hpl [one] t) * (log t) ^ 3)) + ((66 * t) *
    (log t) ^ 2)) + ((96 * a) * t)) + ((((-96) * log t) * b) * t)) + ((((-48) * log t) * a) * t))
    + ((((-24) * a) * t) * (log t) ^ 2)) + (((48 * log t) * hpl [one] t) * t)) + (((48 * hpl [one]
    t) * a) * (log t) ^ 2)) + (((48 * hpl [one] t) * t) * (log t) ^ 2)) + (((192 * log t) * hpl
    [one] t) * b))))
      ((-1 * 1/12 * (t⁻¹) * ((t + -1)⁻¹) * ((5 * ((log t) ^ 4) * (t ^ 2)) + (5 * ((log t) ^ 4) *
      t) + (8 * ((log t) ^ 3) * (hpl [one] t) * t) + (40 * ((log t) ^ 3) * (hpl [one] t)) + (-1 *
      14 * ((log t) ^ 3) * (t ^ 2)) + (-1 * 46 * ((log t) ^ 3) * t) + (-1 * 72 * ((log t) ^ 2) *
      ((hpl [one] t) ^ 2) * t) + (72 * ((log t) ^ 2) * ((hpl [one] t) ^ 2)) + (48 * ((log t) ^ 2)
      * (hpl [one] t) * (t ^ 2)) + (132 * ((log t) ^ 2) * (hpl [one] t) * t) + (-1 * 180 * ((log
      t) ^ 2) * (hpl [one] t)) + (-1 * 24 * ((log t) ^ 2) * a * (t ^ 2)) + (-1 * 24 * ((log t) ^
      2) * a * t) + (-1 * 84 * ((log t) ^ 2) * (t ^ 2)) + (60 * ((log t) ^ 2) * t) + (24 * ((log
      t) ^ 2)) + (96 * (log t) * (hpl [one] t) * a * t) + (-1 * 96 * (log t) * (hpl [one] t) * a)
      + (144 * (log t) * (hpl [one] t) * (t ^ 2)) + (-1 * 240 * (log t) * (hpl [one] t) * t) + (96
      * (log t) * (hpl [one] t)) + (-1 * 96 * (log t) * a * (t ^ 2)) + (96 * (log t) * a * t) +
      (-1 * 96 * (log t) * b * (t ^ 2)) + (-1 * 96 * (log t) * b * t) + (120 * (log t) * (t ^ 2))
      + (-1 * 48 * (log t) * t) + (-1 * 72 * (log t)) + (192 * (hpl [one] t) * b * t) + (-1 * 192
      * (hpl [one] t) * b) + (48 * (hpl [one] t) * (t ^ 2)) + (-1 * 96 * (hpl [one] t) * t) + (48
      * (hpl [one] t)) + (48 * a * (t ^ 2)) + (-1 * 48 * a) + (-1 * 192 * b * (t ^ 2)) + (192 * b
      * t) + (-1 * 108 * (t ^ 2)) + (216 * t) + -108))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have h0 :=
    ((hasDerivAt_const t ((-1 / 12) : ℝ)).mul ((((((((((((((((((((((((hasDerivAt_const t ((-144) :
    ℝ)).mul dt).add ((hasDerivAt_const t ((-8) : ℝ)).mul (dL.pow 3))).add ((hasDerivAt_const t (36
    : ℝ)).mul (dL.pow 2))).add ((hasDerivAt_const t (108 : ℝ)).mul dL)).add (((hasDerivAt_const t
    ((-96) : ℝ)).mul (hasDerivAt_const t (b : ℝ))).mul dt)).add (((hasDerivAt_const t ((-48) :
    ℝ)).mul dL).mul d1)).add (((hasDerivAt_const t ((-48) : ℝ)).mul d1).mul (dL.pow 2))).add
    (((hasDerivAt_const t ((-34) : ℝ)).mul dt).mul (dL.pow 3))).add (((hasDerivAt_const t ((-24) :
    ℝ)).mul (dL.pow 3)).mul (d1.pow 2))).add (((hasDerivAt_const t ((-10) : ℝ)).mul d1).mul
    (dL.pow 4))).add (((hasDerivAt_const t (5 : ℝ)).mul dt).mul (dL.pow 4))).add
    (((hasDerivAt_const t (36 : ℝ)).mul dL).mul dt)).add (((hasDerivAt_const t (48 : ℝ)).mul
    dL).mul (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t (60 : ℝ)).mul d1).mul (dL.pow
    3))).add (((hasDerivAt_const t (66 : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t
    (96 : ℝ)).mul (hasDerivAt_const t (a : ℝ))).mul dt)).add ((((hasDerivAt_const t ((-96) :
    ℝ)).mul dL).mul (hasDerivAt_const t (b : ℝ))).mul dt)).add ((((hasDerivAt_const t ((-48) :
    ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)).add ((((hasDerivAt_const t ((-24) :
    ℝ)).mul (hasDerivAt_const t (a : ℝ))).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t (48
    : ℝ)).mul dL).mul d1).mul dt)).add ((((hasDerivAt_const t (48 : ℝ)).mul d1).mul
    (hasDerivAt_const t (a : ℝ))).mul (dL.pow 2))).add ((((hasDerivAt_const t (48 : ℝ)).mul
    d1).mul dt).mul (dL.pow 2))).add ((((hasDerivAt_const t (192 : ℝ)).mul dL).mul d1).mul
    (hasDerivAt_const t (b : ℝ)))))
  refine h0.congr_deriv ?_
  simp only [kernel_one, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, zero_mul,
    mul_zero, zero_add, add_zero]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_1 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((((1 / 6) * hpl [negOne] t) * (t)⁻¹) * (((((((((((((((((((54 + ((-54) *
    (t) ^ 2)) + ((-4) * (log t) ^ 3)) + (9 * (log t) ^ 2)) + (24 * a)) + (36 * log t)) + (48 * b))
    + (((-48) * b) * (t) ^ 2)) + (((-21) * (log t) ^ 2) * (t) ^ 2)) + (((-12) * t) * (log t) ^ 2))
    + ((4 * (log t) ^ 3) * (t) ^ 2)) + ((24 * log t) * hpl [one] t)) + ((24 * log t) * a)) + ((24
    * a) * (t) ^ 2)) + ((48 * a) * t)) + ((60 * log t) * (t) ^ 2)) + ((96 * log t) * t)) +
    ((((-48) * log t) * hpl [one] t) * t)) + ((((-24) * log t) * a) * (t) ^ 2)) + (((24 * log t) *
    hpl [one] t) * (t) ^ 2))))
      ((1/6 * (t⁻¹ ^ 2) * ((4 * ((log t) ^ 3) * (t ^ 2)) + (4 * ((log t) ^ 3)) + (-1 * 9 * ((log
      t) ^ 2) * (t ^ 2)) + (-1 * 21 * ((log t) ^ 2)) + (24 * (log t) * (hpl [one] t) * (t ^ 2)) +
      (-1 * 24 * (log t) * (hpl [one] t)) + (-1 * 24 * (log t) * a * (t ^ 2)) + (-1 * 24 * (log t)
      * a) + (-1 * 6 * (log t) * (t ^ 2)) + (-1 * 18 * (log t)) + (24 * (hpl [one] t) * (t ^ 2)) +
      (-1 * 48 * (hpl [one] t) * t) + (24 * (hpl [one] t)) + (-1 * 48 * b * (t ^ 2)) + (-1 * 48 *
      b) + (6 * (t ^ 2)) + (96 * t) + -18)) * hpl [negOne] t + (1/6 * (t⁻¹) * ((t + 1)⁻¹) * ((4 *
      ((log t) ^ 3) * (t ^ 2)) + (-1 * 4 * ((log t) ^ 3)) + (-1 * 21 * ((log t) ^ 2) * (t ^ 2)) +
      (-1 * 12 * ((log t) ^ 2) * t) + (9 * ((log t) ^ 2)) + (24 * (log t) * (hpl [one] t) * (t ^
      2)) + (-1 * 48 * (log t) * (hpl [one] t) * t) + (24 * (log t) * (hpl [one] t)) + (-1 * 24 *
      (log t) * a * (t ^ 2)) + (24 * (log t) * a) + (60 * (log t) * (t ^ 2)) + (96 * (log t) * t)
      + (36 * (log t)) + (24 * a * (t ^ 2)) + (48 * a * t) + (24 * a) + (-1 * 48 * b * (t ^ 2)) +
      (48 * b) + (-1 * 54 * (t ^ 2)) + 54))) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have dm := hasDerivAt_hpl_cons negOne [] ht
  have h0 :=
    ((((hasDerivAt_const t ((1 / 6) : ℝ)).mul dm).mul dR).mul ((((((((((((((((((((hasDerivAt_const
    t (54 : ℝ)).add ((hasDerivAt_const t ((-54) : ℝ)).mul (dt.pow 2))).add ((hasDerivAt_const t
    ((-4) : ℝ)).mul (dL.pow 3))).add ((hasDerivAt_const t (9 : ℝ)).mul (dL.pow 2))).add
    ((hasDerivAt_const t (24 : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const t (36
    : ℝ)).mul dL)).add ((hasDerivAt_const t (48 : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add
    (((hasDerivAt_const t ((-48) : ℝ)).mul (hasDerivAt_const t (b : ℝ))).mul (dt.pow 2))).add
    (((hasDerivAt_const t ((-21) : ℝ)).mul (dL.pow 2)).mul (dt.pow 2))).add (((hasDerivAt_const t
    ((-12) : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t (4 : ℝ)).mul (dL.pow 3)).mul
    (dt.pow 2))).add (((hasDerivAt_const t (24 : ℝ)).mul dL).mul d1)).add (((hasDerivAt_const t
    (24 : ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t (24 : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add (((hasDerivAt_const t (48 : ℝ)).mul
    (hasDerivAt_const t (a : ℝ))).mul dt)).add (((hasDerivAt_const t (60 : ℝ)).mul dL).mul (dt.pow
    2))).add (((hasDerivAt_const t (96 : ℝ)).mul dL).mul dt)).add ((((hasDerivAt_const t ((-48) :
    ℝ)).mul dL).mul d1).mul dt)).add ((((hasDerivAt_const t ((-24) : ℝ)).mul dL).mul
    (hasDerivAt_const t (a : ℝ))).mul (dt.pow 2))).add ((((hasDerivAt_const t (24 : ℝ)).mul
    dL).mul d1).mul (dt.pow 2))))
  refine h0.congr_deriv ?_
  simp only [kernel_one, kernel_negOne, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply,
    Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero, add_comm t 1]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_2 (a b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (((1 / 3) * hpl [zero, one] t) * ((((((((((-12) + ((-36) * log t)) +
    ((-4) * (log t) ^ 3)) + (12 * t)) + (45 * (log t) ^ 2)) + (48 * b)) + (((-36) * hpl [one] t) *
    (log t) ^ 2)) + ((12 * t) * (log t) ^ 2)) + ((24 * log t) * a)) + ((24 * log t) * t))) + ((((1
    / 6) * hpl [zero, negOne] t) * (t)⁻¹) * (((((((((((18 + ((-108) * t)) + (6 * (t) ^ 2)) + (9 *
    (log t) ^ 2)) + (18 * log t)) + (((-96) * b) * t)) + (((-30) * t) * (log t) ^ 2)) + (((-12) *
    log t) * t)) + (((-6) * log t) * (t) ^ 2)) + ((3 * (log t) ^ 2) * (t) ^ 2)) + ((8 * t) * (log
    t) ^ 3)) + ((((-48) * log t) * a) * t))))
      ((2 * (t⁻¹) * ((t + -1)⁻¹) * ((2 * ((log t) ^ 2) * (t ^ 2)) + (2 * ((log t) ^ 2) * t) + (2 *
      ((log t) ^ 2)) + (-1 * 12 * (log t) * (hpl [one] t) * t) + (12 * (log t) * (hpl [one] t)) +
      (8 * (log t) * (t ^ 2)) + (7 * (log t) * t) + (-1 * 15 * (log t)) + (4 * a * t) + (-1 * 4 *
      a) + (6 * (t ^ 2)) + (-1 * 12 * t) + 6)) * hpl [zero, one] t + (1/3 * (t⁻¹) * ((-1 * 4 *
      ((log t) ^ 3)) + (-1 * 36 * ((log t) ^ 2) * (hpl [one] t)) + (12 * ((log t) ^ 2) * t) + (45
      * ((log t) ^ 2)) + (24 * (log t) * a) + (24 * (log t) * t) + (-1 * 36 * (log t)) + (48 * b)
      + (12 * t) + -12)) * hpl [one] t + (1/2 * (t⁻¹ ^ 2) * ((((log t) ^ 2) * (t ^ 2)) + (8 *
      ((log t) ^ 2) * t) + (-1 * 3 * ((log t) ^ 2)) + (-1 * 20 * (log t) * t) + (-1 * 16 * a * t)
      + (-1 * 4 * t))) * hpl [zero, negOne] t + (1/6 * (t⁻¹ ^ 2) * ((8 * ((log t) ^ 3) * t) + (3 *
      ((log t) ^ 2) * (t ^ 2)) + (-1 * 30 * ((log t) ^ 2) * t) + (9 * ((log t) ^ 2)) + (-1 * 48 *
      (log t) * a * t) + (-1 * 6 * (log t) * (t ^ 2)) + (-1 * 12 * (log t) * t) + (18 * (log t)) +
      (-1 * 96 * b * t) + (6 * (t ^ 2)) + (-1 * 108 * t) + 18)) * hpl [negOne] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have d01 := hasDerivAt_hpl_cons zero [one] ht
  have d0m := hasDerivAt_hpl_cons zero [negOne] ht
  have h0 :=
    (((hasDerivAt_const t ((1 / 3) : ℝ)).mul d01).mul ((((((((((hasDerivAt_const t ((-12) :
    ℝ)).add ((hasDerivAt_const t ((-36) : ℝ)).mul dL)).add ((hasDerivAt_const t ((-4) : ℝ)).mul
    (dL.pow 3))).add ((hasDerivAt_const t (12 : ℝ)).mul dt)).add ((hasDerivAt_const t (45 :
    ℝ)).mul (dL.pow 2))).add ((hasDerivAt_const t (48 : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add
    (((hasDerivAt_const t ((-36) : ℝ)).mul d1).mul (dL.pow 2))).add (((hasDerivAt_const t (12 :
    ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t (24 : ℝ)).mul dL).mul (hasDerivAt_const
    t (a : ℝ)))).add (((hasDerivAt_const t (24 : ℝ)).mul dL).mul dt)))
  have h1 :=
    ((((hasDerivAt_const t ((1 / 6) : ℝ)).mul d0m).mul dR).mul ((((((((((((hasDerivAt_const t (18
    : ℝ)).add ((hasDerivAt_const t ((-108) : ℝ)).mul dt)).add ((hasDerivAt_const t (6 : ℝ)).mul
    (dt.pow 2))).add ((hasDerivAt_const t (9 : ℝ)).mul (dL.pow 2))).add ((hasDerivAt_const t (18 :
    ℝ)).mul dL)).add (((hasDerivAt_const t ((-96) : ℝ)).mul (hasDerivAt_const t (b : ℝ))).mul
    dt)).add (((hasDerivAt_const t ((-30) : ℝ)).mul dt).mul (dL.pow 2))).add (((hasDerivAt_const t
    ((-12) : ℝ)).mul dL).mul dt)).add (((hasDerivAt_const t ((-6) : ℝ)).mul dL).mul (dt.pow
    2))).add (((hasDerivAt_const t (3 : ℝ)).mul (dL.pow 2)).mul (dt.pow 2))).add
    (((hasDerivAt_const t (8 : ℝ)).mul dt).mul (dL.pow 3))).add ((((hasDerivAt_const t ((-48) :
    ℝ)).mul dL).mul (hasDerivAt_const t (a : ℝ))).mul dt)))
  refine (h0.add h1).congr_deriv ?_
  simp only [kernel_zero, kernel_one, hpl_nil, mul_one, Pi.mul_apply, Pi.pow_apply,
    Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_3 (a _b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((16 * hpl [negOne, one] t) * log t) + (((((-1) * hpl [negOne, negOne] t)
    * (t)⁻¹) * (1 + t)) * ((((((-2) + ((-1) * (log t) ^ 2)) + ((-2) * log t)) + (2 * t)) + (t *
    (log t) ^ 2)) + (((-2) * log t) * t))) + (((-2) * hpl [zero, zero, one] t) * (((((((-8) +
    ((-1) * (log t) ^ 2)) + (4 * a)) + (4 * t)) + (15 * log t)) + (((-8) * log t) * hpl [one] t))
    + ((4 * log t) * t))) + (hpl [zero, zero, negOne] t * (((2 + ((-5) * (log t) ^ 2)) + (8 * a))
    + (10 * log t))))
      ((16 * (t⁻¹)) * hpl [negOne, one] t + (16 * (log t) * ((t + 1)⁻¹)) * hpl [one] t + (-1 *
      (t⁻¹ ^ 2) * ((((log t) ^ 2) * (t ^ 2)) + ((log t) ^ 2) + (-1 * 4 * t))) * hpl [negOne,
      negOne] t + (-1 * (t⁻¹) * ((((log t) ^ 2) * t) + (-1 * ((log t) ^ 2)) + (-1 * 2 * (log t) *
      t) + (-1 * 2 * (log t)) + (2 * t) + -2)) * hpl [negOne] t + (-1 * 2 * (t⁻¹) * ((t + -1)⁻¹) *
      ((4 * (log t) * (t ^ 2)) + (2 * (log t) * t) + (2 * (log t)) + (-1 * 8 * (hpl [one] t) * t)
      + (8 * (hpl [one] t)) + (8 * (t ^ 2)) + (7 * t) + -15)) * hpl [zero, zero, one] t + (-1 * 2
      * (t⁻¹) * ((-1 * ((log t) ^ 2)) + (-1 * 8 * (log t) * (hpl [one] t)) + (4 * (log t) * t) +
      (15 * (log t)) + (4 * a) + (4 * t) + -8)) * hpl [zero, one] t + (-1 * 10 * (t⁻¹) * ((log t)
      + -1)) * hpl [zero, zero, negOne] t + (-1 * (t⁻¹) * ((5 * ((log t) ^ 2)) + (-1 * 10 * (log
      t)) + (-1 * 8 * a) + -2)) * hpl [zero, negOne] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have dm1 := hasDerivAt_hpl_cons negOne [one] ht
  have dmm := hasDerivAt_hpl_cons negOne [negOne] ht
  have d001 := hasDerivAt_hpl_cons zero [zero, one] ht
  have d00m := hasDerivAt_hpl_cons zero [zero, negOne] ht
  have h0 :=
    (((hasDerivAt_const t (16 : ℝ)).mul dm1).mul dL)
  have h1 :=
    (((((hasDerivAt_const t ((-1) : ℝ)).mul dmm).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    dt)).mul ((((((hasDerivAt_const t ((-2) : ℝ)).add ((hasDerivAt_const t ((-1) : ℝ)).mul (dL.pow
    2))).add ((hasDerivAt_const t ((-2) : ℝ)).mul dL)).add ((hasDerivAt_const t (2 : ℝ)).mul
    dt)).add (dt.mul (dL.pow 2))).add (((hasDerivAt_const t ((-2) : ℝ)).mul dL).mul dt)))
  have h2 :=
    (((hasDerivAt_const t ((-2) : ℝ)).mul d001).mul (((((((hasDerivAt_const t ((-8) : ℝ)).add
    ((hasDerivAt_const t ((-1) : ℝ)).mul (dL.pow 2))).add ((hasDerivAt_const t (4 : ℝ)).mul
    (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const t (4 : ℝ)).mul dt)).add
    ((hasDerivAt_const t (15 : ℝ)).mul dL)).add (((hasDerivAt_const t ((-8) : ℝ)).mul dL).mul
    d1)).add (((hasDerivAt_const t (4 : ℝ)).mul dL).mul dt)))
  have h3 :=
    (d00m.mul ((((hasDerivAt_const t (2 : ℝ)).add ((hasDerivAt_const t ((-5) : ℝ)).mul (dL.pow
    2))).add ((hasDerivAt_const t (8 : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add
    ((hasDerivAt_const t (10 : ℝ)).mul dL)))
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  simp only [kernel_zero, kernel_one, kernel_negOne, hpl_nil, mul_one, Pi.mul_apply,
    Pi.pow_apply, Pi.add_apply, Pi.inv_apply, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    add_comm t 1]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_4 (_a _b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((12 * hpl [zero, one, one] t) * (log t) ^ 2) + (((((-4) * hpl [zero,
    one, negOne] t) * (t)⁻¹) * ((-1) + t)) * ((((-1) + log t) + t) + (log t * t))) + (((((-4) *
    hpl [zero, negOne, one] t) * (t)⁻¹) * (1 + t)) * (((1 + t) + ((-1) * log t)) + (log t * t))) +
    (((-2) * hpl [zero, negOne, negOne] t) * (2 + (log t) ^ 2)) + (((((-4) * hpl [negOne, zero,
    one] t) * (t)⁻¹) * (1 + t)) * (((1 + t) + ((-1) * log t)) + (log t * t))))
      ((24 * (log t) * (t⁻¹)) * hpl [zero, one, one] t + (12 * ((log t) ^ 2) * (t⁻¹)) * hpl [one,
      one] t + (-1 * 4 * (t⁻¹ ^ 2) * (((log t) * (t ^ 2)) + (log t) + (2 * (t ^ 2)) + -2)) * hpl
      [zero, one, negOne] t + (-1 * 4 * (t⁻¹ ^ 2) * (t + -1) * (((log t) * t) + (log t) + t + -1))
      * hpl [one, negOne] t + (-1 * 4 * (t⁻¹ ^ 2) * (((log t) * (t ^ 2)) + (log t) + (2 * (t ^ 2))
      + -2)) * hpl [zero, negOne, one] t + (-1 * 4 * (t⁻¹ ^ 2) * (t + 1) * (((log t) * t) + (-1 *
      (log t)) + t + 1)) * hpl [negOne, one] t + (-1 * 4 * (log t) * (t⁻¹)) * hpl [zero, negOne,
      negOne] t + (-1 * 2 * (t⁻¹) * (((log t) ^ 2) + 2)) * hpl [negOne, negOne] t + (-1 * 4 * (t⁻¹
      ^ 2) * (((log t) * (t ^ 2)) + (log t) + (2 * (t ^ 2)) + -2)) * hpl [negOne, zero, one] t +
      (-1 * 4 * (t⁻¹) * (((log t) * t) + (-1 * (log t)) + t + 1)) * hpl [zero, one] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d011 := hasDerivAt_hpl_cons zero [one, one] ht
  have d01m := hasDerivAt_hpl_cons zero [one, negOne] ht
  have d0m1 := hasDerivAt_hpl_cons zero [negOne, one] ht
  have d0mm := hasDerivAt_hpl_cons zero [negOne, negOne] ht
  have dm01 := hasDerivAt_hpl_cons negOne [zero, one] ht
  have h0 :=
    (((hasDerivAt_const t (12 : ℝ)).mul d011).mul (dL.pow 2))
  have h1 :=
    (((((hasDerivAt_const t ((-4) : ℝ)).mul d01m).mul dR).mul ((hasDerivAt_const t ((-1) : ℝ)).add
    dt)).mul ((((hasDerivAt_const t ((-1) : ℝ)).add dL).add dt).add (dL.mul dt)))
  have h2 :=
    (((((hasDerivAt_const t ((-4) : ℝ)).mul d0m1).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    dt)).mul ((((hasDerivAt_const t (1 : ℝ)).add dt).add ((hasDerivAt_const t ((-1) : ℝ)).mul
    dL)).add (dL.mul dt)))
  have h3 :=
    (((hasDerivAt_const t ((-2) : ℝ)).mul d0mm).mul ((hasDerivAt_const t (2 : ℝ)).add (dL.pow 2)))
  have h4 :=
    (((((hasDerivAt_const t ((-4) : ℝ)).mul dm01).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    dt)).mul ((((hasDerivAt_const t (1 : ℝ)).add dt).add ((hasDerivAt_const t ((-1) : ℝ)).mul
    dL)).add (dL.mul dt)))
  refine ((((h0.add h1).add h2).add h3).add h4).congr_deriv ?_
  simp only [kernel_zero, kernel_negOne, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
    Pi.inv_apply, zero_mul, zero_add, add_comm t 1]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_5 (_a _b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => (((-2) * hpl [zero, zero, zero, one] t) * ((-15) + (2 * log t))) + ((10 *
    hpl [zero, zero, zero, negOne] t) * ((-1) + log t)) + (((-8) * hpl [zero, zero, one, one] t) *
    log t) + (((8 * hpl [zero, zero, one, negOne] t) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) * log
    t) * t))) + (((8 * hpl [zero, zero, negOne, one] t) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) *
    log t) * t))) + ((4 * hpl [zero, zero, negOne, negOne] t) * log t))
      ((-1 * 4 * (t⁻¹)) * hpl [zero, zero, zero, one] t + (-1 * 2 * (t⁻¹) * ((2 * (log t)) + -15))
      * hpl [zero, zero, one] t + (10 * (t⁻¹)) * hpl [zero, zero, zero, negOne] t + (10 * (t⁻¹) *
      ((log t) + -1)) * hpl [zero, zero, negOne] t + (-1 * 8 * (t⁻¹)) * hpl [zero, zero, one, one]
      t + (-1 * 8 * (log t) * (t⁻¹)) * hpl [zero, one, one] t + (8 * (t⁻¹ ^ 2) * ((t ^ 2) + (-1 *
      t) + 1)) * hpl [zero, zero, one, negOne] t + (8 * (t⁻¹ ^ 2) * ((-1 * (log t) * t) + (t ^ 2)
      + -1)) * hpl [zero, one, negOne] t + (8 * (t⁻¹ ^ 2) * ((t ^ 2) + (-1 * t) + 1)) * hpl [zero,
      zero, negOne, one] t + (8 * (t⁻¹ ^ 2) * ((-1 * (log t) * t) + (t ^ 2) + -1)) * hpl [zero,
      negOne, one] t + (4 * (t⁻¹)) * hpl [zero, zero, negOne, negOne] t + (4 * (log t) * (t⁻¹)) *
      hpl [zero, negOne, negOne] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d0001 := hasDerivAt_hpl_cons zero [zero, zero, one] ht
  have d000m := hasDerivAt_hpl_cons zero [zero, zero, negOne] ht
  have d0011 := hasDerivAt_hpl_cons zero [zero, one, one] ht
  have d001m := hasDerivAt_hpl_cons zero [zero, one, negOne] ht
  have d00m1 := hasDerivAt_hpl_cons zero [zero, negOne, one] ht
  have d00mm := hasDerivAt_hpl_cons zero [zero, negOne, negOne] ht
  have h0 :=
    (((hasDerivAt_const t ((-2) : ℝ)).mul d0001).mul ((hasDerivAt_const t ((-15) : ℝ)).add
    ((hasDerivAt_const t (2 : ℝ)).mul dL)))
  have h1 :=
    (((hasDerivAt_const t (10 : ℝ)).mul d000m).mul ((hasDerivAt_const t ((-1) : ℝ)).add dL))
  have h2 :=
    (((hasDerivAt_const t ((-8) : ℝ)).mul d0011).mul dL)
  have h3 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul d001m).mul dR).mul (((hasDerivAt_const t ((-1) : ℝ)).add
    (dt.pow 2)).add (((hasDerivAt_const t ((-1) : ℝ)).mul dL).mul dt)))
  have h4 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul d00m1).mul dR).mul (((hasDerivAt_const t ((-1) : ℝ)).add
    (dt.pow 2)).add (((hasDerivAt_const t ((-1) : ℝ)).mul dL).mul dt)))
  have h5 :=
    (((hasDerivAt_const t (4 : ℝ)).mul d00mm).mul dL)
  refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv ?_
  simp only [kernel_zero, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.inv_apply,
    zero_mul, zero_add]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_6 (_a _b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((8 * hpl [zero, one, zero, one] t) * log t) + (((8 * hpl [zero, negOne,
    zero, one] t) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-1) * log t) * t))) + ((((8 * hpl [negOne,
    zero, zero, one] t) * (t)⁻¹) * (1 + t)) * ((-1) + t)) + (4 * hpl [zero, zero, zero, zero, one]
    t) + ((-10) * hpl [zero, zero, zero, zero, negOne] t))
      ((8 * (t⁻¹)) * hpl [zero, one, zero, one] t + (8 * (log t) * (t⁻¹)) * hpl [one, zero, one] t
      + (8 * (t⁻¹ ^ 2) * ((t ^ 2) + (-1 * t) + 1)) * hpl [zero, negOne, zero, one] t + (8 * (t⁻¹ ^
      2) * ((-1 * (log t) * t) + (t ^ 2) + -1)) * hpl [negOne, zero, one] t + (8 * (t⁻¹ ^ 2) * ((t
      ^ 2) + 1)) * hpl [negOne, zero, zero, one] t + (8 * (t⁻¹) * (t + -1)) * hpl [zero, zero,
      one] t + (4 * (t⁻¹)) * hpl [zero, zero, zero, one] t + (-1 * 10 * (t⁻¹)) * hpl [zero, zero,
      zero, negOne] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have dt := hasDerivAt_id' t
  have dR := dt.inv ht0
  have dL := hasDerivAt_log ht0
  have d0101 := hasDerivAt_hpl_cons zero [one, zero, one] ht
  have d0m01 := hasDerivAt_hpl_cons zero [negOne, zero, one] ht
  have dm001 := hasDerivAt_hpl_cons negOne [zero, zero, one] ht
  have d00001 := hasDerivAt_hpl_cons zero [zero, zero, zero, one] ht
  have d0000m := hasDerivAt_hpl_cons zero [zero, zero, zero, negOne] ht
  have h0 :=
    (((hasDerivAt_const t (8 : ℝ)).mul d0101).mul dL)
  have h1 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul d0m01).mul dR).mul (((hasDerivAt_const t ((-1) : ℝ)).add
    (dt.pow 2)).add (((hasDerivAt_const t ((-1) : ℝ)).mul dL).mul dt)))
  have h2 :=
    (((((hasDerivAt_const t (8 : ℝ)).mul dm001).mul dR).mul ((hasDerivAt_const t (1 : ℝ)).add
    dt)).mul ((hasDerivAt_const t ((-1) : ℝ)).add dt))
  have h3 :=
    ((hasDerivAt_const t (4 : ℝ)).mul d00001)
  have h4 :=
    ((hasDerivAt_const t ((-10) : ℝ)).mul d0000m)
  refine ((((h0.add h1).add h2).add h3).add h4).congr_deriv ?_
  simp only [kernel_zero, kernel_negOne, mul_one, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
    Pi.inv_apply, zero_mul, zero_add]
  field_simp [ht0, ht1, htm, htp]
  ring

private theorem hasDerivAt_i2P2Ul_highPrim_7 (_a _b : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ((-24) * hpl [zero, zero, zero, one, one] t) + (24 * hpl [zero, zero,
    zero, one, negOne] t) + (24 * hpl [zero, zero, zero, negOne, one] t) + ((-4) * hpl [zero,
    zero, zero, negOne, negOne] t) + ((-24) * hpl [zero, zero, one, zero, one] t) + (24 * hpl
    [zero, zero, negOne, zero, one] t) + ((-16) * hpl [zero, one, zero, zero, one] t) + (16 * hpl
    [zero, negOne, zero, zero, one] t))
      ((-1 * 24 * (t⁻¹)) * hpl [zero, zero, one, one] t + (24 * (t⁻¹)) * hpl [zero, zero, one,
      negOne] t + (24 * (t⁻¹)) * hpl [zero, zero, negOne, one] t + (-1 * 4 * (t⁻¹)) * hpl [zero,
      zero, negOne, negOne] t + (-1 * 24 * (t⁻¹)) * hpl [zero, one, zero, one] t + (24 * (t⁻¹)) *
      hpl [zero, negOne, zero, one] t + (-1 * 16 * (t⁻¹)) * hpl [one, zero, zero, one] t + (16 *
      (t⁻¹)) * hpl [negOne, zero, zero, one] t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have d00011 := hasDerivAt_hpl_cons zero [zero, zero, one, one] ht
  have d0001m := hasDerivAt_hpl_cons zero [zero, zero, one, negOne] ht
  have d000m1 := hasDerivAt_hpl_cons zero [zero, zero, negOne, one] ht
  have d000mm := hasDerivAt_hpl_cons zero [zero, zero, negOne, negOne] ht
  have d00101 := hasDerivAt_hpl_cons zero [zero, one, zero, one] ht
  have d00m01 := hasDerivAt_hpl_cons zero [zero, negOne, zero, one] ht
  have d01001 := hasDerivAt_hpl_cons zero [one, zero, zero, one] ht
  have d0m001 := hasDerivAt_hpl_cons zero [negOne, zero, zero, one] ht
  have h0 :=
    ((hasDerivAt_const t ((-24) : ℝ)).mul d00011)
  have h1 :=
    ((hasDerivAt_const t (24 : ℝ)).mul d0001m)
  have h2 :=
    ((hasDerivAt_const t (24 : ℝ)).mul d000m1)
  have h3 :=
    ((hasDerivAt_const t ((-4) : ℝ)).mul d000mm)
  have h4 :=
    ((hasDerivAt_const t ((-24) : ℝ)).mul d00101)
  have h5 :=
    ((hasDerivAt_const t (24 : ℝ)).mul d00m01)
  have h6 :=
    ((hasDerivAt_const t ((-16) : ℝ)).mul d01001)
  have h7 :=
    ((hasDerivAt_const t (16 : ℝ)).mul d0m001)
  refine (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).congr_deriv ?_
  simp only [kernel_zero, zero_mul, zero_add]
  field_simp [ht0, ht1, htm, htp]


private theorem hasDerivAt_i2P2Ul_highPrim_hpl (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2Ul_highPrim a b) (i2P2Ul_highKernelHPL a b t) t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htm : t + -1 ≠ 0 := by linarith [ht.2]
  have htp : 1 + t ≠ 0 := by linarith [ht.1]
  have h0 := hasDerivAt_i2P2Ul_highPrim_0 a b ht
  have h1 := hasDerivAt_i2P2Ul_highPrim_1 a b ht
  have h2 := hasDerivAt_i2P2Ul_highPrim_2 a b ht
  have h3 := hasDerivAt_i2P2Ul_highPrim_3 a b ht
  have h4 := hasDerivAt_i2P2Ul_highPrim_4 a b ht
  have h5 := hasDerivAt_i2P2Ul_highPrim_5 a b ht
  have h6 := hasDerivAt_i2P2Ul_highPrim_6 a b ht
  have h7 := hasDerivAt_i2P2Ul_highPrim_7 a b ht
  unfold i2P2Ul_highPrim
  refine
    (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).congr_deriv ?_
  have e11 : hpl [one, one] t =
    ((1 / 2) * (hpl [one] t) ^ 2) := by
    have h := hpl_mul_hpl [one] [one] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 2) * h
  have e1m : hpl [one, negOne] t =
    (((-1) * hpl [negOne, one] t) + (hpl [negOne] t * hpl [one] t)) := by
    have h := hpl_mul_hpl [one] [negOne] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 1) * h
  have e101 : hpl [one, zero, one] t =
    (((-2) * hpl [zero, one, one] t) + (hpl [zero, one] t * hpl [one] t)) := by
    have h := hpl_mul_hpl [one] [zero, one] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 1) * h
  have e1001 : hpl [one, zero, zero, one] t =
    ((((-1) * hpl [zero, one, zero, one] t) + ((-2) * hpl [zero, zero, one, one] t)) + (hpl [zero,
    zero, one] t * hpl [one] t)) := by
    have h := hpl_mul_hpl [one] [zero, zero, one] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 1) * h
  simp only [e11, e1m, e101, e1001, i2P2Ul_highKernelHPL, add_comm t 1]

  field_simp [ht0, ht1, htm, htp]
  ring

/-- Derivative of the high-branch primitive. -/
theorem hasDerivAt_i2P2Ul_highPrim {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2Ul_highPrim (π^2/6) zeta3) (i2P2Ul_highKernel t) t := by
  rw [i2P2Ul_highKernel_eq ht]
  exact hasDerivAt_i2P2Ul_highPrim_hpl _ _ ht

end QED.ThreeLoopD
