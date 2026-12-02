/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUOuter

/-!
# An antiderivative for the squared log-𝒰 moment

Shuffle expansion of the six moment factors, followed by prefixing the
letters corresponding to (1/t) and (1/(1-t)), gives a primitive of
weight at most five. Leading ones and trailing zeros are collected into
powers of the two elementary logarithms.
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The antiderivative with the weight-two and weight-three constants as parameters. -/
noncomputable def i2P2UUPrimitive (a b t : ℝ) : ℝ :=
  ((-1 / 4) * (hpl [one] t) ^ 2) * (((((((((((-96) * b) + (6 * (log t) ^ 3)) + (36 * (log t) ^ 2))
  + (84 * log t)) + (144 * a)) + ((28 * hpl [one] t) * (log t) ^ 2)) + ((37 * log t) * (hpl [one]
  t) ^ 2)) + ((48 * log t) * a)) + ((84 * log t) * hpl [one] t)) + ((112 * hpl [one] t) * a))
  + (((((((((((((-72) * a) + ((-42) * log t)) + ((-18) * (log t) ^ 2)) + ((-3) * (log t) ^ 3)) +
  (28 * (hpl [one] t) ^ 3)) + (36 * (hpl [one] t) ^ 2)) + (48 * b)) + (((-24) * log t) * a)) +
  (((-24) * hpl [one] t) * a)) + (((-18) * log t) * hpl [one] t)) + (((-12) * log t) * (hpl [one]
  t) ^ 2)) + (((-6) * hpl [one] t) * (log t) ^ 2)) * hpl [zero, one] t
  + (3 * ((((14 + (log t) ^ 2) + (6 * log t)) + (8 * (hpl [one] t) ^ 2)) + (((-2) * log t) * hpl
  [one] t))) * hpl [zero, zero, one] t
  + ((-3) * ((((((-14) + (7 * (log t) ^ 2)) + (16 * (hpl [one] t) ^ 2)) + (18 * log t)) + (32 *
  a)) + (((-2) * log t) * hpl [one] t))) * hpl [zero, one, one] t
  + ((-6) * (3 + (2 * log t))) * hpl [zero, zero, zero, one] t
  + (6 * ((39 + (6 * log t)) + (16 * hpl [one] t))) * hpl [zero, zero, one, one] t
  + ((-6) * (((-15) + log t) + ((-8) * hpl [one] t))) * hpl [zero, one, zero, one] t
  + ((-6) * (15 + (14 * log t))) * hpl [zero, one, one, one] t
  + 12 * hpl [zero, zero, zero, zero, one] t
  + 168 * hpl [zero, zero, zero, one, one] t
  + 108 * hpl [zero, zero, one, zero, one] t
  + (-78) * hpl [zero, zero, one, one, one] t
  + 54 * hpl [zero, one, zero, zero, one] t
  + (-6) * hpl [zero, one, zero, one, one] t
  + 48 * hpl [zero, one, one, zero, one] t
  + 126 * hpl [zero, one, one, one, one] t

/-- Derivative of the squared log-𝒰 antiderivative. -/
theorem hasDerivAt_i2P2UUPrimitive {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2UUPrimitive (π ^ 2 / 6) zeta3) (i2P2UUOuterKernel t) t := by
  let a := π ^ 2 / 6
  let b := zeta3
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have dl := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have d01 := hasDerivAt_hpl_cons zero [one] ht
  have d001 := hasDerivAt_hpl_cons zero [zero, one] ht
  have d011 := hasDerivAt_hpl_cons zero [one, one] ht
  have d0001 := hasDerivAt_hpl_cons zero [zero, zero, one] ht
  have d0011 := hasDerivAt_hpl_cons zero [zero, one, one] ht
  have d0101 := hasDerivAt_hpl_cons zero [one, zero, one] ht
  have d0111 := hasDerivAt_hpl_cons zero [one, one, one] ht
  have d00001 := hasDerivAt_hpl_cons zero [zero, zero, zero, one] ht
  have d00011 := hasDerivAt_hpl_cons zero [zero, zero, one, one] ht
  have d00101 := hasDerivAt_hpl_cons zero [zero, one, zero, one] ht
  have d00111 := hasDerivAt_hpl_cons zero [zero, one, one, one] ht
  have d01001 := hasDerivAt_hpl_cons zero [one, zero, zero, one] ht
  have d01011 := hasDerivAt_hpl_cons zero [one, zero, one, one] ht
  have d01101 := hasDerivAt_hpl_cons zero [one, one, zero, one] ht
  have d01111 := hasDerivAt_hpl_cons zero [one, one, one, one] ht
  have dt0 :=
    (((hasDerivAt_const t ((-1 / 4) : ℝ)).mul (d1.pow 2)).mul (((((((((((hasDerivAt_const t ((-96)
    : ℝ)).mul (hasDerivAt_const t (b : ℝ))).add ((hasDerivAt_const t (6 : ℝ)).mul (dl.pow 3))).add
    ((hasDerivAt_const t (36 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t (84 : ℝ)).mul
    dl)).add ((hasDerivAt_const t (144 : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add
    (((hasDerivAt_const t (28 : ℝ)).mul d1).mul (dl.pow 2))).add (((hasDerivAt_const t (37 :
    ℝ)).mul dl).mul (d1.pow 2))).add (((hasDerivAt_const t (48 : ℝ)).mul dl).mul (hasDerivAt_const
    t (a : ℝ)))).add (((hasDerivAt_const t (84 : ℝ)).mul dl).mul d1)).add (((hasDerivAt_const t
    (112 : ℝ)).mul d1).mul (hasDerivAt_const t (a : ℝ)))))
  have dt1 :=
    ((((((((((((((hasDerivAt_const t ((-72) : ℝ)).mul (hasDerivAt_const t (a : ℝ))).add
    ((hasDerivAt_const t ((-42) : ℝ)).mul dl)).add ((hasDerivAt_const t ((-18) : ℝ)).mul (dl.pow
    2))).add ((hasDerivAt_const t ((-3) : ℝ)).mul (dl.pow 3))).add ((hasDerivAt_const t (28 :
    ℝ)).mul (d1.pow 3))).add ((hasDerivAt_const t (36 : ℝ)).mul (d1.pow 2))).add
    ((hasDerivAt_const t (48 : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add (((hasDerivAt_const t
    ((-24) : ℝ)).mul dl).mul (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((-24) :
    ℝ)).mul d1).mul (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((-18) : ℝ)).mul
    dl).mul d1)).add (((hasDerivAt_const t ((-12) : ℝ)).mul dl).mul (d1.pow 2))).add
    (((hasDerivAt_const t ((-6) : ℝ)).mul d1).mul (dl.pow 2))).mul d01)
  have dt2 :=
    (((hasDerivAt_const t (3 : ℝ)).mul (((((hasDerivAt_const t (14 : ℝ)).add (dl.pow 2)).add
    ((hasDerivAt_const t (6 : ℝ)).mul dl)).add ((hasDerivAt_const t (8 : ℝ)).mul (d1.pow 2))).add
    (((hasDerivAt_const t ((-2) : ℝ)).mul dl).mul d1))).mul d001)
  have dt3 :=
    (((hasDerivAt_const t ((-3) : ℝ)).mul ((((((hasDerivAt_const t ((-14) : ℝ)).add
    ((hasDerivAt_const t (7 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t (16 : ℝ)).mul (d1.pow
    2))).add ((hasDerivAt_const t (18 : ℝ)).mul dl)).add ((hasDerivAt_const t (32 : ℝ)).mul
    (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((-2) : ℝ)).mul dl).mul d1))).mul
    d011)
  have dt4 :=
    (((hasDerivAt_const t ((-6) : ℝ)).mul ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_const t
    (2 : ℝ)).mul dl))).mul d0001)
  have dt5 :=
    (((hasDerivAt_const t (6 : ℝ)).mul (((hasDerivAt_const t (39 : ℝ)).add ((hasDerivAt_const t (6
    : ℝ)).mul dl)).add ((hasDerivAt_const t (16 : ℝ)).mul d1))).mul d0011)
  have dt6 :=
    (((hasDerivAt_const t ((-6) : ℝ)).mul (((hasDerivAt_const t ((-15) : ℝ)).add dl).add
    ((hasDerivAt_const t ((-8) : ℝ)).mul d1))).mul d0101)
  have dt7 :=
    (((hasDerivAt_const t ((-6) : ℝ)).mul ((hasDerivAt_const t (15 : ℝ)).add ((hasDerivAt_const t
    (14 : ℝ)).mul dl))).mul d0111)
  have dt8 :=
    ((hasDerivAt_const t (12 : ℝ)).mul d00001)
  have dt9 :=
    ((hasDerivAt_const t (168 : ℝ)).mul d00011)
  have dt10 :=
    ((hasDerivAt_const t (108 : ℝ)).mul d00101)
  have dt11 :=
    ((hasDerivAt_const t ((-78) : ℝ)).mul d00111)
  have dt12 :=
    ((hasDerivAt_const t (54 : ℝ)).mul d01001)
  have dt13 :=
    ((hasDerivAt_const t ((-6) : ℝ)).mul d01011)
  have dt14 :=
    ((hasDerivAt_const t (48 : ℝ)).mul d01101)
  have dt15 :=
    ((hasDerivAt_const t (126 : ℝ)).mul d01111)
  unfold i2P2UUPrimitive
  refine
    (((((((((((((((dt0.add dt1).add dt2).add dt3).add dt4).add dt5).add dt6).add dt7).add dt8).add
    dt9).add dt10).add dt11).add dt12).add dt13).add dt14).add dt15).congr_deriv ?_
  simp only [kernel_zero, kernel_one, hpl_nil, mul_one]
  rw [i2P2UUOuterKernel_eq, i2P2UUD0, i2P2UUD1, i2P2UUD2, i2P2UUB2, i2P2UUB1, i2P2UUB0,
    i2P2UUCrossValue, ← Li_two, ← Li_three, ← hpl_zero_one ht, ← hpl_zero_zero_one ht]
  have eL : log (1 - t) = -hpl [one] t := by rw [hpl_one ht, neg_neg]
  rw [eL]
  have e11 : hpl [one, one] t =
    ((1 / 2) * (hpl [one] t) ^ 2) := by
    have h := hpl_mul_hpl [one] [one] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 2) * h
  have e111 : hpl [one, one, one] t =
    ((1 / 6) * (hpl [one] t) ^ 3) := by
    have h := hpl_mul_hpl [one] [one, one] ht
    simp [shuffle_cons_cons, e11] at h
    linear_combination (-1 / 3) * h
  have e1111 : hpl [one, one, one, one] t =
    ((1 / 24) * (hpl [one] t) ^ 4) := by
    have h := hpl_mul_hpl [one] [one, one, one] ht
    simp [shuffle_cons_cons, e111] at h
    linear_combination (-1 / 4) * h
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
  have e1011 : hpl [one, zero, one, one] t =
    (((-3) * hpl [zero, one, one, one] t) + (hpl [zero, one, one] t * hpl [one] t)) := by
    have h := hpl_mul_hpl [one] [zero, one, one] ht
    simp [shuffle_cons_cons] at h
    linear_combination (-1 / 1) * h
  have e1101 : hpl [one, one, zero, one] t =
    (((3 * hpl [zero, one, one, one] t) + (((1 / 2) * hpl [zero, one] t) * (hpl [one] t) ^ 2)) +
    (((-2) * hpl [zero, one, one] t) * hpl [one] t)) := by
    have h := hpl_mul_hpl [one] [one, zero, one] ht
    simp [shuffle_cons_cons, e101, e1011] at h
    linear_combination (-1 / 2) * h
  simp only [e11, e111, e1111, e101, e1001, e1011, e1101]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, i2P2UUD0, a, b]
  field_simp [ht0, ht1]
  have h := hpl_mul_hpl [zero, one] [zero, one] ht
  simp [shuffle_cons_cons] at h
  linear_combination (-27648) * h

end QED.ThreeLoopD
