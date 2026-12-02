/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2LLHPL

/-!
# An antiderivative for the squared log-ratio moment

Rational integration by parts and the HPL shuffle identities give the
primitive in terms of words of length at most five. The formula groups the
terms containing the leading-letter logarithm (H(1)) together and uses
words without trailing zeros for the remaining functions.
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The elementary part of the HPL antiderivative. -/
noncomputable def i2P2LLPrimitiveElementary (a b t : ℝ) : ℝ :=
  ((((log t) ^ 3 + (3 * (log t) ^ 2)) + (6 * log t)) + (((-3 / 2) * log t) * b)) + (t *
  (((((((((-6) + (4 * log t)) + (5 * (log t) ^ 2)) + ((-3 / 2) * b)) + ((-1 / 3) * (log t) ^ 4)) +
  ((3 / 2) * a)) + (log t * b)) + (((1 / 2) * log t) * a)) + (((1 / 2) * b) * (log t) ^ 2)))

/-- The leading part of the HPL antiderivative. -/
noncomputable def i2P2LLPrimitiveLeading (a b t : ℝ) : ℝ :=
  ((((((((((8 + ((-1) * b)) + ((-2) * a)) + (2 * (log t) ^ 2)) + (4 * log t)) + ((2 / 3) * (log t)
  ^ 4)) + ((4 / 3) * (log t) ^ 3)) + (((-1) * log t) * a)) + (((-1) * b) * (log t) ^ 2)) + (((-2)
  * log t) * b)) + (t * (((((((-2) + (log t) ^ 2) + ((1 / 2) * a)) + (2 * log t)) + ((-1 / 2) *
  b)) + ((-1 / 3) * (log t) ^ 3)) + (((1 / 2) * log t) * b)))) + ((t)⁻¹ * (((((((-6) + ((-1) *
  (log t) ^ 3)) + ((-6) * log t)) + ((-3) * (log t) ^ 2)) + ((3 / 2) * a)) + ((3 / 2) * b)) + (((3
  / 2) * log t) * b)))
  + ((((-8) * log t) + (t * ((-4) * log t))) + ((t)⁻¹ * (12 * log t))) * hpl [negOne] t
  + ((((8 + ((-16) * log t)) + ((-8) * (log t) ^ 2)) + (t * (4 + (4 * log t)))) + ((t)⁻¹ * ((-12)
  + (12 * log t)))) * hpl [zero, negOne] t
  + (((32 + (16 * log t)) + (t * (-8))) + ((t)⁻¹ * (-24))) * hpl [zero, zero, negOne] t

/-- The regular part of the HPL antiderivative. -/
noncomputable def i2P2LLPrimitiveRegular (_a b t : ℝ) : ℝ :=
  ((((-12) * log t) + ((-4) * (log t) ^ 2)) + (t * (((-12) * log t) + ((-4) * (log t) ^ 2)))) *
  hpl [negOne] t
  + ((((((-4) + ((-16) * log t)) + ((-4) * (log t) ^ 2)) + ((-2) * (log t) ^ 3)) + (2 * b)) + (log
  t * b)) * hpl [zero, one] t
  + ((12 + ((-4) * log t)) + (t * ((12 + (4 * (log t) ^ 2)) + (16 * log t)))) * hpl [zero, negOne]
  t
  + (16 * log t) * hpl [negOne, one] t
  + (((16 + ((-1) * b)) + (6 * (log t) ^ 2)) + (8 * log t)) * hpl [zero, zero, one] t
  + (16 + (t * ((-24) + ((-8) * log t)))) * hpl [zero, zero, negOne] t
  + ((8 * (log t) ^ 2) + (16 * log t)) * hpl [zero, one, negOne] t
  + (((-16) + (8 * (log t) ^ 2)) + (16 * log t)) * hpl [zero, negOne, one] t
  + ((-8) + ((-12) * log t)) * hpl [zero, zero, zero, one] t
  + ((-32) + ((-24) * log t)) * hpl [zero, zero, one, negOne] t
  + ((-32) + ((-24) * log t)) * hpl [zero, zero, negOne, one] t
  + ((-16) + ((-8) * log t)) * hpl [zero, one, zero, negOne] t
  + 12 * hpl [zero, zero, zero, zero, one] t
  + 24 * hpl [zero, zero, zero, one, negOne] t
  + 24 * hpl [zero, zero, zero, negOne, one] t
  + 8 * hpl [zero, zero, one, zero, negOne] t

/-- The antiderivative, with parameters for the constant and logarithmic terms of X. -/
noncomputable def i2P2LLPrimitive (a b t : ℝ) : ℝ :=
  i2P2LLPrimitiveElementary a b t + hpl [one] t * i2P2LLPrimitiveLeading a b t +
    i2P2LLPrimitiveRegular a b t

theorem hasDerivAt_i2P2LLPrimitive {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2LLPrimitive (12 * zeta3) (2 * π ^ 2 / 3))
      ((1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t) t := by
  let a := 12 * zeta3
  let b := 2 * π ^ 2 / 3
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have htm : 1 + t ≠ 0 := by linarith [ht.1]
  have dt := hasDerivAt_id t
  have dl := hasDerivAt_log ht0
  have d1 := hasDerivAt_hpl_cons one [] ht
  have dm := hasDerivAt_hpl_cons negOne [] ht
  have d01 := hasDerivAt_hpl_cons zero [one] ht
  have d0m := hasDerivAt_hpl_cons zero [negOne] ht
  have dm1 := hasDerivAt_hpl_cons negOne [one] ht
  have d001 := hasDerivAt_hpl_cons zero [zero, one] ht
  have d00m := hasDerivAt_hpl_cons zero [zero, negOne] ht
  have d01m := hasDerivAt_hpl_cons zero [one, negOne] ht
  have d0m1 := hasDerivAt_hpl_cons zero [negOne, one] ht
  have d0001 := hasDerivAt_hpl_cons zero [zero, zero, one] ht
  have d001m := hasDerivAt_hpl_cons zero [zero, one, negOne] ht
  have d00m1 := hasDerivAt_hpl_cons zero [zero, negOne, one] ht
  have d010m := hasDerivAt_hpl_cons zero [one, zero, negOne] ht
  have d00001 := hasDerivAt_hpl_cons zero [zero, zero, zero, one] ht
  have d0001m := hasDerivAt_hpl_cons zero [zero, zero, one, negOne] ht
  have d000m1 := hasDerivAt_hpl_cons zero [zero, zero, negOne, one] ht
  have d0010m := hasDerivAt_hpl_cons zero [zero, one, zero, negOne] ht
  have dp0_0 :=
    (((((dl.pow 3).add ((hasDerivAt_const t (3 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t (6
    : ℝ)).mul dl)).add (((hasDerivAt_const t ((-3 / 2) : ℝ)).mul dl).mul (hasDerivAt_const t (b :
    ℝ)))).add (dt.mul (((((((((hasDerivAt_const t ((-6) : ℝ)).add ((hasDerivAt_const t (4 :
    ℝ)).mul dl)).add ((hasDerivAt_const t (5 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t ((-3
    / 2) : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add ((hasDerivAt_const t ((-1 / 3) : ℝ)).mul
    (dl.pow 4))).add ((hasDerivAt_const t ((3 / 2) : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add
    (dl.mul (hasDerivAt_const t (b : ℝ)))).add (((hasDerivAt_const t ((1 / 2) : ℝ)).mul dl).mul
    (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((1 / 2) : ℝ)).mul (hasDerivAt_const
    t (b : ℝ))).mul (dl.pow 2)))))
  have dp1_0 :=
    ((((((((((((hasDerivAt_const t (8 : ℝ)).add ((hasDerivAt_const t ((-1) : ℝ)).mul
    (hasDerivAt_const t (b : ℝ)))).add ((hasDerivAt_const t ((-2) : ℝ)).mul (hasDerivAt_const t (a
    : ℝ)))).add ((hasDerivAt_const t (2 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t (4 :
    ℝ)).mul dl)).add ((hasDerivAt_const t ((2 / 3) : ℝ)).mul (dl.pow 4))).add ((hasDerivAt_const t
    ((4 / 3) : ℝ)).mul (dl.pow 3))).add (((hasDerivAt_const t ((-1) : ℝ)).mul dl).mul
    (hasDerivAt_const t (a : ℝ)))).add (((hasDerivAt_const t ((-1) : ℝ)).mul (hasDerivAt_const t
    (b : ℝ))).mul (dl.pow 2))).add (((hasDerivAt_const t ((-2) : ℝ)).mul dl).mul (hasDerivAt_const
    t (b : ℝ)))).add (dt.mul (((((((hasDerivAt_const t ((-2) : ℝ)).add (dl.pow 2)).add
    ((hasDerivAt_const t ((1 / 2) : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add ((hasDerivAt_const
    t (2 : ℝ)).mul dl)).add ((hasDerivAt_const t ((-1 / 2) : ℝ)).mul (hasDerivAt_const t (b :
    ℝ)))).add ((hasDerivAt_const t ((-1 / 3) : ℝ)).mul (dl.pow 3))).add (((hasDerivAt_const t ((1
    / 2) : ℝ)).mul dl).mul (hasDerivAt_const t (b : ℝ)))))).add ((dt.inv ht0).mul
    (((((((hasDerivAt_const t ((-6) : ℝ)).add ((hasDerivAt_const t ((-1) : ℝ)).mul (dl.pow
    3))).add ((hasDerivAt_const t ((-6) : ℝ)).mul dl)).add ((hasDerivAt_const t ((-3) : ℝ)).mul
    (dl.pow 2))).add ((hasDerivAt_const t ((3 / 2) : ℝ)).mul (hasDerivAt_const t (a : ℝ)))).add
    ((hasDerivAt_const t ((3 / 2) : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add (((hasDerivAt_const
    t ((3 / 2) : ℝ)).mul dl).mul (hasDerivAt_const t (b : ℝ))))))
  have dp1_1 :=
    (((((hasDerivAt_const t ((-8) : ℝ)).mul dl).add (dt.mul ((hasDerivAt_const t ((-4) : ℝ)).mul
    dl))).add ((dt.inv ht0).mul ((hasDerivAt_const t (12 : ℝ)).mul dl))).mul dm)
  have dp1_2 :=
    ((((((hasDerivAt_const t (8 : ℝ)).add ((hasDerivAt_const t ((-16) : ℝ)).mul dl)).add
    ((hasDerivAt_const t ((-8) : ℝ)).mul (dl.pow 2))).add (dt.mul ((hasDerivAt_const t (4 :
    ℝ)).add ((hasDerivAt_const t (4 : ℝ)).mul dl)))).add ((dt.inv ht0).mul ((hasDerivAt_const t
    ((-12) : ℝ)).add ((hasDerivAt_const t (12 : ℝ)).mul dl)))).mul d0m)
  have dp1_3 :=
    (((((hasDerivAt_const t (32 : ℝ)).add ((hasDerivAt_const t (16 : ℝ)).mul dl)).add (dt.mul
    (hasDerivAt_const t ((-8) : ℝ)))).add ((dt.inv ht0).mul (hasDerivAt_const t ((-24) : ℝ)))).mul
    d00m)
  have dp2_0 :=
    (((((hasDerivAt_const t ((-12) : ℝ)).mul dl).add ((hasDerivAt_const t ((-4) : ℝ)).mul (dl.pow
    2))).add (dt.mul (((hasDerivAt_const t ((-12) : ℝ)).mul dl).add ((hasDerivAt_const t ((-4) :
    ℝ)).mul (dl.pow 2))))).mul dm)
  have dp2_1 :=
    (((((((hasDerivAt_const t ((-4) : ℝ)).add ((hasDerivAt_const t ((-16) : ℝ)).mul dl)).add
    ((hasDerivAt_const t ((-4) : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t ((-2) : ℝ)).mul
    (dl.pow 3))).add ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_const t (b : ℝ)))).add (dl.mul
    (hasDerivAt_const t (b : ℝ)))).mul d01)
  have dp2_2 :=
    ((((hasDerivAt_const t (12 : ℝ)).add ((hasDerivAt_const t ((-4) : ℝ)).mul dl)).add (dt.mul
    (((hasDerivAt_const t (12 : ℝ)).add ((hasDerivAt_const t (4 : ℝ)).mul (dl.pow 2))).add
    ((hasDerivAt_const t (16 : ℝ)).mul dl)))).mul d0m)
  have dp2_3 :=
    (((hasDerivAt_const t (16 : ℝ)).mul dl).mul dm1)
  have dp2_4 :=
    (((((hasDerivAt_const t (16 : ℝ)).add ((hasDerivAt_const t ((-1) : ℝ)).mul (hasDerivAt_const t
    (b : ℝ)))).add ((hasDerivAt_const t (6 : ℝ)).mul (dl.pow 2))).add ((hasDerivAt_const t (8 :
    ℝ)).mul dl)).mul d001)
  have dp2_5 :=
    (((hasDerivAt_const t (16 : ℝ)).add (dt.mul ((hasDerivAt_const t ((-24) : ℝ)).add
    ((hasDerivAt_const t ((-8) : ℝ)).mul dl)))).mul d00m)
  have dp2_6 :=
    ((((hasDerivAt_const t (8 : ℝ)).mul (dl.pow 2)).add ((hasDerivAt_const t (16 : ℝ)).mul
    dl)).mul d01m)
  have dp2_7 :=
    ((((hasDerivAt_const t ((-16) : ℝ)).add ((hasDerivAt_const t (8 : ℝ)).mul (dl.pow 2))).add
    ((hasDerivAt_const t (16 : ℝ)).mul dl)).mul d0m1)
  have dp2_8 :=
    (((hasDerivAt_const t ((-8) : ℝ)).add ((hasDerivAt_const t ((-12) : ℝ)).mul dl)).mul d0001)
  have dp2_9 :=
    (((hasDerivAt_const t ((-32) : ℝ)).add ((hasDerivAt_const t ((-24) : ℝ)).mul dl)).mul d001m)
  have dp2_10 :=
    (((hasDerivAt_const t ((-32) : ℝ)).add ((hasDerivAt_const t ((-24) : ℝ)).mul dl)).mul d00m1)
  have dp2_11 :=
    (((hasDerivAt_const t ((-16) : ℝ)).add ((hasDerivAt_const t ((-8) : ℝ)).mul dl)).mul d010m)
  have dp2_12 :=
    ((hasDerivAt_const t (12 : ℝ)).mul d00001)
  have dp2_13 :=
    ((hasDerivAt_const t (24 : ℝ)).mul d0001m)
  have dp2_14 :=
    ((hasDerivAt_const t (24 : ℝ)).mul d000m1)
  have dp2_15 :=
    ((hasDerivAt_const t (8 : ℝ)).mul d0010m)
  unfold i2P2LLPrimitive i2P2LLPrimitiveElementary i2P2LLPrimitiveLeading
    i2P2LLPrimitiveRegular
  refine
    (((dp0_0.add (d1.mul (((dp1_0.add dp1_1).add dp1_2).add dp1_3))).add (((((((((((((((dp2_0.add
    dp2_1).add dp2_2).add dp2_3).add dp2_4).add dp2_5).add dp2_6).add dp2_7).add dp2_8).add
    dp2_9).add dp2_10).add dp2_11).add dp2_12).add dp2_13).add dp2_14).add dp2_15))).congr_deriv
    ?_
  simp only [id_eq, kernel_zero, kernel_one, kernel_negOne, hpl_nil, mul_one]
  rw [show (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t =
      ((1 + t) / (t * (1 - t)) * i2P1FI t) * i2P2X t by ring,
    i2P2ll_kernel_eq_hpl ht, i2P2X_eq_hpl ht, hpl_zero,
    hpl_of_allZero (w := [zero, zero, zero]) (by simp)]
  have hs1 := hpl_mul_hpl [one] [negOne] ht
  have hs2 := hpl_mul_hpl [one] [zero, negOne] ht
  have hs3 := hpl_mul_hpl [zero] [zero, negOne] ht
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_singleton, hpl_zero] at hs1 hs2 hs3
  have e1 : hpl [one, negOne] t = hpl [one] t * hpl [negOne] t - hpl [negOne, one] t := by
    linarith
  have e2 : hpl [one, zero, negOne] t = hpl [one] t * hpl [zero, negOne] t -
      hpl [zero, one, negOne] t - hpl [zero, negOne, one] t := by
    linarith
  have e3 : hpl [zero, negOne, zero] t =
      log t * hpl [zero, negOne] t - 2 * hpl [zero, zero, negOne] t := by
    linarith
  simp only [e1, e2, e3]
  norm_num [List.length, Nat.factorial]
  dsimp only [a, b]
  field_simp [ht0, ht1, htm]
  ring

end QED.ThreeLoopD
