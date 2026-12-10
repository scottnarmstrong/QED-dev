/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactLogSquare

/-!
# Set (e), master I₄: checked finite parts for two logarithmic factors

The determinant of the affine quotient and its value at the pole
select the finite-part formula. Polarization then computes the
product of two logarithms.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Checked finite part of a squared ratio logarithm integrated over a simple pole. -/
def i4ExactLogSqRatioValue (a b c d k e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let det ← (b.mul c).subChecked (a.mul d)
  let oDet ← det.sign
  let oD ← d.sign
  if oDet = .eq then
    let u := if oD = .eq then a.div c else b.div d
    let v ← e.subChecked k
    return .mul (.pow (.logarithm u) 2) (.logarithm v)
  else
    if oD = .eq then
      let n ← a.addChecked (b.mul k)
      i4ExactLogSqValue a b c d (n.div c) e s
    else
      let q ← c.addChecked (d.mul k)
      let oQ ← q.sign
      let R ← i4ExactLogSqValue a b c d (b.div d) e s
      if oQ = .eq then return .sub (.constant 0) R else
        let n ← a.addChecked (b.mul k)
        let L ← i4ExactLogSqValue a b c d (n.div q) e s
        return .sub L R

theorem i4_exact_logsq_ratio_value_sound {y : ℝ} (hy : 0 < y)
    {a b c d k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (h : i4ExactLogSqRatioValue a b c d k e s = some F) :
    i4OuterLogSqRatioFinite (a.value y) (b.value y) (c.value y) (d.value y) (k.value y)
      (e.value y) (s.value y) = F.value y := by
  obtain ⟨det, hdet, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨oDet, hoDet, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨oD, hoD, h⟩ := Option.bind_eq_some_iff.mp h
  have hdet' := i4_exact_rational_sign_eq_zero hy hoDet
  rw [i4_exact_rational_sub_checked_value hy hdet,
    i4_exact_rational_value_mul, i4_exact_rational_value_mul] at hdet'
  simp only [i4OuterLogSqRatioFinite, hdet', i4_exact_rational_sign_eq_zero hy hoD]
  by_cases h0 : oDet = .eq
  · rw [ite_eq_left h0] at h ⊢
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h]
    simp only [I4ExactFiniteValue.value, i4_exact_rational_sub_checked_value hy hv]
    split <;> simp_all only [ite_true, ite_false, i4_exact_rational_value_div]
  · rw [ite_eq_right h0] at h ⊢
    by_cases hD : oD = .eq
    · rw [ite_eq_left hD] at h ⊢
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      have h' := i4_exact_logsq_value_sound hy h
      rwa [i4_exact_rational_value_div, i4_exact_rational_add_checked_value hy hn,
        i4_exact_rational_value_mul] at h'
    · rw [ite_eq_right hD] at h ⊢
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨oQ, hoQ, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
      have hq' := i4_exact_rational_add_checked_value hy hq
      rw [i4_exact_rational_value_mul] at hq'
      have hR' := i4_exact_logsq_value_sound hy hR
      rw [i4_exact_rational_value_div] at hR'
      rw [← hq', hR']
      simp only [i4_exact_rational_sign_eq_zero hy hoQ]
      by_cases hQ : oQ = .eq
      · rw [ite_eq_left hQ] at h ⊢
        rw [← Option.some.inj h]
        simp only [I4ExactFiniteValue.value, i4_exact_finite_value_constant,
          Rat.cast_zero, zero_sub]
      · rw [ite_eq_right hQ] at h ⊢
        obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
        have hL' := i4_exact_logsq_value_sound hy hL
        rw [i4_exact_rational_value_div, i4_exact_rational_add_checked_value hy hn,
          i4_exact_rational_value_mul] at hL'
        rw [hL', ← Option.some.inj h]
        rfl

/-- Checked sign of an affine factor on the designated side of the endpoint. -/
def i4ExactBoundarySign (a e s : I4ExactRational) : Option I4ExactRational := do
  let A ← i4ExactAffineData a.neg (.constant 1) e s
  let o ← A.lead.sign
  return .constant (if o = .gt then 1 else -1)

theorem i4_exact_boundary_sign_sound {y : ℝ} (hy : 0 < y)
    {a e s A : I4ExactRational} (h : i4ExactBoundarySign a e s = some A) :
    i4OuterBoundarySign (a.value y) (e.value y) (s.value y) = A.value y := by
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hD'⟩ := i4_exact_affine_data_value hy hD
  rw [i4_exact_rational_value_neg, i4_exact_rational_value_constant, Rat.cast_one] at hD'
  rw [i4OuterBoundarySign, hD', ← Option.some.inj h]
  simp only [i4_exact_rational_sign_gt_zero hy ho]
  split <;> simp_all only [ite_true, ite_false, i4_exact_rational_value_constant, Rat.cast_one,
    Rat.cast_neg]

/-- Checked finite part of a product of two affine logarithms over a simple pole. -/
def i4ExactLogProductPoleValue (a b k e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let A ← i4ExactBoundarySign a e s
  let B ← i4ExactBoundarySign b e s
  let Aa := A.neg.mul a
  let Bb := B.neg.mul b
  let L ← i4ExactLogSqRatioValue Aa A (.constant 1) (.constant 0) k e s
  let R ← i4ExactLogSqRatioValue Bb B (.constant 1) (.constant 0) k e s
  let M ← i4ExactLogSqRatioValue Aa A Bb B k e s
  return .mul (.constant (1 / 2)) (.sub (.add L R) M)

theorem i4_exact_log_product_pole_value_sound {y : ℝ} (hy : 0 < y)
    {a b k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (h : i4ExactLogProductPoleValue a b k e s = some F) :
    i4OuterLogProductPoleFinite (a.value y) (b.value y) (k.value y) (e.value y) (s.value y) =
      F.value y := by
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
  have hL' := i4_exact_logsq_ratio_value_sound hy hL
  have hR' := i4_exact_logsq_ratio_value_sound hy hR
  have hM' := i4_exact_logsq_ratio_value_sound hy hM
  simp only [i4_exact_rational_value_mul, i4_exact_rational_value_neg,
    i4_exact_rational_value_constant, Rat.cast_one, Rat.cast_zero] at hL' hR' hM'
  rw [i4OuterLogProductPoleFinite, i4_exact_boundary_sign_sound hy hA,
    i4_exact_boundary_sign_sound hy hB, hL', hR', hM', ← Option.some.inj h]
  simp [I4ExactFiniteValue.value, I4ExactFiniteValue.constant, i4_exact_rational_value_constant]

end QED.ThreeLoopE

end
