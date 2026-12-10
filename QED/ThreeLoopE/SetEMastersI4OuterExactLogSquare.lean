/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRatioValue

/-!
# Set (e), master I₄: checked log-square branch values

The branch of the log-square primitive is determined by the sign of
the pole or of the leading term of the affine quotient minus the
pole. The selected branch is evaluated by the ratio finite-part
formulas.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Checked finite part of the log-square primitive. -/
def i4ExactLogSqValue (a b c d k e s : I4ExactRational) : Option I4ExactFiniteValue := do
  let L ← i4ExactRatioLogValue a b c d e s
  let ok ← k.sign
  if ok = .eq then return .mul (.constant (1 / 3)) (.pow L 3) else
    let kc := k.mul c
    let kd := k.mul d
    let A ← a.subChecked kc
    let B ← b.subChecked kd
    let R ← i4ExactRatioData A B c d e s
    let o ← R.lead.sign
    if ok = .lt ∨ o = .lt then
      let M ← i4ExactRatioLogValue A.neg B.neg kc kd e s
      let D ← i4ExactRatioDilogValue a b kc kd e s
      let T ← i4ExactRatioTrilogValue a b kc kd e s
      return .sub (.add (.mul (.pow L 2) M) (.mul (.constant 2) (.mul L D))) (.mul (.constant 2) T)
    else
      let M ← i4ExactRatioLogValue A B a b e s
      let D ← i4ExactRatioDilogValue kc kd a b e s
      let T ← i4ExactRatioTrilogValue kc kd a b e s
      return .sub (.sub (.add (.mul (.constant (1 / 3)) (.pow L 3)) (.mul (.pow L 2) M))
        (.mul (.constant 2) (.mul L D))) (.mul (.constant 2) T)

theorem i4_exact_logsq_value_sound {y : ℝ} (hy : 0 < y)
    {a b c d k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (h : i4ExactLogSqValue a b c d k e s = some F) :
    i4OuterLogSqFinite (a.value y) (b.value y) (c.value y) (d.value y) (k.value y)
      (e.value y) (s.value y) = F.value y := by
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨oK, hK, h⟩ := Option.bind_eq_some_iff.mp h
  have hL' := i4_exact_ratio_log_value_sound hy hL
  have hk := i4_exact_rational_sign_eq_zero hy hK
  simp only [i4OuterLogSqFinite, hL', hk]
  by_cases h0 : oK = .eq
  · rw [ite_eq_left h0] at h ⊢
    rw [← Option.some.inj h]
    simp [I4ExactFiniteValue.value, I4ExactFiniteValue.constant,
        i4_exact_rational_value_constant]
  · rw [ite_eq_right h0] at h ⊢
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    have hA' : A.value y = a.value y - k.value y * c.value y := by
      rw [i4_exact_rational_sub_checked_value hy hA, i4_exact_rational_value_mul]
    have hB' : B.value y = b.value y - k.value y * d.value y := by
      rw [i4_exact_rational_sub_checked_value hy hB, i4_exact_rational_value_mul]
    obtain ⟨_, hR'⟩ := i4_exact_ratio_data_value hy hR
    have hBranch : k.value y < 0 ∨
        i4OuterRatioLead (a.value y - k.value y * c.value y)
          (b.value y - k.value y * d.value y) (c.value y) (d.value y) (e.value y) (s.value y) < 0
        ↔ oK = .lt ∨ o = .lt := by
      rw [← hA', ← hB', hR', i4_exact_rational_sign_lt_zero hy hK,
        i4_exact_rational_sign_lt_zero hy ho]
    simp only [hBranch]
    by_cases hsmall : oK = .lt ∨ o = .lt
    · rw [ite_eq_left hsmall] at h ⊢
      obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      have hA'' : A.neg.value y = k.value y * c.value y - a.value y := by
        rw [i4_exact_rational_value_neg, hA', neg_sub]
      have hB'' : B.neg.value y = k.value y * d.value y - b.value y := by
        rw [i4_exact_rational_value_neg, hB', neg_sub]
      have hM' := i4_exact_ratio_log_value_sound hy hM
      have hD' := i4_exact_ratio_dilog_value_sound hy hD
      have hT' := i4_exact_ratio_trilog_value_sound hy hT
      rw [hA'', hB'', i4_exact_rational_value_mul, i4_exact_rational_value_mul] at hM'
      rw [i4_exact_rational_value_mul, i4_exact_rational_value_mul] at hD' hT'
      rw [hM', hD', hT', ← Option.some.inj h]
      simp [I4ExactFiniteValue.value, I4ExactFiniteValue.constant,
        i4_exact_rational_value_constant]
    · rw [ite_eq_right hsmall] at h ⊢
      obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      have hM' := i4_exact_ratio_log_value_sound hy hM
      have hD' := i4_exact_ratio_dilog_value_sound hy hD
      have hT' := i4_exact_ratio_trilog_value_sound hy hT
      rw [hA', hB'] at hM'
      rw [i4_exact_rational_value_mul, i4_exact_rational_value_mul] at hD' hT'
      rw [hM', hD', hT', ← Option.some.inj h]
      simp [I4ExactFiniteValue.value, I4ExactFiniteValue.constant,
        i4_exact_rational_value_constant]

end QED.ThreeLoopE

end
