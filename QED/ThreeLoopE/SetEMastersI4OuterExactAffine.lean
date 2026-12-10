/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRational
public import QED.ThreeLoopE.SetEMastersI4P1OuterRatioFinite

/-!
# Set (e), master I₄: checked affine endpoint data

Checked arithmetic and sign tests compute the order and leading
coefficient of each punctured affine quotient. These are the
quantities used by the finite-part formulas.
-/

@[expose] public section

namespace QED.ThreeLoopE

namespace I4ExactRational

/-- Addition with a check that both denominators have strict sign. -/
def addChecked (a b : I4ExactRational) : Option I4ExactRational :=
  if a.denominatorTest && b.denominatorTest then some (a.add b) else none

/-- Subtraction with a check that both denominators have strict sign. -/
def subChecked (a b : I4ExactRational) : Option I4ExactRational := a.addChecked b.neg

/-- The sign when the coefficient tests identify it throughout the positive chart. -/
def sign (a : I4ExactRational) : Option Ordering :=
  if a.zeroTest then some .eq else if a.positiveTest then some .gt
  else if a.negativeTest then some .lt else none

end I4ExactRational

theorem i4_exact_rational_add_checked_value {y : ℝ} (hy : 0 < y)
    {a b c : I4ExactRational} (h : a.addChecked b = some c) :
    c.value y = a.value y + b.value y := by
  unfold I4ExactRational.addChecked at h
  split at h
  · rename_i hAB
    obtain ⟨ha, hb⟩ : a.denominatorTest = true ∧ b.denominatorTest = true := by
      simpa only [Bool.and_eq_true] using hAB
    exact (congrArg (fun q : I4ExactRational => q.value y) (Option.some.inj h).symm).trans
      (i4_exact_rational_value_add hy ha hb)
  · cases h

theorem i4_exact_rational_sub_checked_value {y : ℝ} (hy : 0 < y)
    {a b c : I4ExactRational} (h : a.subChecked b = some c) :
    c.value y = a.value y - b.value y := by
  rw [show c.value y = a.value y + b.neg.value y from i4_exact_rational_add_checked_value hy h,
    i4_exact_rational_value_neg, sub_eq_add_neg]

theorem i4_exact_rational_sign_value {y : ℝ} (hy : 0 < y)
    {a : I4ExactRational} {o : Ordering} (h : a.sign = some o) :
    match (generalizing := false) o with
    | .lt => a.value y < 0
    | .eq => a.value y = 0
    | .gt => 0 < a.value y := by
  unfold I4ExactRational.sign at h
  split at h
  · rename_i hz
    rw [← Option.some.inj h]
    exact i4_exact_rational_value_zero a y hz
  · split at h
    · rename_i hp
      rw [← Option.some.inj h]
      exact i4_exact_rational_value_positive hy hp
    · split at h
      · rename_i hn
        rw [← Option.some.inj h]
        exact i4_exact_rational_value_negative hy hn
      · cases h

theorem i4_exact_rational_sign_eq_zero {y : ℝ} (hy : 0 < y)
    {a : I4ExactRational} {o : Ordering} (h : a.sign = some o) : a.value y = 0 ↔ o = .eq := by
  have he := i4_exact_rational_sign_value hy h
  cases o with
  | eq => simp [he]
  | lt => exact ⟨fun h => he.ne h |>.elim, by simp⟩
  | gt => exact ⟨fun h => he.ne' h |>.elim, by simp⟩

theorem i4_exact_rational_sign_lt_zero {y : ℝ} (hy : 0 < y)
    {a : I4ExactRational} {o : Ordering} (h : a.sign = some o) : a.value y < 0 ↔ o = .lt := by
  have he := i4_exact_rational_sign_value hy h
  cases o with
  | lt => simp [he]
  | eq => simp [he]
  | gt => exact ⟨fun h => lt_asymm h he |>.elim, by simp⟩

theorem i4_exact_rational_sign_gt_zero {y : ℝ} (hy : 0 < y)
    {a : I4ExactRational} {o : Ordering} (h : a.sign = some o) : 0 < a.value y ↔ o = .gt := by
  have he := i4_exact_rational_sign_value hy h
  cases o with
  | lt => exact ⟨fun h => lt_asymm h he |>.elim, by simp⟩
  | eq => simp [he]
  | gt => simp [he]

/-- The local order and rational leading coefficient at a punctured endpoint. -/
structure I4ExactAffineData where
  order : ℤ
  lead : I4ExactRational

/-- Checked order and leading coefficient of an affine function. -/
def i4ExactAffineData (a b e s : I4ExactRational) : Option I4ExactAffineData := do
  let m ← a.addChecked (b.mul e)
  let sm ← m.sign
  let sb ← b.sign
  return if sm = .eq then ⟨if sb = .eq then 0 else 1, b.mul s⟩ else ⟨0, m⟩

theorem i4_exact_affine_data_value {y : ℝ} (hy : 0 < y)
    {a b e s : I4ExactRational} {D : I4ExactAffineData}
    (h : i4ExactAffineData a b e s = some D) :
    i4OuterAffineOrder (a.value y) (b.value y) (e.value y) = D.order ∧
      i4OuterAffineLead (a.value y) (b.value y) (e.value y) (s.value y) = D.lead.value y := by
  unfold i4ExactAffineData at h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sm, hsm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sb, hsb, h⟩ := Option.bind_eq_some_iff.mp h
  have hD : D = if sm = .eq then ⟨if sb = .eq then 0 else 1, b.mul s⟩ else ⟨0, m⟩ :=
    (Option.some.inj h).symm
  have he : a.value y + b.value y * e.value y = m.value y := by
    rw [i4_exact_rational_add_checked_value hy hm, i4_exact_rational_value_mul]
  have h₀ := i4_exact_rational_sign_eq_zero hy hsm
  have h₁ := i4_exact_rational_sign_eq_zero hy hsb
  rw [hD]
  by_cases hh : sm = .eq
  · simp only [i4OuterAffineOrder, i4OuterAffineLead, he, h₀, hh, ite_true, and_true,
      i4_exact_rational_value_mul]
    by_cases h : sb = .eq
    · simp [h, h₁.mpr h]
    · have hB : b.value y ≠ 0 := fun h' => h (h₁.mp h')
      simp [h, hB]
  · simp [i4OuterAffineOrder, i4OuterAffineLead, he, h₀, hh]

/-- Checked order and leading coefficient of a quotient of two affine functions. -/
def i4ExactRatioData (a b c d e s : I4ExactRational) : Option I4ExactAffineData := do
  let A ← i4ExactAffineData a b e s
  let B ← i4ExactAffineData c d e s
  return ⟨A.order - B.order, A.lead.div B.lead⟩

theorem i4_exact_ratio_data_value {y : ℝ} (hy : 0 < y)
    {a b c d e s : I4ExactRational} {D : I4ExactAffineData}
    (h : i4ExactRatioData a b c d e s = some D) :
    i4OuterRatioOrder (a.value y) (b.value y) (c.value y) (d.value y) (e.value y) = D.order ∧
      i4OuterRatioLead (a.value y) (b.value y) (c.value y) (d.value y) (e.value y) (s.value y) =
        D.lead.value y := by
  unfold i4ExactRatioData at h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  have hD : D = ⟨A.order - B.order, A.lead.div B.lead⟩ := (Option.some.inj h).symm
  obtain ⟨hO, hL⟩ := i4_exact_affine_data_value hy hA
  obtain ⟨hO', hL'⟩ := i4_exact_affine_data_value hy hB
  simp only [i4OuterRatioOrder, i4OuterRatioLead, hD, hO, hL, hO', hL',
    i4_exact_rational_value_div, and_self]

end QED.ThreeLoopE

end
