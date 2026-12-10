/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterCombine

/-!
# Set (e), master I₄: sector values of the bounded section

On the half ray, each time an endpoint leaves the boundary of the unit
interval, it contributes a logarithmic correction to the first moment.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- The open intervals on which the bounded section has a fixed formula. -/
def i4OuterSectorSet (j : I4OuterSector) (z : ℝ) : Set ℝ :=
  match j with
  | .low => Ioo 0 z
  | .mid => Ioo z (1 - z)
  | .high => Ioo (1 - z) 1

/-- The first moment correction caused by an endpoint in the unit interval. -/
noncomputable def i4OuterSectionAdjust (a p : ℝ) : ℝ :=
  a / p * (log a - log p) - (1 - a / p) * (log (p - a) - log p)

private theorem i4_outer_adjust_eq {a p : ℝ} (ha : a ≠ 0) (hp : p ≠ 0) (hap : p ≠ a) :
    i4OuterSectionAdjust a p =
      a / p * log (a / p) - (1 - a / p) * log (1 - a / p) := by
  have he : 1 - a / p = (p - a) / p := by
    field_simp
  have h : log (1 - a / p) = log (p - a) - log p := by
    rw [he, log_div (sub_ne_zero.mpr hap) hp]
  rw [i4OuterSectionAdjust, ← h, log_div ha hp]

theorem i4_outer_sector_mem_unit (j : I4OuterSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1/2)) (h : p ∈ i4OuterSectorSet j z) : p ∈ Ioo 0 1 := by
  cases j
  · have h' : p ∈ Ioo 0 z := h
    exact ⟨h'.1, h'.2.trans (by linarith [hz.2])⟩
  · have h' : p ∈ Ioo z (1 - z) := h
    exact ⟨hz.1.trans h'.1, h'.2.trans (sub_lt_self _ hz.1)⟩
  · have h' : p ∈ Ioo (1 - z) 1 := h
    exact ⟨(show 0 < 1 - z by linarith [hz.2]).trans h'.1, h'.2⟩

theorem i4_outer_section_data (j : I4OuterSector) {z p : ℝ} (hz : z ∈ Ioo 0 (1/2))
    (h : p ∈ i4OuterSectorSet j z) :
    let lo := max 0 (1 - (1 - z) / p)
    let hi := min 1 (z / p)
    hi - lo = i4OuterWidth j z p ∧
    i4P2SectionLog lo hi = -2 * i4OuterWidth j z p +
      (if j = .low then 0 else i4OuterSectionAdjust z p) +
      (if j = .high then i4OuterSectionAdjust (1 - z) p else 0) := by
  have hp := (i4_outer_sector_mem_unit j hz h).1
  have hzc : z < 1 - z := by linarith [hz.2]
  have hc : 0 < 1 - z := hz.1.trans hzc
  dsimp only
  cases j
  · have h' : p ∈ Ioo 0 z := h
    have h₁ : 1 ≤ z / p := (le_div_iff₀ hp).2 (by simpa using h'.2.le)
    have h₂ : 1 ≤ (1 - z) / p := (le_div_iff₀ hp).2
      (by simpa using (h'.2.trans hzc).le)
    rw [min_eq_left h₁, max_eq_left (sub_nonpos.mpr h₂)]
    norm_num [i4OuterWidth, i4P2SectionLog, i4P2LogPrim]
  · have h' : p ∈ Ioo z (1 - z) := h
    have h₁ : z / p ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h'.1.le)
    have h₂ : 1 ≤ (1 - z) / p := (le_div_iff₀ hp).2 (by simpa using h'.2.le)
    rw [min_eq_right h₁, max_eq_left (sub_nonpos.mpr h₂)]
    simp only [i4OuterWidth, sub_zero, true_and, reduceCtorEq, ite_false, add_zero]
    rw [i4_outer_adjust_eq hz.1.ne' hp.ne' h'.1.ne']
    simp only [i4P2SectionLog, i4P2LogPrim, zero_mul, sub_zero, log_one, one_mul, zero_sub]
    ring
  · have h' : p ∈ Ioo (1 - z) 1 := h
    have h₁ : z / p ≤ 1 := (div_le_iff₀ hp).2 (by simpa using (hzc.trans h'.1).le)
    have h₂ : (1 - z) / p ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h'.1.le)
    have hw : z / p - (1 - (1 - z) / p) = (1 - p) / p := by
      field_simp
      ring
    rw [min_eq_right h₁, max_eq_right (sub_nonneg.mpr h₂)]
    refine ⟨hw, ?_⟩
    simp only [i4OuterWidth, reduceCtorEq, ite_false, ite_true]
    rw [i4_outer_adjust_eq hz.1.ne' hp.ne' (hzc.trans h'.1).ne',
      i4_outer_adjust_eq hc.ne' hp.ne' h'.1.ne', ← hw]
    simp only [i4P2SectionLog, i4P2LogPrim, sub_sub_cancel]
    ring

end QED.ThreeLoopE

end
