/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPoles
import Mathlib.Tactic.FieldSimp

/-!
# The prefactor `lkPf` as coefficients of the common table

The residues `lkPf 0`, `lkPf 1`, their sum, and the double pole `lkPf 2` divided by the difference
of `lkTb` and a letter, for the letters of `T(11,10;1)` and `T(12,10;3)`. The coefficients of the
second list of rows are the opposite ones (`i1IdCoef_opp`).
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {h D k u : ℝ}

/-- The product of the double pole with a quotient of differences. -/
theorem lkPf_quot (a x y : ℝ) : a * (x / y) = a / y * x := by ring

/-- Coefficients that agree up to the sign. -/
theorem i1IdCoef_opp (h D k u : ℝ) :
    i1IdCoef h D k u 60 = -i1IdCoef h D k u 50 ∧ i1IdCoef h D k u 61 = -i1IdCoef h D k u 52 ∧
    i1IdCoef h D k u 63 = -i1IdCoef h D k u 57 ∧ i1IdCoef h D k u 21 = -i1IdCoef h D k u 22 ∧
    i1IdCoef h D k u 62 = -i1IdCoef h D k u 46 ∧ i1IdCoef h D k u 48 = -i1IdCoef h D k u 59 ∧
    i1IdCoef h D k u 20 = -i1IdCoef h D k u 19 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> exact (neg_neg _).symm

/-- The residues. -/
theorem lkPf_res (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) : lkPf u h D k 0 = -i1IdCoef h D k u 50 ∧
      lkPf u h D k 1 = -i1IdCoef h D k u 52 ∧
      lkPf u h D k 0 + lkPf u h D k 1 = i1IdCoef h D k u 57 := by
  have hS : 0 < h + D + k := by linarith
  have hW : 0 < h + D + u * k := by positivity
  have hE : 0 < h + u * (D + k) := by positivity
  have e1 : u * k + h + D = h + D + u * k := by ring
  have e2 := (i1Id_den_forms h D k u).1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lkPf, lkKap, i1IdCoef, i1IdC50, i1IdC52, i1IdC57, e1, e2, ← add_assoc h D k] <;>
    field_simp <;> ring

/-- The double pole, divided by the difference with the letters
`0`, `1`, `(h + D + k) / h`, `lkQ / (h (h + D + k))`, `h / (h + u (D + k))`,
`(h + D + k) / (h + u (D + k))`. -/
theorem lkPf_dbl (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (n3 : u * ((h + D) * (D + k)) - h * k ≠ 0)
    (n19 : u * ((h + D) * (D + k)) + h * D ≠ 0) :
    lkPf u h D k 2 * (lkTb h D)⁻¹ = -i1IdCoef h D k u 22 ∧
    lkPf u h D k 2 / (lkTb h D - 0) = -i1IdCoef h D k u 22 ∧
    lkPf u h D k 2 / (lkTb h D - 1) = -i1IdCoef h D k u 46 ∧
    lkPf u h D k 2 / (lkTb h D - (h + (D + k)) / h) = -i1IdCoef h D k u 19 ∧
    lkPf u h D k 2 / (lkTb h D - lkQ h D k / (h * (h + (D + k)))) = -i1IdCoef h D k u 59 ∧
    lkPf u h D k 2 / (lkTb h D - h / (h + u * (D + k))) = -i1IdCoef h D k u 55 ∧
    lkPf u h D k 2 / (lkTb h D - (h + (D + k)) / (h + u * (D + k))) = -i1IdCoef h D k u 38 := by
  have hS : 0 < h + D + k := by linarith
  have hE : 0 < h + u * (D + k) := by positivity
  obtain ⟨e2, e3, -, -, -, -, -, e8, -⟩ := i1Id_den_forms h D k u
  have d1 : lkTb h D - 1 = D / h := by simp only [lkTb]; field_simp; ring
  have d2 : lkTb h D - (h + D + k) / h = -(k / h) := by simp only [lkTb]; field_simp; ring
  have d3 : lkTb h D - lkQ h D k / (h * (h + D + k)) = -(k / (h + D + k)) := by
    simp only [lkTb, lkQ]; field_simp; ring
  have d6 : lkTb h D - h / (h + u * (D + k)) =
      (u * ((h + D) * (D + k)) + h * D) / (h * (h + u * (D + k))) := by
    simp only [lkTb]; field_simp; ring
  have d7 : lkTb h D - (h + D + k) / (h + u * (D + k)) =
      (u * ((h + D) * (D + k)) - h * k) / (h * (h + u * (D + k))) := by
    simp only [lkTb]; field_simp; ring
  simp only [← add_assoc h D k, sub_zero, d1, d2, d3, d6, d7]
  obtain ⟨E3, h3⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  obtain ⟨E8, h8⟩ : ∃ E, E = u * ((h + D) * (D + k)) + h * D := ⟨_, rfl⟩
  rw [← h3] at n3
  rw [← h8] at n19
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lkPf, lkKap, lkTb, i1IdCoef, i1IdC22, i1IdC46, i1IdC19, i1IdC59, i1IdC55, i1IdC38,
      e2, e3, e8, ← h3, ← h8, ← add_assoc h D k] <;>
    field_simp

end QED.ThreeLoopE

end
