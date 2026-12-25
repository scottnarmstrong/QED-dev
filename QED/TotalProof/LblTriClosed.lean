/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import Mathlib.Tactic.FieldSimp
import QED.TotalProof.LblTriLin
import QED.TotalProof.LblTriSqA
import QED.TotalProof.LblTriSqB
import QED.TotalProof.LblTriSqC

/-!
# The six closed forms of the integrals over the Feynman variables

`integral_scaleP, …, integral_scaleU`: the integrals of the functions `scaleP, …, scaleU` over the
triangle are the closed forms `closedP, …, closedU` of `LblConstDefs`, for every shape without a
right angle. Each integrand is a combination of the eight integrals of `LblTriLin`, `LblTriSqA`,
`LblTriSqB`, `LblTriSqC`; the terms with `formB` integrate to zero. The coefficients are compared
one at a time (`co_*`).
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

private theorem formA_eq (s₁ s₂ s₃ x y : ℝ) : formA s₁ s₂ s₃ x y = triD s₁ s₂ s₃ x y := rfl

private theorem formB_eq (s₁ s₂ x y : ℝ) : formB s₁ s₂ x y = triD (s₁ + s₂) s₁ s₂ x y := by
  unfold formB triD; ring

private theorem triPhi_eq {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    triPhi s₁ s₂ s₃ = triJ s₁ s₂ s₃ 0 0 := by
  have h := setIntegral_tri_interval (integrableOn_div_triD h₁ h₂ h₃ (f := fun _ => 1)
    continuous_const)
  unfold triPhi triJ
  simp only [pow_zero, mul_one]
  exact h.symm

section Linear

variable {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}

private theorem lin_two (i₁ : IntegrableOn f₁ tri) (i₂ : IntegrableOn f₂ tri) (a₁ a₂ : ℝ) :
    ∫ v in tri, (a₁ * f₁ v + a₂ * f₂ v) = a₁ * (∫ v in tri, f₁ v) + a₂ * ∫ v in tri, f₂ v := by
  rw [integral_add (i₁.const_mul a₁) (i₂.const_mul a₂), integral_const_mul, integral_const_mul]

private theorem lin_three (i₁ : IntegrableOn f₁ tri) (i₂ : IntegrableOn f₂ tri)
    (i₃ : IntegrableOn f₃ tri) (a₁ a₂ a₃ : ℝ) :
    ∫ v in tri, (a₁ * f₁ v + a₂ * f₂ v + a₃ * f₃ v) =
      a₁ * (∫ v in tri, f₁ v) + a₂ * (∫ v in tri, f₂ v) + a₃ * ∫ v in tri, f₃ v := by
  rw [integral_add (f := fun v => a₁ * f₁ v + a₂ * f₂ v)
    ((i₁.const_mul a₁).add (i₂.const_mul a₂)) (i₃.const_mul a₃), lin_two i₁ i₂, integral_const_mul]

private theorem lin_four (i₁ : IntegrableOn f₁ tri) (i₂ : IntegrableOn f₂ tri)
    (i₃ : IntegrableOn f₃ tri) (i₄ : IntegrableOn f₄ tri) (a₁ a₂ a₃ a₄ : ℝ) :
    ∫ v in tri, (a₁ * f₁ v + a₂ * f₂ v + a₃ * f₃ v + a₄ * f₄ v) = a₁ * (∫ v in tri, f₁ v) +
      a₂ * (∫ v in tri, f₂ v) + a₃ * (∫ v in tri, f₃ v) + a₄ * ∫ v in tri, f₄ v := by
  rw [integral_add (f := fun v => a₁ * f₁ v + a₂ * f₂ v + a₃ * f₃ v)
    (((i₁.const_mul a₁).add (i₂.const_mul a₂)).add (i₃.const_mul a₃)) (i₄.const_mul a₄),
    lin_three i₁ i₂ i₃, integral_const_mul]

end Linear

/-- The logarithmic integral of `formB` vanishes. -/
private theorem integral_log_formB {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ v in tri, (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (p + q) p q v.1 v.2) = 0 := by
  have h := integral_tri_log (add_pos hp hq) hp hq (b := 0) (by ring)
  have h0 : (4 * p * q - (0 : ℝ) ^ (2 : ℕ)) ^ 3 ≠ 0 := by
    have : 0 < p * q := mul_pos hp hq
    have : 0 < 4 * p * q - (0 : ℝ) ^ (2 : ℕ) := by linarith
    positivity
  refine (mul_eq_zero.1 (h.trans ?_)).resolve_left h0
  simp only [triCo_log_J, triCo_log_1, triCo_log_2, triCo_log_3, triCo_log_0]
  ring

/-- The antisymmetric integral with `formB` vanishes. -/
private theorem integral_zmxy_formB {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ v in tri, (1 - v.1 - v.2) * ((1 - 2 * v.1) * (1 - 2 * v.2)) * (v.1 - v.2) /
      triD (p + q) p q v.1 v.2 = 0 := by
  have h := integral_tri_zmxy (add_pos hp hq) hp hq (b := 0) (by ring)
  have h0 : (4 * p * q - (0 : ℝ) ^ (2 : ℕ)) ^ 4 ≠ 0 := by
    have : 0 < p * q := mul_pos hp hq
    have : 0 < 4 * p * q - (0 : ℝ) ^ (2 : ℕ) := by linarith
    positivity
  refine (mul_eq_zero.1 (h.trans ?_)).resolve_left h0
  simp only [triCo_zmxy_J, triCo_zmxy_1, triCo_zmxy_2, triCo_zmxy_3, triCo_zmxy_0]
  ring

private theorem co_P_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₁ - s₃ - s₂ ≠ 0) :
    -16 * (triCo_xz_J (s₁ - s₃ - s₂) s₃ s₂ / d ^ 2) +
      -16 / (s₁ - s₃ - s₂) * (triCo_log_J (s₁ - s₃ - s₂) s₃ s₂ / d ^ 3) =
      coPPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coPPhi
  rw [e]
  field_simp
  simp only [triCo_xz_J, triCo_log_J, hd]
  ring

private theorem co_P_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₁ - s₃ - s₂ ≠ 0) :
    -16 * (triCo_xz_1 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 2) +
      -16 / (s₁ - s₃ - s₂) * (triCo_log_1 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 3) =
      coPLog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coPLog₁
  rw [e]
  field_simp
  simp only [triCo_xz_1, triCo_log_1, hd]
  ring

private theorem co_P_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₁ - s₃ - s₂ ≠ 0) :
    -16 * (triCo_xz_2 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 2) +
      -16 / (s₁ - s₃ - s₂) * (triCo_log_2 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 3) =
      coPLog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coPLog₃
  rw [e]
  field_simp
  simp only [triCo_xz_2, triCo_log_2, hd]
  ring

private theorem co_P_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₁ - s₃ - s₂ ≠ 0) :
    -16 * (triCo_xz_3 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 2) +
      -16 / (s₁ - s₃ - s₂) * (triCo_log_3 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 3) =
      coPLog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coPLog₂
  rw [e]
  field_simp
  simp only [triCo_xz_3, triCo_log_3, hd]
  ring

private theorem co_P_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₁ - s₃ - s₂ ≠ 0) :
    -16 * (triCo_xz_0 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 2) +
      -16 / (s₁ - s₃ - s₂) * (triCo_log_0 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 3) =
      coPOne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coPOne
  rw [e]
  field_simp
  simp only [triCo_xz_0, triCo_log_0, hd]
  ring

/-- The closed form of the integral of `scaleP` over the triangle. -/
theorem integral_scaleP {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleP s₁ s₂ s₃ x y = closedP s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have ht : s₁ - s₃ - s₂ ≠ 0 := fun h => ha (by linarith)
  have hd : 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => v.1 * (1 - v.1 - v.2) / triD s₁ s₃ s₂ v.1 v.2) tri :=
    integrableOn_div_triD h₁ h₃ h₂ (by fun_prop)
  have i2 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₁ s₃ s₂
      v.1 v.2)) tri :=
    integrableOn_mul_log_triD h₁ h₃ h₂ (by fun_prop)
  have i3 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₃ + s₂)
      s₃ s₂ v.1 v.2)) tri :=
    integrableOn_mul_log_triD (add_pos h₃ h₂) h₃ h₂ (by fun_prop)
  have e : (fun v : ℝ × ℝ => scaleP s₁ s₂ s₃ v.1 v.2) = fun v =>
      -16 * (v.1 * (1 - v.1 - v.2) / triD s₁ s₃ s₂ v.1 v.2) +
      -16 / (s₁ - s₃ - s₂) * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₁ s₃ s₂ v.1 v.2)) +
      16 / (s₁ - s₃ - s₂) * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₃ + s₂) s₃ s₂ v.1
        v.2)) := by
    funext v
    simp only [scaleP, formA_eq, formB_eq]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleP s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact ((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, lin_three i1 i2 i3]
  rw [integral_log_formB h₃ h₂]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 2 hd) ((mul_comm _ _).trans
    (integral_tri_xz h₁ h₃ h₂ (b := s₁ - s₃ - s₂) rfl))
  rw [k1]
  have k2 := eq_div_of_mul_eq (pow_ne_zero 3 hd) ((mul_comm _ _).trans
    (integral_tri_log h₁ h₃ h₂ (b := s₁ - s₃ - s₂) rfl))
  rw [k2]
  unfold closedP
  rw [triPhi_eq h₁ h₃ h₂, ← co_P_J rfl hd ht, ← co_P_1 rfl hd ht, ← co_P_2 rfl hd ht, ← co_P_3 rfl
    hd ht, ← co_P_0 rfl hd ht]
  ring

private theorem co_Q_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    -16 * (s₁ - s₂ + s₃) * (triCo_sqA_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 5) +
      -32 * (triCo_xxyz_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) * (triCo_log_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coQPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coQPhi
  rw [e]
  field_simp
  simp only [triCo_sqA_J, triCo_xxyz_J, triCo_log_J, hd]
  ring

private theorem co_Q_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    -16 * (s₁ - s₂ + s₃) * (triCo_sqA_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 5) +
      -32 * (triCo_xxyz_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) * (triCo_log_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coQLog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coQLog₃
  rw [e]
  field_simp
  simp only [triCo_sqA_1, triCo_xxyz_1, triCo_log_1, hd]
  ring

private theorem co_Q_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    -16 * (s₁ - s₂ + s₃) * (triCo_sqA_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 5) +
      -32 * (triCo_xxyz_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) * (triCo_log_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coQLog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coQLog₁
  rw [e]
  field_simp
  simp only [triCo_sqA_2, triCo_xxyz_2, triCo_log_2, hd]
  ring

private theorem co_Q_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    -16 * (s₁ - s₂ + s₃) * (triCo_sqA_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 5) +
      -32 * (triCo_xxyz_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) * (triCo_log_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coQLog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coQLog₂
  rw [e]
  field_simp
  simp only [triCo_sqA_3, triCo_xxyz_3, triCo_log_3, hd]
  ring

private theorem co_Q_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    -16 * (s₁ - s₂ + s₃) * (triCo_sqA_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 5) +
      -32 * (triCo_xxyz_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) * (triCo_log_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coQOne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coQOne
  rw [e]
  field_simp
  simp only [triCo_sqA_0, triCo_xxyz_0, triCo_log_0, hd]
  ring

/-- The closed form of the integral of `scaleQ` over the triangle. -/
theorem integral_scaleQ {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleQ s₁ s₂ s₃ x y = closedQ s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have ht : s₃ - s₁ - s₂ ≠ 0 := fun h => hc (by linarith)
  have hd : 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => v.1 * v.2 * (1 - 2 * v.1) * (v.1 + v.2) * (1 - v.1 -
      v.2) ^ 2 / triD s₃ s₁ s₂ v.1 v.2 ^ 2) tri :=
    (integrableOn_div_triD_sq h₃ h₁ h₂ (f := fun v => (1 - 2 * v.1) * (v.1 + v.2) * (1 - v.1 -
      v.2)) (by fun_prop)).congr_fun
    (fun v _ => by ring) measurableSet_tri
  have i2 : IntegrableOn (fun v : ℝ × ℝ => (1 - v.1) * v.1 * (v.1 + v.2) * (1 - v.1 - v.2) / triD
      s₃ s₁ s₂ v.1 v.2) tri :=
    integrableOn_div_triD h₃ h₁ h₂ (by fun_prop)
  have i3 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₃ s₁ s₂
      v.1 v.2)) tri :=
    integrableOn_mul_log_triD h₃ h₁ h₂ (by fun_prop)
  have i4 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₁ + s₂)
      s₁ s₂ v.1 v.2)) tri :=
    integrableOn_mul_log_triD (add_pos h₁ h₂) h₁ h₂ (by fun_prop)
  have e : (fun v : ℝ × ℝ => scaleQ s₁ s₂ s₃ v.1 v.2) = fun v =>
      -16 * (s₁ - s₂ + s₃) * (v.1 * v.2 * (1 - 2 * v.1) * (v.1 + v.2) * (1 - v.1 - v.2) ^ 2 / triD
        s₃ s₁ s₂ v.1 v.2 ^ 2) +
      -32 * ((1 - v.1) * v.1 * (v.1 + v.2) * (1 - v.1 - v.2) / triD s₃ s₁ s₂ v.1 v.2) +
      -32 / (s₃ - s₁ - s₂) * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₃ s₁ s₂ v.1 v.2)) +
      32 / (s₃ - s₁ - s₂) * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₁ + s₂) s₁ s₂ v.1
        v.2)) := by
    funext v
    simp only [scaleQ, formA_eq, formB_eq]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleQ s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)).add (i4.const_mul
      _)
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, lin_four i1 i2 i3 i4]
  rw [integral_log_formB h₁ h₂]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 5 hd) ((mul_comm _ _).trans
    (integral_tri_sqA h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k1]
  have k2 := eq_div_of_mul_eq (pow_ne_zero 4 hd) ((mul_comm _ _).trans
    (integral_tri_xxyz h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k2]
  have k3 := eq_div_of_mul_eq (pow_ne_zero 3 hd) ((mul_comm _ _).trans
    (integral_tri_log h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k3]
  unfold closedQ
  rw [triPhi_eq h₃ h₁ h₂, ← co_Q_J rfl hd ht, ← co_Q_1 rfl hd ht, ← co_Q_2 rfl hd ht, ← co_Q_3 rfl
    hd ht, ← co_Q_0 rfl hd ht]
  ring

private theorem co_R_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    -32 * (triCo_sqB_J (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coRPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coRPhi
  rw [e]
  field_simp
  simp only [triCo_sqB_J]
  ring

private theorem co_R_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    -32 * (triCo_sqB_1 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coRLog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coRLog₁
  rw [e]
  field_simp
  simp only [triCo_sqB_1]
  ring

private theorem co_R_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    -32 * (triCo_sqB_2 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coRLog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coRLog₃
  rw [e]
  field_simp
  simp only [triCo_sqB_2]
  ring

private theorem co_R_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    -32 * (triCo_sqB_3 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coRLog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coRLog₂
  rw [e]
  field_simp
  simp only [triCo_sqB_3]
  ring

private theorem co_R_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    -32 * (triCo_sqB_0 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coROne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coROne
  rw [e]
  field_simp
  simp only [triCo_sqB_0, hd]
  ring

/-- The closed form of the integral of `scaleR` over the triangle. -/
theorem integral_scaleR {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleR s₁ s₂ s₃ x y = closedR s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have hd : 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => v.1 * v.2 ^ 2 * (1 - v.1 - v.2) * (1 - 2 * v.1) * (1 -
      v.2) / triD s₁ s₃ s₂ v.1 v.2 ^ 2) tri :=
    (integrableOn_div_triD_sq h₁ h₃ h₂ (f := fun v => v.2 * (1 - 2 * v.1) * (1 - v.2)) (by
      fun_prop)).congr_fun
    (fun v _ => by ring) measurableSet_tri
  have e : (fun v : ℝ × ℝ => scaleR s₁ s₂ s₃ v.1 v.2) = fun v =>
      -32 * (v.1 * v.2 ^ 2 * (1 - v.1 - v.2) * (1 - 2 * v.1) * (1 - v.2) / triD s₁ s₃ s₂ v.1 v.2 ^
        2) := by
    funext v
    simp only [scaleR, formA_eq]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleR s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact i1.const_mul _
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, integral_const_mul]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 5 hd) ((mul_comm _ _).trans
    (integral_tri_sqB h₁ h₃ h₂ (b := s₁ - s₃ - s₂) rfl))
  rw [k1]
  unfold closedR
  rw [triPhi_eq h₁ h₃ h₂, ← co_R_J rfl hd, ← co_R_1 rfl hd, ← co_R_2 rfl hd, ← co_R_3 rfl hd, ←
    co_R_0 rfl hd]
  ring

private theorem co_S_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    32 / (s₃ - s₁ - s₂) * (triCo_xym_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * (triCo_log_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coSPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coSPhi
  rw [e]
  field_simp
  simp only [triCo_xym_J, triCo_log_J, hd]
  ring

private theorem co_S_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    32 / (s₃ - s₁ - s₂) * (triCo_xym_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * (triCo_log_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coSLog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coSLog₃
  rw [e]
  field_simp
  simp only [triCo_xym_1, triCo_log_1, hd]
  ring

private theorem co_S_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    32 / (s₃ - s₁ - s₂) * (triCo_xym_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * (triCo_log_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coSLog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coSLog₁
  rw [e]
  field_simp
  simp only [triCo_xym_2, triCo_log_2, hd]
  ring

private theorem co_S_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    32 / (s₃ - s₁ - s₂) * (triCo_xym_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * (triCo_log_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coSLog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coSLog₂
  rw [e]
  field_simp
  simp only [triCo_xym_3, triCo_log_3, hd]
  ring

private theorem co_S_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    32 / (s₃ - s₁ - s₂) * (triCo_xym_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * (triCo_log_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 3) =
      coSOne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coSOne
  rw [e]
  field_simp
  simp only [triCo_xym_0, triCo_log_0, hd]
  ring

/-- The closed form of the integral of `scaleS` over the triangle. -/
theorem integral_scaleS {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleS s₁ s₂ s₃ x y = closedS s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have ht : s₃ - s₁ - s₂ ≠ 0 := fun h => hc (by linarith)
  have hd : 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => v.1 * v.2 * ((1 - 2 * v.1) * (1 - 2 * v.2)) / triD s₃ s₁
      s₂ v.1 v.2) tri :=
    integrableOn_div_triD h₃ h₁ h₂ (by fun_prop)
  have i2 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₃ s₁ s₂
      v.1 v.2)) tri :=
    integrableOn_mul_log_triD h₃ h₁ h₂ (by fun_prop)
  have i3 : IntegrableOn (fun v : ℝ × ℝ => (1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₁ + s₂)
      s₁ s₂ v.1 v.2)) tri :=
    integrableOn_mul_log_triD (add_pos h₁ h₂) h₁ h₂ (by fun_prop)
  have e : (fun v : ℝ × ℝ => scaleS s₁ s₂ s₃ v.1 v.2) = fun v =>
      32 / (s₃ - s₁ - s₂) * (v.1 * v.2 * ((1 - 2 * v.1) * (1 - 2 * v.2)) / triD s₃ s₁ s₂ v.1 v.2) +
      -32 / (s₃ - s₁ - s₂) ^ 2 * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD s₃ s₁ s₂ v.1 v.2))
        +
      32 / (s₃ - s₁ - s₂) ^ 2 * ((1 - 2 * v.1) * (1 - 2 * v.2) * Real.log (triD (s₁ + s₂) s₁ s₂ v.1
        v.2)) := by
    funext v
    simp only [scaleS, formA_eq, formB_eq, div_eq_mul_inv, mul_inv]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleS s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact ((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, lin_three i1 i2 i3]
  rw [integral_log_formB h₁ h₂]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 4 hd) ((mul_comm _ _).trans
    (integral_tri_xym h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k1]
  have k2 := eq_div_of_mul_eq (pow_ne_zero 3 hd) ((mul_comm _ _).trans
    (integral_tri_log h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k2]
  unfold closedS
  rw [triPhi_eq h₃ h₁ h₂, ← co_S_J rfl hd ht, ← co_S_1 rfl hd ht, ← co_S_2 rfl hd ht, ← co_S_3 rfl
    hd ht, ← co_S_0 rfl hd ht]
  ring

private theorem co_T_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    32 * (triCo_sqC_J (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coTPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coTPhi
  rw [e]
  field_simp
  simp only [triCo_sqC_J]
  ring

private theorem co_T_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    32 * (triCo_sqC_1 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coTLog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coTLog₁
  rw [e]
  field_simp
  simp only [triCo_sqC_1]
  ring

private theorem co_T_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    32 * (triCo_sqC_2 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coTLog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coTLog₃
  rw [e]
  field_simp
  simp only [triCo_sqC_2]
  ring

private theorem co_T_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    32 * (triCo_sqC_3 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coTLog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coTLog₂
  rw [e]
  field_simp
  simp only [triCo_sqC_3]
  ring

private theorem co_T_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) (h : d ≠ 0) :
    32 * (triCo_sqC_0 (s₁ - s₃ - s₂) s₃ s₂ / d ^ 5) =
      coTOne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coTOne
  rw [e]
  field_simp
  simp only [triCo_sqC_0, hd]
  ring

/-- The closed form of the integral of `scaleT` over the triangle. -/
theorem integral_scaleT {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleT s₁ s₂ s₃ x y = closedT s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have hd : 4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₃ * s₂ - (s₁ - s₃ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => v.1 * v.2 * (1 - v.1 - v.2) * ((2 * v.1 - 1) * v.2 ^ 2 +
      v.1 * v.2 * (2 * v.1 - 3) + v.1 * (1 - v.1) + v.2) / triD s₁ s₃ s₂ v.1 v.2 ^ 2) tri :=
    (integrableOn_div_triD_sq h₁ h₃ h₂ (f := fun v => (2 * v.1 - 1) * v.2 ^ 2 +
      v.1 * v.2 * (2 * v.1 - 3) + v.1 * (1 - v.1) + v.2) (by fun_prop)).congr_fun
    (fun v _ => by ring) measurableSet_tri
  have e : (fun v : ℝ × ℝ => scaleT s₁ s₂ s₃ v.1 v.2) = fun v =>
      32 * (v.1 * v.2 * (1 - v.1 - v.2) * ((2 * v.1 - 1) * v.2 ^ 2 +
      v.1 * v.2 * (2 * v.1 - 3) + v.1 * (1 - v.1) + v.2) / triD s₁ s₃ s₂ v.1 v.2 ^ 2) := by
    funext v
    simp only [scaleT, formA_eq]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleT s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact i1.const_mul _
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, integral_const_mul]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 5 hd) ((mul_comm _ _).trans
    (integral_tri_sqC h₁ h₃ h₂ (b := s₁ - s₃ - s₂) rfl))
  rw [k1]
  unfold closedT
  rw [triPhi_eq h₁ h₃ h₂, ← co_T_J rfl hd, ← co_T_1 rfl hd, ← co_T_2 rfl hd, ← co_T_3 rfl hd, ←
    co_T_0 rfl hd]
  ring

private theorem co_U_J {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    16 / (s₃ - s₁ - s₂) * (triCo_zmxy_J (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) =
      coUPhi s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coUPhi
  rw [e]
  field_simp
  simp only [triCo_zmxy_J]
  ring

private theorem co_U_1 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    16 / (s₃ - s₁ - s₂) * (triCo_zmxy_1 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) =
      coULog₃ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coULog₃
  rw [e]
  field_simp
  simp only [triCo_zmxy_1]
  ring

private theorem co_U_2 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    16 / (s₃ - s₁ - s₂) * (triCo_zmxy_2 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) =
      coULog₁ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coULog₁
  rw [e]
  field_simp
  simp only [triCo_zmxy_2]
  ring

private theorem co_U_3 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    16 / (s₃ - s₁ - s₂) * (triCo_zmxy_3 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) =
      coULog₂ s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coULog₂
  rw [e]
  field_simp
  simp only [triCo_zmxy_3]
  ring

private theorem co_U_0 {s₁ s₂ s₃ d : ℝ}
    (hd : d = 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) (h : d ≠ 0)
    (ht : s₃ - s₁ - s₂ ≠ 0) :
    16 / (s₃ - s₁ - s₂) * (triCo_zmxy_0 (s₃ - s₁ - s₂) s₁ s₂ / d ^ 4) =
      coUOne s₁ s₂ s₃ := by
  have e : triDisc s₁ s₂ s₃ = -d := by rw [hd]; unfold triDisc; ring
  unfold coUOne
  rw [e]
  field_simp
  simp only [triCo_zmxy_0, hd]
  ring

/-- The closed form of the integral of `scaleU` over the triangle. -/
theorem integral_scaleU {s₁ s₂ s₃ : ℝ} (h : Shape s₁ s₂ s₃) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleU s₁ s₂ s₃ x y = closedU s₁ s₂ s₃ := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hD, ha, -, hc⟩ := h
  have ht : s₃ - s₁ - s₂ ≠ 0 := fun h => hc (by linarith)
  have hd : 4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ) ≠ 0 := by
    have : triDisc s₁ s₂ s₃ = -(4 * s₁ * s₂ - (s₃ - s₁ - s₂) ^ (2 : ℕ)) := by unfold triDisc; ring
    intro h; rw [this, h] at hD; simp at hD
  have i1 : IntegrableOn (fun v : ℝ × ℝ => (1 - v.1 - v.2) * ((1 - 2 * v.1) * (1 - 2 * v.2)) * (v.1
      - v.2) / triD s₃ s₁ s₂ v.1 v.2) tri :=
    integrableOn_div_triD h₃ h₁ h₂ (by fun_prop)
  have i2 : IntegrableOn (fun v : ℝ × ℝ => (1 - v.1 - v.2) * ((1 - 2 * v.1) * (1 - 2 * v.2)) * (v.1
      - v.2) / triD (s₁ + s₂) s₁ s₂ v.1 v.2) tri :=
    integrableOn_div_triD (add_pos h₁ h₂) h₁ h₂ (by fun_prop)
  have e : (fun v : ℝ × ℝ => scaleU s₁ s₂ s₃ v.1 v.2) = fun v =>
      16 / (s₃ - s₁ - s₂) * ((1 - v.1 - v.2) * ((1 - 2 * v.1) * (1 - 2 * v.2)) * (v.1 - v.2) / triD
        s₃ s₁ s₂ v.1 v.2) +
      -16 / (s₃ - s₁ - s₂) * ((1 - v.1 - v.2) * ((1 - 2 * v.1) * (1 - 2 * v.2)) * (v.1 - v.2) /
        triD (s₁ + s₂) s₁ s₂ v.1 v.2) := by
    funext v
    simp only [scaleU, formA_eq, formB_eq]
    ring
  have hint : IntegrableOn (fun v : ℝ × ℝ => scaleU s₁ s₂ s₃ v.1 v.2) tri := by
    rw [e]; exact (i1.const_mul _).add (i2.const_mul _)
  refine (setIntegral_tri_interval hint).symm.trans ?_
  rw [e, lin_two i1 i2]
  rw [integral_zmxy_formB h₁ h₂]
  have k1 := eq_div_of_mul_eq (pow_ne_zero 4 hd) ((mul_comm _ _).trans
    (integral_tri_zmxy h₃ h₁ h₂ (b := s₃ - s₁ - s₂) rfl))
  rw [k1]
  unfold closedU
  rw [triPhi_eq h₃ h₁ h₂, ← co_U_J rfl hd ht, ← co_U_1 rfl hd ht, ← co_U_2 rfl hd ht, ← co_U_3 rfl
    hd ht, ← co_U_0 rfl hd ht]
  ring

end QED.TotalProof.Lbl
