/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The integral over the common scale of the two photon momenta

`leadScale`: at a fixed shape and fixed Feynman variables the integral over `r > 0` of
`r ^ k · loopInt_i (r² s)` converges absolutely and equals `scaleInt_i / 2`. The leading parts `A`
and `B` of the two denominators satisfy `A - B = x y δ` with `δ ≠ 0` for the shapes in question.
Every term has an explicit antiderivative in `r`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace QED.TotalProof.Lbl

/-- The power of the scale: `lead_i (r q) r t = r ^ (k_i - 7) lead_i q 1 t`. -/
def scalePow : Fin 12 → ℕ := ![1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3]

/-- The integral over the scale at a fixed shape and fixed Feynman variables. -/
def LeadScale : Prop := ∀ s₁ s₂ s₃ x y : ℝ, Shape s₁ s₂ s₃ → 0 < x → 0 < y → x + y < 1 →
  ∀ i : Fin 12,
  IntegrableOn (fun r : ℝ => r ^ scalePow i * loopInt (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y i)
    (Ioi 0) ∧
  ∫ r in Ioi (0 : ℝ), r ^ scalePow i * loopInt (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y i =
    scaleInt s₁ s₂ s₃ x y i / 2

/-- Integrable on the half line with the value `v`. -/
private def HR (f : ℝ → ℝ) (v : ℝ) : Prop := IntegrableOn f (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), f r = v

private theorem HR.add {f g : ℝ → ℝ} {v w : ℝ} (hf : HR f v) (hg : HR g w) :
    HR (fun r => f r + g r) (v + w) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem HR.mul {f : ℝ → ℝ} {v : ℝ} (hf : HR f v) (c : ℝ) :
    HR (fun r => c * f r) (c * v) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private theorem HR.congr {f g : ℝ → ℝ} {v w : ℝ} (hf : HR f v) (h : ∀ r, g r = f r)
    (hv : w = v) : HR g w := by
  rw [funext h, hv]; exact hf

private theorem HR.of_deriv {F f : ℝ → ℝ} {v : ℝ} (hd : ∀ r, HasDerivAt F (f r) r)
    (hp : ∀ r, 0 < r → 0 ≤ f r) (h0 : F 0 = 0) (hl : Tendsto F atTop (𝓝 v)) : HR f v :=
  ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hd r) (fun r hr => hp r hr) hl, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) (fun r hr => hp r hr) hl, h0,
      sub_zero]⟩

private theorem pos_den {A : ℝ} (hA : 0 < A) (r : ℝ) : 0 < 1 + r ^ 2 * A := by positivity

private theorem deriv_den (A r : ℝ) : HasDerivAt (fun r : ℝ => 1 + r ^ 2 * A) (2 * r * A) r := by
  simpa using ((hasDerivAt_pow 2 r).mul_const A).const_add 1

/-- `r² / (1 + r² A) → 1 / A`. -/
private theorem tendsto_frac {A : ℝ} (hA : 0 < A) :
    Tendsto (fun r : ℝ => r ^ 2 / (1 + r ^ 2 * A)) atTop (𝓝 (1 / A)) := by
  have h2 : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h : Tendsto (fun r : ℝ => ((r ^ 2)⁻¹ + A)⁻¹) atTop (𝓝 ((0 + A)⁻¹)) :=
    ((tendsto_inv_atTop_zero.comp h2).add_const A).inv₀ (by simpa using hA.ne')
  rw [zero_add, ← one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have := pos_den hA r
  field_simp

private theorem int_two {A : ℝ} (hA : 0 < A) :
    HR (fun r => r / (1 + r ^ 2 * A) ^ 2) (1 / (2 * A)) := by
  refine HR.of_deriv (F := fun r => 1 / 2 * (r ^ 2 / (1 + r ^ 2 * A))) (fun r => ?_)
    (fun r hr => by have := pos_den hA r; positivity) (by simp) ?_
  · have hp := (pos_den hA r).ne'
    refine (((hasDerivAt_pow 2 r).div (deriv_den A r) hp).const_mul (1 / 2)).congr_deriv ?_
    field_simp
    push_cast
    ring
  · have h := (tendsto_frac hA).const_mul (1 / 2)
    rwa [show 1 / 2 * (1 / A) = 1 / (2 * A) by field_simp] at h

private theorem int_three {A : ℝ} (hA : 0 < A) :
    HR (fun r => r ^ 3 / (1 + r ^ 2 * A) ^ 3) (1 / (4 * A ^ 2)) := by
  refine HR.of_deriv (F := fun r => 1 / 4 * (r ^ 2 / (1 + r ^ 2 * A)) ^ 2) (fun r => ?_)
    (fun r hr => by have := pos_den hA r; positivity) (by simp) ?_
  · have hp := (pos_den hA r).ne'
    refine ((((hasDerivAt_pow 2 r).div (deriv_den A r) hp).pow 2).const_mul (1 / 4)).congr_deriv ?_
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  · have h := ((tendsto_frac hA).pow 2).const_mul (1 / 4)
    rwa [show 1 / 4 * (1 / A) ^ 2 = 1 / (4 * A ^ 2) by field_simp] at h

private theorem int_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    HR (fun r => r ^ 3 / ((1 + r ^ 2 * A) * (1 + r ^ 2 * B)) *
      (1 / (1 + r ^ 2 * A) + 1 / (1 + r ^ 2 * B))) (1 / (2 * (A * B))) := by
  refine HR.of_deriv
    (F := fun r => 1 / 2 * (r ^ 2 / (1 + r ^ 2 * A) * (r ^ 2 / (1 + r ^ 2 * B)))) (fun r => ?_)
    (fun r hr => by have := pos_den hA r; have := pos_den hB r; positivity) (by simp) ?_
  · have hp := (pos_den hA r).ne'
    have hq := (pos_den hB r).ne'
    refine ((((hasDerivAt_pow 2 r).div (deriv_den A r) hp).mul
      ((hasDerivAt_pow 2 r).div (deriv_den B r) hq)).const_mul (1 / 2)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    push_cast
    ring
  · have h := ((tendsto_frac hA).mul (tendsto_frac hB)).const_mul (1 / 2)
    rwa [show 1 / 2 * (1 / A * (1 / B)) = 1 / (2 * (A * B)) by field_simp] at h

private theorem tendsto_log_sub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun r : ℝ => Real.log (1 + r ^ 2 * A) - Real.log (1 + r ^ 2 * B)) atTop
      (𝓝 (Real.log A - Real.log B)) := by
  have hlog {C : ℝ} (hC : 0 < C) : Tendsto (fun r : ℝ => Real.log (r ^ 2 / (1 + r ^ 2 * C))) atTop
      (𝓝 (-Real.log C)) := by
    have h := (tendsto_frac hC).log (by positivity)
    rwa [one_div, Real.log_inv] at h
  have h := (hlog hB).sub (hlog hA)
  rw [show -Real.log B - -Real.log A = Real.log A - Real.log B by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.log_div (by positivity) (pos_den hB r).ne', Real.log_div (by positivity)
    (pos_den hA r).ne']
  ring

private theorem deriv_log_sub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.log (1 + r ^ 2 * A) - Real.log (1 + r ^ 2 * B))
      (2 * r * (A - B) / ((1 + r ^ 2 * A) * (1 + r ^ 2 * B))) r := by
  have hp := (pos_den hA r).ne'
  have hq := (pos_den hB r).ne'
  refine (((deriv_den A r).log hp).sub ((deriv_den B r).log hq)).congr_deriv ?_
  field_simp
  ring

private theorem int_log {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A - B ≠ 0) :
    HR (fun r => r / ((1 + r ^ 2 * A) * (1 + r ^ 2 * B)))
      ((Real.log A - Real.log B) / (2 * (A - B))) := by
  refine HR.of_deriv (F := fun r =>
    1 / (2 * (A - B)) * (Real.log (1 + r ^ 2 * A) - Real.log (1 + r ^ 2 * B))) (fun r => ?_)
    (fun r hr => by have := pos_den hA r; have := pos_den hB r; positivity) (by simp) ?_
  · have hp := (pos_den hA r).ne'
    have hq := (pos_den hB r).ne'
    refine ((deriv_log_sub hA hB r).const_mul (1 / (2 * (A - B)))).congr_deriv ?_
    field_simp
  · have h := (tendsto_log_sub hA hB).const_mul (1 / (2 * (A - B)))
    rwa [one_div_mul_eq_div] at h

private theorem int_log_sq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A - B ≠ 0) :
    HR (fun r => r ^ 3 / ((1 + r ^ 2 * A) ^ 2 * (1 + r ^ 2 * B)))
      ((Real.log A - Real.log B) / (2 * (A - B) ^ 2) - 1 / (2 * (A * (A - B)))) := by
  refine HR.of_deriv (F := fun r =>
    1 / (2 * (A - B) ^ 2) * (Real.log (1 + r ^ 2 * A) - Real.log (1 + r ^ 2 * B)) -
      1 / (2 * (A - B)) * (r ^ 2 / (1 + r ^ 2 * A))) (fun r => ?_)
    (fun r hr => by have := pos_den hA r; have := pos_den hB r; positivity) (by simp) ?_
  · have hp := (pos_den hA r).ne'
    have hq := (pos_den hB r).ne'
    refine (((deriv_log_sub hA hB r).const_mul (1 / (2 * (A - B) ^ 2))).sub
      (((hasDerivAt_pow 2 r).div (deriv_den A r) hp).const_mul (1 / (2 * (A - B))))).congr_deriv ?_
    field_simp
    push_cast
    ring
  · have h := ((tendsto_log_sub hA hB).const_mul (1 / (2 * (A - B) ^ 2))).sub
      ((tendsto_frac hA).const_mul (1 / (2 * (A - B))))
    rwa [one_div_mul_eq_div, show 1 / (2 * (A - B)) * (1 / A) = 1 / (2 * (A * (A - B))) by
      field_simp] at h

/-! ### The denominators -/

theorem denA_scale (s₁ s₂ s₃ x y r : ℝ) :
    denA (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y = 1 + r ^ 2 * formA s₁ s₂ s₃ x y := by
  unfold denA formA; ring

theorem denB_scale (s₁ s₂ x y r : ℝ) :
    denB (r ^ 2 * s₁) (r ^ 2 * s₂) x y = 1 + r ^ 2 * formB s₁ s₂ x y := by
  unfold denB formB; ring

theorem formA_sub_formB (s₁ s₂ s₃ x y : ℝ) :
    formA s₃ s₁ s₂ x y - formB s₁ s₂ x y = x * y * (s₃ - s₁ - s₂) := by
  unfold formA formB; ring

section Terms

variable {s₁ s₂ s₃ x y : ℝ}

theorem formA_pos (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) : 0 < formA s₁ s₂ s₃ x y := by
  have hz : 0 < 1 - x - y := by linarith
  unfold formA; positivity

theorem formB_pos (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) : 0 < formB s₁ s₂ x y := by
  have hx' : 0 < 1 - x := by linarith
  have hy' : 0 < 1 - y := by linarith
  unfold formB; positivity

private theorem scale_P (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) (hd : s₁ - s₃ - s₂ ≠ 0) :
    HR (fun r => r ^ 1 * loopP (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleP s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₁ h₃ h₂ hx hy hxy
  have hB := formB_pos h₃ h₂ hx hy hxy
  have hAB := formA_sub_formB s₃ s₂ s₁ x y
  have hne : formA s₁ s₃ s₂ x y - formB s₃ s₂ x y ≠ 0 := by
    rw [hAB]; exact mul_ne_zero (mul_pos hx hy).ne' hd
  refine (((int_two hA).mul (-16 * x * (1 - x - y))).add
    ((int_log hA hB hne).mul (-(16 * x * y * (1 - 2 * x) * (1 - 2 * y))))).congr (fun r => ?_) ?_
  · unfold loopP
    rw [denA_scale, denB_scale]
    ring
  · unfold scaleP
    rw [hAB]
    generalize formA s₁ s₃ s₂ x y = A at *
    field_simp
    ring

private theorem scale_Q (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) (hd : s₃ - s₁ - s₂ ≠ 0) :
    HR (fun r => r ^ 1 * loopQ (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleQ s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₃ h₁ h₂ hx hy hxy
  have hB := formB_pos h₁ h₂ hx hy hxy
  have hAB := formA_sub_formB s₁ s₂ s₃ x y
  have hne : formA s₃ s₁ s₂ x y - formB s₁ s₂ x y ≠ 0 := by
    rw [hAB]; exact mul_ne_zero (mul_pos hx hy).ne' hd
  refine ((((int_three hA).mul
      (-32 * x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2 * (s₁ - s₂ + s₃))).add
    ((int_two hA).mul (-(32 * (1 - x) * x * (x + y) * (1 - x - y))))).add
    ((int_log hA hB hne).mul (-(32 * x * y * (1 - 2 * x) * (1 - 2 * y))))).congr (fun r => ?_) ?_
  · unfold loopQ
    rw [denA_scale, denB_scale]
    ring
  · unfold scaleQ
    rw [hAB]
    generalize formA s₃ s₁ s₂ x y = A at *
    field_simp
    ring

private theorem scale_R (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) :
    HR (fun r => r ^ 3 * loopR (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleR s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₁ h₃ h₂ hx hy hxy
  refine ((int_three hA).mul
    (-64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y))).congr (fun r => ?_) ?_
  · unfold loopR
    rw [denA_scale]
    ring
  · unfold scaleR
    generalize formA s₁ s₃ s₂ x y = A at *
    field_simp
    ring

private theorem scale_T (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) :
    HR (fun r => r ^ 3 * loopT (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleT s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₁ h₃ h₂ hx hy hxy
  refine ((int_three hA).mul (64 * x * y * (1 - x - y) *
    ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y))).congr (fun r => ?_) ?_
  · unfold loopT
    rw [denA_scale]
    ring
  · unfold scaleT
    generalize formA s₁ s₃ s₂ x y = A at *
    field_simp
    ring

private theorem scale_S (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) (hd : s₃ - s₁ - s₂ ≠ 0) :
    HR (fun r => r ^ 3 * loopS (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleS s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₃ h₁ h₂ hx hy hxy
  have hB := formB_pos h₁ h₂ hx hy hxy
  have hAB := formA_sub_formB s₁ s₂ s₃ x y
  have hne : formA s₃ s₁ s₂ x y - formB s₁ s₂ x y ≠ 0 := by
    rw [hAB]; exact mul_ne_zero (mul_pos hx hy).ne' hd
  refine ((int_log_sq hA hB hne).mul
    (-32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y))).congr (fun r => ?_) ?_
  · unfold loopS
    rw [denA_scale, denB_scale]
    ring
  · unfold scaleS
    rw [hAB]
    generalize formA s₃ s₁ s₂ x y = A at *
    field_simp
    ring

private theorem scale_U (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < 1) (hd : s₃ - s₁ - s₂ ≠ 0) :
    HR (fun r => r ^ 3 * loopU (r ^ 2 * s₁) (r ^ 2 * s₂) (r ^ 2 * s₃) x y)
      (scaleU s₁ s₂ s₃ x y / 2) := by
  have hA := formA_pos h₃ h₁ h₂ hx hy hxy
  have hB := formB_pos h₁ h₂ hx hy hxy
  have hAB := formA_sub_formB s₁ s₂ s₃ x y
  refine ((int_sum hA hB).mul
    (-16 * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y))).congr (fun r => ?_) ?_
  · unfold loopU
    rw [denA_scale, denB_scale]
    ring
  · unfold scaleU
    generalize formA s₃ s₁ s₂ x y = A at *
    generalize formB s₁ s₂ x y = B at *
    rw [show 1 / B - 1 / A = x * y * (s₃ - s₁ - s₂) / (A * B) by rw [← hAB]; field_simp]
    field_simp

end Terms

/-- **The integral over the scale**, for all twelve terms. -/
theorem leadScale : LeadScale := by
  rintro s₁ s₂ s₃ x y ⟨⟨h₁, h₂, h₃⟩, -, d₁, d₂, d₃⟩ hx hy hxy i
  have e₁ : s₁ - s₃ - s₂ ≠ 0 := fun h => d₁ (by linarith)
  have e₁' : s₁ - s₂ - s₃ ≠ 0 := fun h => d₁ (by linarith)
  have e₂ : s₂ - s₁ - s₃ ≠ 0 := fun h => d₂ (by linarith)
  have e₃ : s₃ - s₁ - s₂ ≠ 0 := fun h => d₃ (by linarith)
  have neg {f : ℝ → ℝ} {v : ℝ} (h : HR (fun r => r ^ 3 * f r) (v / 2)) :
      HR (fun r => r ^ 3 * -f r) (-v / 2) :=
    (h.mul (-1)).congr (fun r => by ring) (by ring)
  fin_cases i
  · exact scale_P h₁ h₂ h₃ hx hy hxy e₁
  · exact scale_P h₁ h₃ h₂ hx hy hxy e₁'
  · exact scale_Q h₁ h₂ h₃ hx hy hxy e₃
  · exact scale_Q h₁ h₃ h₂ hx hy hxy e₂
  · exact scale_R h₁ h₂ h₃ hx hy hxy
  · exact scale_R h₃ h₁ h₂ hx hy hxy
  · exact scale_R h₁ h₃ h₂ hx hy hxy
  · exact scale_S h₃ h₂ h₁ hx hy hxy e₁
  · exact scale_S h₁ h₂ h₃ hx hy hxy e₃
  · exact scale_T h₁ h₂ h₃ hx hy hxy
  · exact neg (scale_U h₁ h₃ h₂ hx hy hxy e₂)
  · exact scale_U h₁ h₂ h₃ hx hy hxy e₃

end QED.TotalProof.Lbl

end
