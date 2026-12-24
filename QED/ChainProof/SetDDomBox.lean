/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex perturbations of a normalized two-loop form

The quadratic form with entries `α, γ, 1` and determinant at least one has energy `E`. Complex
perturbations of relative size `1 / (1 + E)` in the form, and `1 / √(1 + E)` in the linear term,
move the determinant and the energy by bounded amounts.
-/

public section

open Complex

namespace QED.ChainProof.SetDModel

/-- The perturbed determinant. -/
@[expose] noncomputable def domDetShift (α γ : ℝ) (ε : Fin 5 → ℂ) : ℂ :=
  (α + ε 0) * (1 + ε 1) - (2 * γ + ε 2) ^ 2 / 4

/-- Four times the perturbed numerator of the energy. -/
@[expose] noncomputable def domNumShift (α γ x y : ℝ) (ε : Fin 5 → ℂ) : ℂ :=
  (-(2 * x) + ε 3) ^ 2 * (1 + ε 1) - (-(2 * x) + ε 3) * (-(2 * y) + ε 4) * (2 * γ + ε 2) +
    (-(2 * y) + ε 4) ^ 2 * (α + ε 0)

variable {α γ x y E w : ℝ} {ε : Fin 5 → ℂ}

private theorem mul_bound {a b : ℂ} {r s c : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) (h : r * s ≤ c) :
    ‖a * b‖ ≤ c := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans h

private theorem add_bound {a b : ℂ} {r s c : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) (h : r + s ≤ c) :
    ‖a + b‖ ≤ c := (norm_add_le _ _).trans ((add_le_add ha hb).trans h)

private theorem real_bound {a c : ℝ} (h : |a| ≤ c) : ‖(a : ℂ)‖ ≤ c := by
  rwa [norm_real, Real.norm_eq_abs]

/-- The determinant moves by at most `5/32`, and by at most `5 / (32 w²)`. -/
theorem domDetShift_near (hα : 0 ≤ α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hw : 1 ≤ w)
    (h0 : ‖ε 0‖ ≤ 1 / (32 * w ^ 2)) (h1 : ‖ε 1‖ ≤ 1 / (32 * w ^ 2))
    (h2 : ‖ε 2‖ ≤ 1 / (32 * w ^ 2)) :
    ‖domDetShift α γ ε - (α - γ ^ 2 : ℝ)‖ ≤ 5 * (1 / (32 * w ^ 2)) := by
  set k := 1 / (32 * w ^ 2) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 / 32 := by
    rw [hk]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hkk : k * k ≤ 1 / 32 * k := mul_le_mul_of_nonneg_right hk1 hk0
  have e : domDetShift α γ ε - (α - γ ^ 2 : ℝ) =
      α * ε 1 + ε 0 + ε 0 * ε 1 + (-γ : ℝ) * ε 2 + ((-1 / 4 : ℝ) : ℂ) * (ε 2 * ε 2) := by
    unfold domDetShift; push_cast; ring
  rw [e]
  have b1 : ‖(α : ℂ) * ε 1‖ ≤ 2 * k :=
    mul_bound (real_bound (by rwa [abs_of_nonneg hα])) h1 le_rfl
  have b2 : ‖ε 0 * ε 1‖ ≤ 1 / 32 * k := mul_bound h0 h1 hkk
  have b3 : ‖((-γ : ℝ) : ℂ) * ε 2‖ ≤ 1 * k :=
    mul_bound (real_bound (by rwa [abs_neg, abs_of_nonneg hγ])) h2 le_rfl
  have b4 : ‖((-1 / 4 : ℝ) : ℂ) * (ε 2 * ε 2)‖ ≤ 1 / 4 * (1 / 32 * k) :=
    mul_bound (real_bound (by norm_num)) (mul_bound h2 h2 hkk) le_rfl
  exact add_bound (add_bound (add_bound (add_bound b1 h0 le_rfl) b2 le_rfl) b3 le_rfl) b4
    (by linarith)

private theorem num_near (hα : 0 ≤ α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hw : 1 ≤ w)
    (hx : |x| ≤ 3 / 2 * w) (hy : |y| ≤ w)
    (h0 : ‖ε 0‖ ≤ 1 / (32 * w ^ 2)) (h1 : ‖ε 1‖ ≤ 1 / (32 * w ^ 2))
    (h2 : ‖ε 2‖ ≤ 1 / (32 * w ^ 2)) (h3 : ‖ε 3‖ ≤ 1 / (32 * w)) (h4 : ‖ε 4‖ ≤ 1 / (32 * w)) :
    ‖domNumShift α γ x y ε - (4 * (x ^ 2 - 2 * x * y * γ + y ^ 2 * α) : ℝ)‖ ≤ 46 / 32 := by
  have hw0 : 0 < w := by linarith
  set k := 1 / (32 * w ^ 2) with hk
  set m := 1 / (32 * w) with hm
  have hk1 : k ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hm1 : m ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk0 : 0 ≤ k := by positivity
  have hm0 : 0 ≤ m := by positivity
  have hwk : w * w * k = 1 / 32 := by rw [hk]; field_simp
  have hwm : w * m = 1 / 32 := by rw [hm]; field_simp
  have hmm : m * m ≤ 1 / 32 * (1 / 32) := mul_le_mul hm1 hm1 hm0 (by norm_num)
  have rx : ‖(x : ℂ)‖ ≤ 3 / 2 * w := real_bound hx
  have ry : ‖(y : ℂ)‖ ≤ w := real_bound hy
  have c (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ)‖ ≤ r := real_bound (abs_of_nonneg hr).le
  have cn (r : ℝ) (hr : 0 ≤ r) : ‖((-r : ℝ) : ℂ)‖ ≤ r := real_bound (by
    rw [abs_neg, abs_of_nonneg hr])
  have e : domNumShift α γ x y ε - (4 * (x ^ 2 - 2 * x * y * γ + y ^ 2 * α) : ℝ) =
      (((4 : ℝ) : ℂ) * (x * x * ε 1) + (((-4 : ℝ) : ℂ) * (x * ε 3) + ε 3 * ε 3) * (1 + ε 1)) +
      (((-4 : ℝ) : ℂ) * (x * y * ε 2) + (((2 : ℝ) : ℂ) * (x * ε 4) + (((2 : ℝ) : ℂ) * (y * ε 3) +
        ((-1 : ℝ) : ℂ) * (ε 3 * ε 4))) * (((2 * γ : ℝ) : ℂ) + ε 2)) +
      (((4 : ℝ) : ℂ) * (y * y * ε 0) + (((-4 : ℝ) : ℂ) * (y * ε 4) + ε 4 * ε 4) * (α + ε 0)) := by
    unfold domNumShift; push_cast; ring
  rw [e]
  have xm3 : ‖(x : ℂ) * ε 3‖ ≤ 3 / 64 := mul_bound rx h3 (by linarith)
  have xm4 : ‖(x : ℂ) * ε 4‖ ≤ 3 / 64 := mul_bound rx h4 (by linarith)
  have ym3 : ‖(y : ℂ) * ε 3‖ ≤ 1 / 32 := mul_bound ry h3 hwm.le
  have ym4 : ‖(y : ℂ) * ε 4‖ ≤ 1 / 32 := mul_bound ry h4 hwm.le
  have xx : ‖(x : ℂ) * x * ε 1‖ ≤ 9 / 128 :=
    mul_bound (mul_bound rx rx le_rfl) h1 (by linarith)
  have xy : ‖(x : ℂ) * y * ε 2‖ ≤ 3 / 64 := mul_bound (mul_bound rx ry le_rfl) h2 (by linarith)
  have yy : ‖(y : ℂ) * y * ε 0‖ ≤ 1 / 32 := mul_bound (mul_bound ry ry le_rfl) h0 (by linarith)
  have m33 : ‖ε 3 * ε 3‖ ≤ 1 / 32 * (1 / 32) := mul_bound h3 h3 hmm
  have m34 : ‖ε 3 * ε 4‖ ≤ 1 / 32 * (1 / 32) := mul_bound h3 h4 hmm
  have m44 : ‖ε 4 * ε 4‖ ≤ 1 / 32 * (1 / 32) := mul_bound h4 h4 hmm
  have f1 : ‖(1 : ℂ) + ε 1‖ ≤ 33 / 32 := add_bound norm_one.le (h1.trans hk1) (by norm_num)
  have f2 : ‖((2 * γ : ℝ) : ℂ) + ε 2‖ ≤ 65 / 32 :=
    add_bound (r := 2) (real_bound (by rw [abs_of_nonneg (by positivity)]; linarith))
      (h2.trans hk1) (by norm_num)
  have f3 : ‖(α : ℂ) + ε 0‖ ≤ 65 / 32 :=
    add_bound (r := 2) (real_bound (by rwa [abs_of_nonneg hα])) (h0.trans hk1) (by norm_num)
  have g1 := mul_bound (c 4 (by norm_num)) xx le_rfl
  have g2 := mul_bound (add_bound (mul_bound (cn 4 (by norm_num)) xm3 le_rfl) m33 le_rfl) f1 le_rfl
  have g3 := mul_bound (cn 4 (by norm_num)) xy le_rfl
  have g4 := mul_bound (add_bound (mul_bound (c 2 (by norm_num)) xm4 le_rfl) (add_bound
    (mul_bound (c 2 (by norm_num)) ym3 le_rfl) (mul_bound (cn 1 (by norm_num)) m34 le_rfl)
    le_rfl) le_rfl) f2 le_rfl
  have g5 := mul_bound (c 4 (by norm_num)) yy le_rfl
  have g6 := mul_bound (add_bound (mul_bound (cn 4 (by norm_num)) ym4 le_rfl) m44 le_rfl) f3 le_rfl
  exact add_bound (add_bound (add_bound g1 g2 le_rfl) (add_bound g3 g4 le_rfl) le_rfl)
    (add_bound g5 g6 le_rfl) (by norm_num)

/-- The energy moves by at most one. -/
theorem domEnergyShift_near (hα : 0 ≤ α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ : 1 ≤ α - γ ^ 2) (hE : E * (α - γ ^ 2) = x ^ 2 - 2 * x * y * γ + y ^ 2 * α)
    (hw : 1 ≤ w) (hwE : w ^ 2 = 1 + E)
    (h0 : ‖ε 0‖ ≤ 1 / (32 * w ^ 2)) (h1 : ‖ε 1‖ ≤ 1 / (32 * w ^ 2))
    (h2 : ‖ε 2‖ ≤ 1 / (32 * w ^ 2)) (h3 : ‖ε 3‖ ≤ 1 / (32 * w)) (h4 : ‖ε 4‖ ≤ 1 / (32 * w)) :
    ‖domNumShift α γ x y ε / (4 * domDetShift α γ ε) - E‖ ≤ 1 := by
  have hw0 : 0 < w := by linarith
  have hE0 : 0 ≤ E := by nlinarith
  have hyE : y ^ 2 ≤ E := by nlinarith [sq_nonneg (x - γ * y)]
  have hxE : x ^ 2 ≤ 2 * E := by
    have h : α * (E * (α - γ ^ 2)) = (α * y - γ * x) ^ 2 + (α - γ ^ 2) * x ^ 2 := by rw [hE]; ring
    have h' : (α - γ ^ 2) * x ^ 2 ≤ (α - γ ^ 2) * (α * E) := by
      linarith [sq_nonneg (α * y - γ * x)]
    have := le_of_mul_le_mul_left h' (by linarith)
    linarith [mul_le_mul_of_nonneg_right hα2 hE0]
  have hy : |y| ≤ w := abs_le_of_sq_le_sq (by linarith) hw0.le
  have hx : |x| ≤ 3 / 2 * w := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have hd := domDetShift_near hα hα2 hγ hγ1 hw h0 h1 h2
  have hn := num_near hα hα2 hγ hγ1 hw hx hy h0 h1 h2 h3 h4
  set d := domDetShift α γ ε
  have hk : 1 / (32 * w ^ 2) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hd1 : 27 / 32 ≤ ‖d‖ := by
    have := norm_sub_norm_le ((α - γ ^ 2 : ℝ) : ℂ) d
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev] at this
    linarith
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : domNumShift α γ x y ε / (4 * d) - E =
      ((domNumShift α γ x y ε - (4 * (x ^ 2 - 2 * x * y * γ + y ^ 2 * α) : ℝ)) +
        ((-(4 * E) : ℝ) : ℂ) * (d - (α - γ ^ 2 : ℝ))) / (4 * d) := by
    rw [← hE]
    field_simp
    push_cast
    ring
  have hE1 : 4 * E * (5 * (1 / (32 * w ^ 2))) ≤ 20 / 32 := by
    rw [hwE]
    have : E * (1 / (32 * (1 + E))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h4d : ‖(4 : ℂ) * d‖ = 4 * ‖d‖ := by rw [norm_mul]; norm_num
  rw [e, norm_div, h4d, div_le_one (by linarith)]
  exact (add_bound hn (mul_bound (real_bound (by rw [abs_neg, abs_of_nonneg (by positivity)])) hd
    hE1) le_rfl).trans (by linarith)

end QED.ChainProof.SetDModel
