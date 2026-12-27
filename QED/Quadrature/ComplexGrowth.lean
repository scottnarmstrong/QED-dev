/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of a complex vector in a weighted maximum norm

If the derivative of a vector is bounded by `κ` times its weighted maximum norm plus `δ`, the norm
grows over `[a, b]` at most from `e` to `exp (κ (b - a)) (e + δ (b - a))`.
-/

public section

open Set

namespace QED.Quadrature.ComplexPanel

private theorem gronwall_le {e κ δ x : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (_hx : 0 ≤ x) :
    gronwallBound e κ δ x ≤ Real.exp (κ * x) * (e + δ * x) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 hκ.ne']
    have h1 : Real.exp (κ * x) - 1 ≤ κ * x * Real.exp (κ * x) := by
      have h2 := Real.add_one_le_exp (-(κ * x))
      have h3 : Real.exp (-(κ * x)) * Real.exp (κ * x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (κ * x)]
    have h4 : δ / κ * (Real.exp (κ * x) - 1) ≤ δ / κ * (κ * x * Real.exp (κ * x)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : δ / κ * (κ * x * Real.exp (κ * x)) = Real.exp (κ * x) * (δ * x) := by field_simp
    rw [h5] at h4
    linarith

/-- **The growth of a vector over an interval.** -/
theorem growth {n : ℕ} {D D' : ℝ → Fin n → ℂ} {w : Fin n → ℝ} {a b κ δ e : ℝ} (hab : a ≤ b)
    (hw : ∀ i, 0 < w i) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (D' x) x)
    (h : ∀ x ∈ Icc a b, ∀ M, 0 ≤ M → (∀ j, ‖D x j‖ ≤ w j * M) → ∀ i, ‖D' x i‖ ≤ w i * (κ * M + δ))
    (h0 : ∀ i, ‖D a i‖ ≤ w i * e) (i : Fin n) :
    ‖D b i‖ ≤ w i * (Real.exp (κ * (b - a)) * (e + δ * (b - a))) := by
  set y : ℝ → Fin n → ℂ := fun x j => ((w j)⁻¹ : ℝ) • D x j with hy
  have hn (x : ℝ) (j : Fin n) : ‖y x j‖ = ‖D x j‖ / w j := by
    rw [hy]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw j))]
    rw [inv_mul_eq_div]
  have hy' : ∀ x ∈ Icc a b, HasDerivAt y (fun j => ((w j)⁻¹ : ℝ) • D' x j) x := fun x hx =>
    hasDerivAt_pi.2 fun j => (hasDerivAt_pi.1 (hD x hx) j).const_smul ((w j)⁻¹ : ℝ)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := y)
    (f' := fun x j => ((w j)⁻¹ : ℝ) • D' x j) (δ := e) (K := κ) (ε := δ) (a := a) (b := b)
    (fun x hx => (hy' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hy' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    ((pi_norm_le_iff_of_nonneg he).2 fun j => by
      rw [hn, div_le_iff₀ (hw j), mul_comm]; exact h0 j)
    (fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      have h1 := h x (Ico_subset_Icc_self hx) ‖y x‖ (norm_nonneg _) (fun l => by
        have h2 := norm_le_pi_norm (y x) l
        rw [hn, div_le_iff₀ (hw l), mul_comm] at h2
        exact h2) j
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw j)), inv_mul_le_iff₀ (hw j)]
      exact h1) b ⟨hab, le_rfl⟩
  have h3 := (norm_le_pi_norm (y b) i).trans
    (key.trans (gronwall_le hκ hδ (sub_nonneg.2 hab)))
  rwa [hn, div_le_iff₀ (hw i), mul_comm] at h3

end QED.Quadrature.ComplexPanel
end
