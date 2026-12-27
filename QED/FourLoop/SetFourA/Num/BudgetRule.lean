/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
public import QED.Quadrature.EllipseFoci
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rules of the grid in one variable

* `ruleFactor ρ n δ`: the error of a rule of order `n` with defect `δ`, per length and per bound on
  the ellipse with parameter `ρ`.
* `apply_error`: the error of `RuleFamily.apply` for a function with a continuation to an ellipse.
* `sum_weight_le`, `apply_near`: the sum of the weights, and the effect of errors of the values.
* `integral_ratio_eq`, `integral_edge_eq`: the substitutions `r = exp (-u)` and `w = 1 - y²`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.SetFourA.Num.Budget

/-- The error per length and per bound on the ellipse. -/
noncomputable def ruleFactor (ρ : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  (δ + (4 + δ) * ρ⁻¹ ^ (2 * n)) / (1 - ρ⁻¹)

theorem ruleFactor_nonneg {ρ δ : ℝ} (hρ : 1 < ρ) (hδ : 0 ≤ δ) (n : ℕ) : 0 ≤ ruleFactor ρ n δ := by
  have : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  have : 0 < ρ := by linarith
  rw [ruleFactor]; positivity

variable {n m : ℕ} {node weight : Fin m → ℝ} {δ : ℝ}

theorem isRule_defect_nonneg (h : IsRule n node weight δ) (hn : 0 < n) : 0 ≤ δ :=
  (abs_nonneg _).trans (h.near 0 (by omega))

/-- The sum of the weights is at most `2 + δ`. -/
theorem sum_weight_le (h : IsRule n node weight δ) (hn : 0 < n) : ∑ i, weight i ≤ 2 + δ := by
  have k := (abs_le.mp (h.near 0 (by omega))).2
  have e : ∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t = 2 := by
    simp; norm_num
  rw [e] at k
  simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one] at k
  linarith

/-- The rule in the form of the general error bounds. -/
theorem isRule_rule (h : IsRule n node weight δ) (hn : 0 < n) :
    Quadrature.Ellipse.Rule Finset.univ node weight (2 * n) (fun _ => δ) (2 + δ) where
  mem i _ := ⟨(h.mem i).1.le, (h.mem i).2.le⟩
  weight := by
    rw [Finset.sum_congr rfl fun i _ => abs_of_pos (h.pos i)]
    exact sum_weight_le h hn
  defect k hk := by
    rw [← Quadrature.Ellipse.integral_chebyshev]
    exact h.near k hk

variable {R : RuleFamily} {α β : ℝ} {f : ℝ → ℝ}

theorem node_mem (h : IsRule n node weight δ) (hαβ : α < β) (i : Fin m) :
    α + (β - α) / 2 * (1 + node i) ∈ Ioo α β := by
  have h₁ := (h.mem i).1
  have h₂ := (h.mem i).2
  have l : 0 < (β - α) / 2 := by linarith
  constructor
  · have := mul_pos l (by linarith : 0 < 1 + node i)
    linarith
  · have := mul_lt_mul_of_pos_left (by linarith : 1 + node i < 2) l
    linarith

/-- **The error of a rule of the grid.** -/
theorem apply_error (h : IsRule n (R.node n) (R.weight n) δ) (hn : 0 < n) (hαβ : α < β) {ρ B : ℝ}
    (hρ : 1 < ρ) (hB : 0 ≤ B) (hf : ContinuesTo f (Ioo α β) (ellipse α β ρ) B) :
    |R.apply n α β f - ∫ t in Ioo α β, f t| ≤ (β - α) * (B * ruleFactor ρ n δ) := by
  obtain ⟨F, hF, e, b⟩ := hf
  have key := Quadrature.Ellipse.foci_rule_error (isRule_rule h hn) hαβ hρ (f := F) hF b
  have e₁ : ∑ i, (((β - α) / 2 * R.weight n i : ℝ) : ℂ) *
      F (((α + β) / 2 + (β - α) / 2 * R.node n i : ℝ) : ℂ) = (R.apply n α β f : ℂ) := by
    rw [RuleFamily.apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have m := node_mem h hαβ i
    rw [show (α + β) / 2 + (β - α) / 2 * R.node n i = α + (β - α) / 2 * (1 + R.node n i) by ring,
      e _ m, ← Complex.ofReal_mul]
  have e₂ : ∫ t in α..β, F t = ((∫ t in Ioo α β, f t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo e
  rw [e₁, e₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  refine key.trans ?_
  have hl : 0 ≤ (β - α) / 2 := by linarith
  have k := Quadrature.Ellipse.ruleError_le (W := 2 + δ) hρ (isRule_defect_nonneg h hn) (2 * n)
  calc _ ≤ (β - α) / 2 * (B * (2 * (δ + (2 + δ + 2) * ρ⁻¹ ^ (2 * n)) / (1 - ρ⁻¹))) := by gcongr
    _ = _ := by rw [ruleFactor]; ring

/-- Errors of the values under a rule of the grid. -/
theorem apply_near (h : IsRule n (R.node n) (R.weight n) δ) (hn : 0 < n) (hαβ : α < β)
    {f' : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (hf : ∀ t ∈ Ioo α β, |f' t - f t| ≤ e) :
    |R.apply n α β f' - R.apply n α β f| ≤ (β - α) * (1 + δ / 2) * e := by
  have l : 0 < (β - α) / 2 := by linarith
  rw [RuleFamily.apply, RuleFamily.apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, (β - α) / 2 * R.weight n i * e := by
        refine Finset.sum_le_sum fun i _ => ?_
        have w := (h.pos i).le
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg l.le w)]
        exact mul_le_mul_of_nonneg_left (hf _ (node_mem h hαβ i)) (mul_nonneg l.le w)
    _ = (β - α) / 2 * (∑ i, R.weight n i) * e := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (β - α) / 2 * (2 + δ) * e := by gcongr; exact sum_weight_le h hn
    _ = _ := by ring

/-! ### Substitutions -/

/-- The substitution `r = exp (-u)`. -/
theorem integral_ratio_eq (f : ℝ → ℝ) (B : ℝ) : ∫ r in Ioo (Real.exp (-B)) 1, f r =
    ∫ u in Ioo 0 B, Real.exp (-u) * f (Real.exp (-u)) := by
  have im : (fun u : ℝ => Real.exp (-u)) '' Ioo 0 B = Ioo (Real.exp (-B)) 1 := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr (by linarith [hu.2]), Real.exp_lt_one_iff.mpr (by linarith [hu.1])⟩
    · rintro ⟨h₁, h₂⟩
      have r₀ : 0 < r := (Real.exp_pos _).trans h₁
      refine ⟨-Real.log r, ⟨?_, ?_⟩, by simp [Real.exp_log r₀]⟩
      · linarith [Real.log_neg r₀ h₂]
      · linarith [(Real.lt_log_iff_exp_lt r₀).mpr h₁]
  rw [← im, integral_image_eq_integral_abs_deriv_smul (f' := fun u => -Real.exp (-u))
    measurableSet_Ioo (fun u _ => ?_) (fun u _ v _ h => ?_)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    simp only [abs_neg, Real.abs_exp, smul_eq_mul]
  · have := ((hasDerivAt_neg u).exp).hasDerivWithinAt (s := Ioo 0 B)
    simpa using this
  · linarith [Real.exp_injective h]

theorem image_edge : (fun y : ℝ => 1 - y ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, pow_pos hy.1 2]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨√(1 - w), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]; linarith
    · simp only; rw [Real.sq_sqrt (by linarith)]; ring

theorem injOn_edge : InjOn (fun y : ℝ => 1 - y ^ 2) (Ioo 0 1) := fun y hy z hz h => by
  have : y ^ 2 = z ^ 2 := by simpa using h
  exact (pow_left_inj₀ hy.1.le hz.1.le two_ne_zero).mp this

theorem deriv_edge (s : Set ℝ) (y : ℝ) :
    HasDerivWithinAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) s y := by
  have := ((hasDerivAt_pow 2 y).const_sub 1).hasDerivWithinAt (s := s)
  simpa using this

/-- The substitution `w = 1 - y²`. -/
theorem integral_edge_eq (x r : ℝ) : ratioIntegral x r = ∫ y in Ioo 0 1, edge x r y := by
  rw [ratioIntegral]
  nth_rewrite 1 [← image_edge]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun y _ => deriv_edge _ y)
    injOn_edge]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  simp only [abs_neg, abs_of_pos (mul_pos two_pos hy.1), smul_eq_mul, edge]

theorem integrableOn_edge {x r : ℝ} (h : IntegrableOn (fun w => weighted x r w) (Ioo 0 1)) :
    IntegrableOn (edge x r) (Ioo 0 1) := by
  rw [← image_edge, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y _ => deriv_edge _ y) injOn_edge] at h
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only [abs_neg, abs_of_pos (mul_pos two_pos hy.1), smul_eq_mul, edge]

end QED.FourLoop.SetFourA.Num.Budget

end
