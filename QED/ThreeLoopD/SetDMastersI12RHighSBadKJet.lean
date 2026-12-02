/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov
import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJet

/-!
# Set (d), master I₁₂: analyticity of the fixed-scale kernel

At fixed positive scale the subtraction bounds the regulator-dependent
integrand by the beta weight with exponent `-7/8`. The bound permits
differentiation of each Taylor coefficient.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSBadKJet_bound {e : ℂ} (he : ‖e‖ < 1 / 100) {z c : ℝ}
    (hz : 0 < z) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ‖(c : ℂ) ^ (-e - 1) * i12HSBadPhiSub e (z / c)‖ ≤
      27 * z ^ (-(1 / 4) : ℝ) * c ^ (-(7 / 8) : ℝ) := by
  have hR := abs_le.mp ((abs_re_le_norm e).trans he.le)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hc, sub_re, neg_re, one_re]
  calc
    _ ≤ c ^ (-e.re - 1) * (27 * (z / c) ^ (-(1 / 4) : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_i12HSBadPhiSub_le he (div_pos hz hc))
        (Real.rpow_nonneg hc.le _)
    _ = 27 * z ^ (-(1 / 4) : ℝ) * c ^ (-e.re - 3 / 4) := by
      rw [Real.div_rpow hz.le hc.le, show c ^ (-e.re - 3 / 4) =
        c ^ (-e.re - 1) / c ^ (-(1 / 4) : ℝ) by rw [← Real.rpow_sub hc]; congr 1; ring]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc hc₁ ?_)
        (by positivity)
      linarith [hR.1]

/-- At fixed positive scale the bulk kernel is analytic, with termwise Taylor derivatives. -/
theorem i12HSBadKParam_analytic_and_jet {z : ℝ} (hz : 0 < z) :
    AnalyticAt ℂ (fun ε => i12HSBadKParam ε z) 0 ∧
      ∀ n : ℕ, iteratedDeriv n (fun ε => i12HSBadKParam ε z) 0 =
        ∫ y in Ioo (0 : ℝ) 1, iteratedDeriv n (fun ε =>
          (((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1)) *
            i12HSBadPhiSub ε (z / (y * (1 - y)))) 0 := by
  let c : ℝ → ℝ := fun y => y * (1 - y)
  let F : ℂ → ℝ → ℂ := fun e y => (c y : ℂ) ^ (-e - 1) * i12HSBadPhiSub e (z / c y)
  let b : ℝ → ℝ := fun y => 27 * z ^ (-(1 / 4) : ℝ) * c y ^ (-(7 / 8) : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hc : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < c y :=
    fun y hy => mul_pos hy.1 (sub_pos.mpr hy.2)
  have ha : ∀ᵐ y ∂μ, ∀ e, AnalyticAt ℂ (fun ε => F ε y) e := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy e => ?_
    have h₁ := i12HSBad_analytic_cpow_exponent (hc y hy)
      (f := fun ε => -ε - 1) (e := e) (by fun_prop)
    exact h₁.mul (analyticAt_i12HSBadPhiSub (div_pos hz (hc y hy)) e)
  have hm (e : ℂ) : AEStronglyMeasurable (F e) μ := by
    apply Measurable.aestronglyMeasurable
    unfold F c i12HSBadPhiSub i12Phi0
    fun_prop
  have hb : ∀ᵐ y ∂μ, ∀ e : ℂ, ‖e‖ < 1 / 100 → ‖F e y‖ ≤ b y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy e he => ?_
    have hc₁ : c y ≤ 1 := by unfold c; nlinarith [sq_nonneg y]
    exact i12HSBadKJet_bound he hz (hc y hy) hc₁
  have hi : Integrable b μ := by
    have H := (i12HS_beta_c (p := 1 / 8) (by norm_num)).1.norm.const_mul
      (27 * z ^ (-(1 / 4) : ℝ))
    refine IntegrableOn.congr_fun H ?_ measurableSet_Ioo
    intro y hy
    dsimp only [b, c]
    rw [norm_cpow_eq_rpow_re_of_pos (hc y hy)]
    congr 2
    norm_num
  exact i12HSBad_analytic_integral_and_derivs (by norm_num) ha hm hb hi

end QED.ThreeLoopD
