/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.Polylog.FinitePartSwap
public import QED.Polylog.PVGlueFP
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exchange of a finite part and a principal value with a fixed pole line

`F t u` has a pole in `u` at `u = a` for all `t`. If `F t u = F₀ t u + r t * κ u`, where `κ` has
principal value `0` at `a` and the two iterated finite parts of `F₀` agree, then
`FP_t PV_u F = PV_u FP_t F` (`h2_swap`). If moreover `F + B` is integrable, its integral is
`FP_t PV_u F + PV_u FP_t B` (`h2_split`). The kernel used is `h2Kappa a u = 2ua/(u²-a²)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-- A finite part is also a principal value, at every point. -/
theorem h2_hasPVFP_of_hasFP {f : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (h : HasFP f c) :
    HasPVFP f a c := by
  obtain ⟨P, Q, hi, hv⟩ := hasFP_iff.1 h
  have hloc (x y : ℝ) : IntervalIntegrable (fun s => f (exp s)) volume x y := by
    have h1 : IntervalIntegrable (logTailR P Q) volume x y := by
      have hP := (P.continuous.intervalIntegrable (μ := volume) x y)
      have hQ := (Q.continuous.intervalIntegrable (μ := volume) x y)
      rw [intervalIntegrable_iff] at hP hQ ⊢
      refine (hP.norm.add hQ.norm).mono' (measurable_logTailR P Q).aestronglyMeasurable
        (.of_forall fun s => ?_)
      simp only [logTailR, Pi.add_apply]
      split_ifs
      · linarith [norm_nonneg (Q.eval s)]
      · linarith [norm_nonneg (P.eval s)]
    exact (hi.intervalIntegrable.add h1).congr fun s _ => by simp
  have hexp (ε s : ℝ) : pvCut a ε f (exp s) =
      f (exp s) - (Icc (log a - ε) (log a + ε)).indicator (fun s => f (exp s)) s := by
    have e : |log (exp s / a)| ≤ ε ↔ s ∈ Icc (log a - ε) (log a + ε) := by
      rw [log_div (exp_pos s).ne' ha.ne', log_exp, abs_le, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    unfold pvCut
    by_cases h1 : s ∈ Icc (log a - ε) (log a + ε)
    · rw [ite_eq_left (e.2 h1), indicator_of_mem h1, sub_self]
    · rw [ite_eq_right (fun h => h1 (e.1 h)), indicator_of_notMem h1, sub_zero]
  refine ⟨fun ε => c - ∫ s in (log a - ε)..(log a + ε), f (exp s), fun ε hε => hasFP_iff.2 ?_, ?_⟩
  · have hle : log a - ε ≤ log a + ε := by linarith
    have h2 : Integrable ((Icc (log a - ε) (log a + ε)).indicator fun s => f (exp s)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 (hloc _ _)
    have h3 := (hasFP_iff.1 h).add ((hasFPR_of_integrable h2).const_mul (-1))
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, neg_one_mul, ← sub_eq_add_neg] at h3
    exact h3.congr_ae (.of_forall fun s => by simp only [hexp]; ring)
  · have hc := intervalIntegral.continuous_primitive hloc 0
    have h1 : Continuous fun ε : ℝ => c - ((∫ s in (0)..(log a + ε), f (exp s)) -
        ∫ s in (0)..(log a - ε), f (exp s)) :=
      continuous_const.sub ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop)))
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero, sub_zero, sub_self] at h2
    refine h2.congr fun ε => ?_
    rw [intervalIntegral.integral_interval_sub_left (hloc _ _) (hloc _ _)]

/-- The kernel with a simple pole at `a`, odd in `log (u / a)`. -/
noncomputable def h2Kappa (a u : ℝ) : ℝ := 2 * u * a / ((u - a) * (u + a))

theorem h2Kappa_eq {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (h : u ≠ a) :
    u / (u - a) = h2Kappa a u + u / (u + a) := by
  have h1 : u - a ≠ 0 := sub_ne_zero.2 h
  rw [h2Kappa]
  field_simp
  ring

theorem h2Kappa_exp {a : ℝ} (ha : 0 < a) (s : ℝ) :
    h2Kappa a (exp s) = (sinh (s - log a))⁻¹ := by
  have h1 : exp s = a * exp (s - log a) := by rw [exp_sub, exp_log ha]; field_simp
  rw [h2Kappa, h1, sinh_eq, exp_neg]
  have h2 := exp_pos (s - log a)
  set E := exp (s - log a)
  by_cases h3 : E = 1
  · rw [h3]; simp
  have h4 : E - 1 ≠ 0 := sub_ne_zero.2 h3
  have h5 : a * E - a ≠ 0 := by rw [← mul_sub_one]; exact mul_ne_zero ha.ne' h4
  have h6 : a * E + a ≠ 0 := by positivity
  have h7 : E - E⁻¹ ≠ 0 := by
    have : E - E⁻¹ = (E - 1) * (E + 1) / E := by field_simp; ring
    rw [this]; positivity
  have h8 : E ^ 2 - 1 ≠ 0 := by
    rw [show E ^ 2 - 1 = (E - 1) * (E + 1) by ring]; positivity
  field_simp
  ring

theorem h2Kappa_hasPVFP {a : ℝ} (ha : 0 < a) : HasPVFP (h2Kappa a) a 0 := by
  refine ⟨fun _ => 0, fun ε hε => ?_, tendsto_const_nhds⟩
  set g : ℝ → ℝ := fun s => if |s| ≤ ε then 0 else (sinh s)⁻¹ with hg
  have e (s : ℝ) : pvCut a ε (h2Kappa a) (exp s) = g (s - log a) := by
    simp only [pvCut, hg, h2Kappa_exp ha, log_div (exp_pos s).ne' ha.ne', log_exp]
  have hodd (s : ℝ) : g (-s) = -g s := by
    simp only [hg, abs_neg, sinh_neg, inv_neg]; split_ifs <;> simp
  have hgi : Integrable g := by
    have hc : 0 < 1 - exp (-(2 * ε)) := by
      have : exp (-(2 * ε)) < 1 := exp_lt_one_iff.2 (by linarith)
      linarith
    refine ((integrable_exp_neg_mul_abs one_pos).const_mul (2 / (1 - exp (-(2 * ε))))).mono'
      (Measurable.aestronglyMeasurable (Measurable.ite (measurableSet_le (by fun_prop)
        measurable_const) measurable_const (by fun_prop))) (.of_forall fun s => ?_)
    simp only [hg]
    split_ifs with h
    · simp only [norm_zero]; positivity
    · have h1 : ε < |s| := not_le.1 h
      have h2 : exp |s| * (1 - exp (-(2 * ε))) / 2 ≤ sinh |s| := by
        have : exp (-|s|) ≤ exp |s| * exp (-(2 * ε)) := by
          rw [← exp_add]; exact exp_le_exp.2 (by linarith)
        rw [sinh_eq]; linarith
      have h3 : 0 < exp |s| * (1 - exp (-(2 * ε))) / 2 := by positivity
      rw [norm_inv, Real.norm_eq_abs, abs_sinh]
      refine (inv_anti₀ h3 h2).trans (le_of_eq ?_)
      rw [one_mul, show exp (-|s|) = (exp |s|)⁻¹ from exp_neg _]
      have h4 := exp_pos |s|
      generalize 1 - exp (-(2 * ε)) = c at hc
      field_simp
  have h0 : ∫ s, g s = 0 := by
    have h1 := integral_neg_eq_self g volume
    simp only [hodd, integral_neg] at h1
    linarith
  have h2 := hasFPR_of_integrable (hgi.comp_sub_right (log a))
  rw [integral_sub_right_eq_self g (log a), h0] at h2
  exact hasFP_iff.2 (h2.congr_ae (.of_forall fun s => (e s).symm))

/-- **Exchange with a pole line.** -/
theorem h2_swap {F F₀ : ℝ → ℝ → ℝ} {r κ G : ℝ → ℝ} {a v : ℝ} (ha : 0 < a) (hκ : HasPVFP κ a 0)
    (hr : FPable r) (h1 : HasIterFP (fun u t => F₀ t u) v) (h2 : HasIterFP F₀ v)
    (e1 : ∀ᵐ t ∂dlogMeasure, ∀ᵐ u ∂dlogMeasure, F t u = F₀ t u + r t * κ u)
    (e2 : ∀ᵐ u ∂dlogMeasure, ∀ᵐ t ∂dlogMeasure, F t u = F₀ t u + r t * κ u)
    (hG : ∀ᵐ t ∂dlogMeasure, HasPVFP (F t) a (G t)) :
    HasFP G v ∧ ∃ g : ℝ → ℝ, (∀ᵐ u ∂dlogMeasure, HasFP (fun t => F t u) (g u)) ∧
      HasPVFP g a v := by
  constructor
  · obtain ⟨G₀, h3, h4⟩ := h1
    refine h4.congr_ae ?_
    filter_upwards [h3, e1, hG] with t ht het hGt
    have h5 := (h2_hasPVFP_of_hasFP ha ht).add (hκ.const_mul (r t))
    rw [mul_zero, add_zero] at h5
    exact i1f_hasPVFP_unique (i1f_hasPVFP_congr_ae h5 (het.mono fun u hu => hu.symm)) hGt
  · obtain ⟨G₀, h3, h4⟩ := h2
    refine ⟨fun u => G₀ u + FP r * κ u, ?_, ?_⟩
    · filter_upwards [h3, e2] with u hu heu
      have h5 := hu.add (hr.hasFP.const_mul (κ u))
      rw [mul_comm (κ u)] at h5
      exact h5.congr_ae (heu.mono fun t ht => by beta_reduce; rw [ht]; ring)
    · have h5 := (h2_hasPVFP_of_hasFP ha h4).add (hκ.const_mul (FP r))
      rwa [mul_zero, add_zero] at h5

/-- **The fibre split**: only the sum of the two groups is integrable. -/
theorem h2_split {F B : ℝ → ℝ → ℝ} {G g : ℝ → ℝ} {a v : ℝ} (ha : 0 < a) (hG : HasFP G v)
    (hg : ∀ᵐ u ∂dlogMeasure, HasFP (fun t => F t u) (g u)) (hv : HasPVFP g a v)
    (hi : Integrable (fun y : ℝ × ℝ => F y.1 y.2 + B y.1 y.2) i1fDlog2) :
    ∃ (w : ℝ) (b : ℝ → ℝ), HasFP G v ∧
      (∀ᵐ u ∂dlogMeasure, HasFP (fun t => B t u) (b u)) ∧ HasPVFP b a w ∧
      ∫ y, (F y.1 y.2 + B y.1 y.2) ∂i1fDlog2 = v + w := by
  have h1 := hi.prod_left_ae
  have h2 := hi.integral_prod_right
  set T : ℝ → ℝ := fun u => ∫ t, (F t u + B t u) ∂dlogMeasure with hT
  have h3 : ∫ u, T u ∂dlogMeasure = ∫ y, (F y.1 y.2 + B y.1 y.2) ∂i1fDlog2 :=
    (integral_prod_symm _ hi).symm
  refine ⟨(∫ y, (F y.1 y.2 + B y.1 y.2) ∂i1fDlog2) - v, fun u => T u - g u, hG, ?_, ?_, by ring⟩
  · filter_upwards [h1, hg] with u hu hgu
    exact ((hasFP_of_integrable hu).sub hgu).congr_ae (.of_forall fun t => by simp)
  · have h4 := (h2_hasPVFP_of_hasFP ha (hasFP_of_integrable h2)).add (hv.const_mul (-1))
    rw [h3] at h4
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h4

end QED.ThreeLoopE
