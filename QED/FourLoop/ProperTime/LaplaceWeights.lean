/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Integrals over proper times with polynomial weights

`laplaceWeight n F x` is `x ^ n / n! * F x`, the weight of `n + 1` propagators with the same energy.

* `integral_laplaceWeight_deriv`: integration by parts lowers the degree by one; in degree `0` it
  leaves the value at `0`.
* `integral_integral_laplaceWeight`: two successive proper times are one with the weight of the sum.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace QED.FourLoop.ProperTime

noncomputable section

/-- `F` times the weight `x ^ n / n!`. -/
def laplaceWeight (n : ℕ) (F : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ n / n.factorial * F x

/-- The derivative of the factorial-normalized monomial lowers its degree by one. -/
private theorem hasDerivAt_weight_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))
      ((x : ℂ) ^ n / (n.factorial : ℂ)) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) x
    exact Complex.ofRealCLM.hasDerivAt
  convert (h.fun_pow (n + 1)).div_const ((n + 1).factorial : ℂ) using 1
  simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_div_mul_left _ _ hn]

/-- The product rule for the weighted primitive in positive degree. -/
private theorem hasDerivAt_laplaceWeight_succ (n : ℕ) {F G : ℝ → ℂ} {x : ℝ}
    (h : HasDerivAt F (-G x) x) :
    HasDerivAt (laplaceWeight (n + 1) F) (laplaceWeight n F x - laplaceWeight (n + 1) G x) x := by
  change HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) * F t)
    ((x : ℂ) ^ n / (n.factorial : ℂ) * F x -
      (x : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) * G x) x
  simpa only [mul_neg, sub_eq_add_neg] using (hasDerivAt_weight_succ n x).fun_mul h

/-- The weight in degree zero is identically one. -/
private theorem laplaceWeight_zero (F : ℝ → ℂ) : laplaceWeight 0 F = F := by
  funext x
  simp [laplaceWeight]

/-- Integration by parts gives a boundary term precisely in degree zero. -/
theorem integral_laplaceWeight_deriv (n : ℕ) {F G : ℝ → ℂ} (hF : ContinuousOn F (Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt F (-G x) x)
    (hlim : Tendsto (laplaceWeight n F) atTop (𝓝 0))
    (hG : IntegrableOn (laplaceWeight n G) (Ioi 0))
    (hprev : IntegrableOn (laplaceWeight (n - 1) F) (Ioi 0)) :
    (∫ x in Ioi 0, laplaceWeight n G x) =
      if n = 0 then F 0 else ∫ x in Ioi 0, laplaceWeight (n - 1) F x := by
  cases n with
  | zero =>
    rw [laplaceWeight_zero] at hlim hG
    simp only [laplaceWeight_zero]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hF 0 (mem_Ici.mpr le_rfl)) (fun x hx => hderiv x hx) hG.neg hlim
    rw [integral_neg, zero_sub, neg_inj] at h
    exact h
  | succ n =>
    simp only [Nat.succ_sub_one] at hprev
    simp only [Nat.succ_sub_one, ite_eq_right (Nat.succ_ne_zero _)]
    have hcont : ContinuousOn (laplaceWeight (n + 1) F) (Ici 0) :=
      ((Complex.continuous_ofReal.pow (n + 1)).div_const _).continuousOn.mul hF
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hcont 0 (mem_Ici.mpr le_rfl)) (fun x hx => hasDerivAt_laplaceWeight_succ n (hderiv x hx))
      (hprev.sub hG) hlim
    rw [integral_sub hprev hG] at h
    have hzero : laplaceWeight (n + 1) F 0 = 0 := by simp [laplaceWeight]
    rw [hzero, sub_zero] at h
    exact (sub_eq_zero.mp h).symm

/-- The real polynomial weight on a slice with fixed sum. -/
private def sliceWeight (j k : ℕ) (x u : ℝ) : ℝ :=
  x ^ j / j.factorial * ((u - x) ^ k / k.factorial)

/-- The Beta integral evaluates the factorial-normalized weight on each positive slice. -/
private theorem integral_sliceWeight (j k : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioo 0 u, sliceWeight j k x u) = u ^ (j + k + 1) / (j + k + 1).factorial := by
  have hj : 0 < ((j : ℂ) + 1).re := by simp; positivity
  have hk : 0 < ((k : ℂ) + 1).re := by simp; positivity
  have hsum : ((j : ℂ) + 1) + ((k : ℂ) + 1) = ((j + k + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have hexp : ((j : ℂ) + 1) + ((k : ℂ) + 1) - 1 = ((j + k + 1 : ℕ) : ℂ) := by
    rw [hsum, add_sub_cancel_right]
  -- Normalize the exponents and pass from the interval integral to the open slice.
  have hBeta := Complex.betaIntegral_scaled ((j : ℂ) + 1) ((k : ℂ) + 1) hu
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hj hk, hexp, hsum] at hBeta
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hBeta
  have hc : (∫ x in Ioo 0 u, (x : ℂ)^j / (j.factorial : ℂ) *
      (((u : ℂ) - x)^k / (k.factorial : ℂ))) =
      (u : ℂ) ^ (j + k + 1) / ((j + k + 1).factorial : ℂ) := by
    calc
      _ = (∫ x in Ioo 0 u, (x : ℂ)^j * ((u : ℂ) - x)^k) /
          ((j.factorial : ℂ) * (k.factorial : ℂ)) := by
        rw [← integral_div]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => div_mul_div_comm _ _ _ _)
      _ = _ := by
        rw [hBeta]
        have hj' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hk' : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp
  unfold sliceWeight
  exact_mod_cast hc

/-- The kernel obtained after writing the second variable as the sum of the two times. -/
private def sumKernel (j k : ℕ) (F : ℝ → ℂ) (x u : ℝ) : ℂ :=
  (Iio u).indicator (fun x => (sliceWeight j k x u : ℂ) * F u) x

/-- At fixed sum, the kernel is integrable on the positive half-line. -/
private theorem integrable_sumKernel_slice (j k : ℕ) (F : ℝ → ℂ) (u : ℝ) :
    IntegrableOn (fun x => sumKernel j k F x u) (Ioi 0) := by
  unfold sumKernel IntegrableOn
  rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  have hc : Continuous (fun x => (sliceWeight j k x u : ℂ) * F u) := by
    unfold sliceWeight
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- At fixed sum, integration against the kernel gives the weighted value at that sum. -/
private theorem integral_sumKernel_slice (j k : ℕ) (F : ℝ → ℂ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi 0, sumKernel j k F x u) = laplaceWeight (j + k + 1) F u := by
  unfold sumKernel
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const,
    integral_complex_ofReal, integral_sliceWeight j k hu]
  simp [laplaceWeight]

/-- The absolute integral on a positive slice equals the norm of its weighted value. -/
private theorem integral_norm_sumKernel_slice (j k : ℕ) (F : ℝ → ℂ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi 0, ‖sumKernel j k F x u‖) = ‖laplaceWeight (j + k + 1) F u‖ := by
  unfold sumKernel
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  calc
    _ = ∫ x in Ioo 0 u, sliceWeight j k x u * ‖F u‖ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hx₀ : 0 ≤ x := hx.1.le
      have hxu : 0 ≤ u - x := sub_nonneg.mpr hx.2.le
      have hw : 0 ≤ sliceWeight j k x u := by unfold sliceWeight; positivity
      simp only [norm_mul, Complex.norm_of_nonneg hw]
    _ = ‖laplaceWeight (j + k + 1) F u‖ := by
      rw [integral_mul_const, integral_sliceWeight j k hu]
      have hw : 0 ≤ u ^ (j + k + 1) / ((j + k + 1).factorial : ℝ) := by positivity
      rw [laplaceWeight, norm_mul]
      congr 1
      simpa using (Complex.norm_of_nonneg hw).symm

/-- The weighted one-dimensional integrability assumption suffices for Fubini. -/
private theorem integrable_sumKernel (j k : ℕ) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Ici 0)) (h : IntegrableOn (laplaceWeight (j + k + 1) F) (Ioi 0)) :
    Integrable (Function.uncurry (sumKernel j k F))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (sumKernel j k F))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    let f : ℝ × ℝ → ℂ := fun p => (sliceWeight j k p.1 p.2 : ℂ) * F p.2
    have hc : Continuous (fun p : ℝ × ℝ => (sliceWeight j k p.1 p.2 : ℂ)) := by
      unfold sliceWeight
      fun_prop
    have hcf : ContinuousOn f (Ioi 0 ×ˢ Ioi 0) :=
      hc.continuousOn.mul (hF.comp continuous_snd.continuousOn
        (fun _ hp => mem_Ici.mpr (mem_Ioi.mp hp.2).le))
    rw [Measure.prod_restrict]
    exact (hcf.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall
    (integrable_sumKernel_slice j k F), h.norm.congr ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  exact (integral_norm_sumKernel_slice j k F hu).symm

/-- Translation by the first time changes the inner integration domain to its upper ray. -/
private theorem integral_translate_sum (j k : ℕ) (F : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi (0 : ℝ),
      (x : ℂ) ^ j / j.factorial * ((y : ℂ) ^ k / k.factorial) * F (x + y)) =
      ∫ u in Ioi 0, sumKernel j k F x u := by
  let f : ℝ → ℂ := fun u => (sliceWeight j k x u : ℂ) * F u
  have hpre : (fun y : ℝ => x + y) ⁻¹' Ioi x = Ioi 0 := by
    ext y
    simp
  have htranslate := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f (Ioi x)
  rw [hpre] at htranslate
  calc
    _ = ∫ y in Ioi (0 : ℝ), f (x + y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      simp [f, sliceWeight]
    _ = ∫ u in Ioi x, f u := htranslate
    _ = _ := by
      have hk : sumKernel j k F x = (Ioi x).indicator f := rfl
      rw [hk, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hx.le)]

/-- Fubini over positive times followed by the Beta integral on each slice. -/
theorem integral_integral_laplaceWeight (j k : ℕ) {F : ℝ → ℂ} (hF : ContinuousOn F (Ici 0))
    (h : IntegrableOn (laplaceWeight (j + k + 1) F) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      (x : ℂ) ^ j / j.factorial * ((y : ℂ) ^ k / k.factorial) * F (x + y)) =
        ∫ u in Ioi 0, laplaceWeight (j + k + 1) F u := by
  calc
    _ = ∫ x in Ioi 0, ∫ u in Ioi 0, sumKernel j k F x u :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hx => integral_translate_sum j k F hx
    _ = ∫ u in Ioi 0, ∫ x in Ioi 0, sumKernel j k F x u :=
      integral_integral_swap (integrable_sumKernel j k hF h)
    _ = ∫ u in Ioi 0, laplaceWeight (j + k + 1) F u :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hu => integral_sumKernel_slice j k F hu

end

end QED.FourLoop.ProperTime

end
