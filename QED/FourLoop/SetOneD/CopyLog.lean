/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import QED.FourLoop.Nested.PhotonParameters

/-!
# Differences of exponentials divided by the parameter

`frullani` is Frullani's integral for the exponential function, with absolute convergence.
`ratio_log` is a version in two variables with a function of the ratio: the integral of
`ψ (a / b) (exp (-(a + b) / x) - exp (-(a + b))) / (a b)` over `a, b > 0` is `log x` times the
integral of `ψ r / r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.FourLoop.Nested (quadrant)

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

theorem exp_diff_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t => (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t) (Ioi 0) := by
  have hi : IntegrableOn (fun t => (b - a) * Real.exp (-a * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul _
  refine Integrable.mono' hi (by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1 : Real.exp (-(b * t)) ≤ Real.exp (-(a * t)) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 1 - (b - a) * t ≤ Real.exp (-((b - a) * t)) := by
    linarith [Real.add_one_le_exp (-((b - a) * t))]
  have h3 : Real.exp (-(b * t)) = Real.exp (-(a * t)) * Real.exp (-((b - a) * t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) ht.le), div_le_iff₀ ht,
    h3, neg_mul]
  nlinarith [Real.exp_pos (-(a * t))]

/-- **Frullani's integral** for the exponential function, with absolute convergence and with the
integral of the absolute value. -/
theorem frullani {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t = Real.log (b / a) ∧
    ∫ t in Ioi (0 : ℝ), |(Real.exp (-(a * t)) - Real.exp (-(b * t))) / t| =
      |Real.log (b / a)| := by
  have hi : IntegrableOn (fun t => (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t) (Ioi 0) := by
    rcases le_total a b with h | h
    · exact exp_diff_integrable ha h
    · refine (exp_diff_integrable hb h).neg.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.neg_apply]
      ring
  have hv : ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t =
      Real.log (b / a) := by
    have hc : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
    have h0 : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
      have := hc.tendsto 0
      rw [neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have key := Frullani.integral_Ioi_eq (f := fun x : ℝ => Real.exp (-x)) (L := 1) (R := 0)
      (hc.locallyIntegrable.locallyIntegrableOn _) ha hb h0 Real.tendsto_exp_neg_atTop_nhds_zero
      (hi.congr (ae_of_all _ fun t => by simp only [smul_eq_mul]; ring))
    simp only [smul_eq_mul, sub_zero, mul_one] at key
    rw [← key]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  refine ⟨hi, hv, ?_⟩
  rcases le_total a b with h | h
  · rw [← hv]
    have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t :=
      fun t (ht : 0 < t) => div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) ht.le
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hp)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonneg (hp t ht)
  · rw [← hv]
    have hp : ∀ t ∈ Ioi (0 : ℝ), (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t ≤ 0 :=
      fun t (ht : 0 < t) => div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))) ht.le
    rw [abs_of_nonpos (setIntegral_nonpos measurableSet_Ioi hp), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonpos (hp t ht)

/-! ### The ratio as a variable -/

theorem quadrant_measurable : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

/-- The derivative of `(r, b) ↦ (r b, b)`. -/
def ratioDeriv (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![q.2, q.1; 0, 1])

theorem ratioDeriv_det (q : ℝ × ℝ) : (ratioDeriv q).det = q.2 := by
  rw [ratioDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem ratio_hasFDerivAt (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) (ratioDeriv q) q := by
  rw [ratioDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  refine ((h1.mul h2).prodMk h2).congr_fderiv ?_
  ext <;> simp

theorem ratio_image : (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) '' quadrant = quadrant := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨mul_pos h1 h2, h2⟩
  · rintro ⟨h1, h2⟩
    have h2' : (0 : ℝ) < p.2 := h2
    refine ⟨(p.1 / p.2, p.2), ⟨div_pos h1 h2, h2⟩, ?_⟩
    simp only [div_mul_cancel₀ _ h2'.ne']

/-- **The ratio of the two variables as a new variable.** -/
theorem ratio_change (F : ℝ × ℝ → ℝ) :
    (IntegrableOn F quadrant ↔ IntegrableOn (fun q => q.2 * F (q.1 * q.2, q.2)) quadrant) ∧
    ∫ t in quadrant, F t = ∫ q in quadrant, q.2 * F (q.1 * q.2, q.2) := by
  have hd : ∀ q ∈ quadrant, HasFDerivWithinAt (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) (ratioDeriv q)
      quadrant q := fun q _ => (ratio_hasFDerivAt q).hasFDerivWithinAt
  have hi : InjOn (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) quadrant := by
    rintro ⟨a, b⟩ ⟨_, h2⟩ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    have hb : (0 : ℝ) < b := h2
    rw [mul_left_inj' hb.ne'] at h
    rw [h]
  have e : ∀ q ∈ quadrant, |(ratioDeriv q).det| • F (q.1 * q.2, q.2) =
      q.2 * F (q.1 * q.2, q.2) := fun q hq => by
    have : (0 : ℝ) < q.2 := hq.2
    rw [ratioDeriv_det, abs_of_pos this, smul_eq_mul]
  constructor
  · have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume quadrant_measurable
      hd hi F
    rw [ratio_image] at h
    rw [h]
    exact integrableOn_congr_fun e quadrant_measurable
  · have h := integral_image_eq_integral_abs_det_fderiv_smul volume quadrant_measurable hd hi F
    rw [ratio_image] at h
    rw [h]
    exact setIntegral_congr_fun quadrant_measurable e

theorem quadrant_measure : (volume.restrict quadrant : Measure (ℝ × ℝ)) =
    (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
  rw [quadrant, Measure.volume_eq_prod, Measure.prod_restrict]

/-- **A function of the ratio times a difference of exponentials.** -/
theorem ratio_log {ψ : ℝ → ℝ} (hψ : IntegrableOn (fun r => ψ r / r) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ × ℝ => ψ (t.1 / t.2) *
      ((Real.exp (-(t.1 + t.2) / x) - Real.exp (-(t.1 + t.2))) / (t.1 * t.2))) quadrant ∧
    ∫ t in quadrant, ψ (t.1 / t.2) *
      ((Real.exp (-(t.1 + t.2) / x) - Real.exp (-(t.1 + t.2))) / (t.1 * t.2)) =
        Real.log x * ∫ r in Ioi (0 : ℝ), ψ r / r := by
  let E : ℝ → ℝ → ℝ := fun r b =>
    (Real.exp (-((1 + r) / x * b)) - Real.exp (-((1 + r) * b))) / b
  have hE (r : ℝ) (hr : 0 < r) := frullani (a := (1 + r) / x) (b := 1 + r) (by positivity)
    (by positivity)
  have hq (r : ℝ) (hr : 0 < r) : (1 + r) / ((1 + r) / x) = x := by field_simp
  have e : ∀ q ∈ quadrant, q.2 * (ψ (q.1 * q.2 / q.2) *
      ((Real.exp (-(q.1 * q.2 + q.2) / x) - Real.exp (-(q.1 * q.2 + q.2))) /
        (q.1 * q.2 * q.2))) = ψ q.1 / q.1 * E q.1 q.2 := fun q hq => by
    have h1 : (0 : ℝ) < q.1 := hq.1
    have h2 : (0 : ℝ) < q.2 := hq.2
    have e2 : -(q.1 * q.2 + q.2) = -((1 + q.1) * q.2) := by ring
    simp only [E, mul_div_cancel_right₀ _ h2.ne', e2]
    field_simp
  have hi : Integrable (fun q : ℝ × ℝ => ψ q.1 / q.1 * E q.1 q.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => ψ q.1 / q.1 * E q.1 q.2)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine (hψ.aestronglyMeasurable.comp_fst).mul (Measurable.aestronglyMeasurable ?_)
      fun_prop
    rw [integrable_prod_iff hm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (hE r hr).1.const_mul _
    · refine (hψ.abs.mul_const |Real.log x|).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h := (hE r hr).2.2
      rw [hq r hr] at h
      simp only [Real.norm_eq_abs, abs_mul]
      rw [integral_const_mul, h]
  obtain ⟨h1, h2⟩ := ratio_change fun t : ℝ × ℝ => ψ (t.1 / t.2) *
    ((Real.exp (-(t.1 + t.2) / x) - Real.exp (-(t.1 + t.2))) / (t.1 * t.2))
  constructor
  · rw [h1, integrableOn_congr_fun e quadrant_measurable, IntegrableOn, quadrant_measure]
    exact hi
  · rw [h2, setIntegral_congr_fun quadrant_measurable e, quadrant_measure, integral_prod _ hi,
      mul_comm, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only
    rw [integral_const_mul]
    have h := (hE r hr).2.1
    rw [hq r hr] at h
    rw [h]

end

end QED.FourLoop.QuenchedLoop.Copies
end
