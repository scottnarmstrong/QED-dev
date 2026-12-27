/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor series of integrals that depend on the dimension

`Series f`: for `d` near `4` the function `f d` is, on one interval `0 < s < ρ`, the sum of a power
series, and the coefficients converge for `d → 4` to those of `f 4`.

* `Series.of_integral`: the integral over a parameter of analytic functions of `s` with one
  integrable bound has this property.
* `Series.add`, `Series.factor`, `Series.average`: sums, factors that depend on `d`, and the
  integral `(∫ u in 0..s, (s - u) * f d u) / (8 * s)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- **Power series with convergent coefficients**, on an interval that does not depend on `d`. -/
def Series (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ w : ℝ → ℕ → ℝ,
    (∀ᶠ d in 𝓝 4, ∀ s, 0 < s → s < ρ → HasSum (fun k => w d k * s ^ k) (f d s)) ∧
    ∀ k, Tendsto (fun d => w d k) (𝓝 4) (𝓝 (w 4 k))

theorem Series.add {f g : ℝ → ℝ → ℝ} (hf : Series f) (hg : Series g) :
    Series fun d s => f d s + g d s := by
  obtain ⟨ρ, h0, w, h1, h2⟩ := hf
  obtain ⟨σ, k0, v, k1, k2⟩ := hg
  refine ⟨min ρ σ, lt_min h0 k0, fun d k => w d k + v d k, ?_, fun k => (h2 k).add (k2 k)⟩
  filter_upwards [h1, k1] with d a b s hs hs'
  refine ((a s hs (hs'.trans_le (min_le_left _ _))).add
    (b s hs (hs'.trans_le (min_le_right _ _)))).congr_fun fun k => ?_
  ring

theorem Series.factor {f : ℝ → ℝ → ℝ} (hf : Series f) {g : ℝ → ℝ} (hg : ContinuousAt g 4) :
    Series fun d s => g d * f d s := by
  obtain ⟨ρ, h0, w, h1, h2⟩ := hf
  refine ⟨ρ, h0, fun d k => g d * w d k, ?_, fun k => hg.tendsto.mul (h2 k)⟩
  filter_upwards [h1] with d a s hs hs'
  refine ((a s hs hs').mul_left (g d)).congr_fun fun k => ?_
  ring

/-- A function of `d` alone. -/
theorem Series.const {g : ℝ → ℝ} (hg : ContinuousAt g 4) : Series fun d _ => g d := by
  refine ⟨1, one_pos, fun d k => if k = 0 then g d else 0, .of_forall fun d s _ _ => ?_,
    fun k => ?_⟩
  · have h := hasSum_single (f := fun k : ℕ => (if k = 0 then g d else 0) * s ^ k) 0
      fun k hk => by simp [hk]
    simpa using h
  · by_cases hk : k = 0
    · simpa [hk] using hg.tendsto
    · simp [hk]

theorem Series.zero : Series fun _ _ => 0 :=
  ⟨1, one_pos, fun _ _ => 0, .of_forall fun _ _ _ _ => by simp, fun _ =>
    tendsto_const_nhds⟩

theorem Series.sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ t, Series (f i)) :
    Series fun d s => ∑ i ∈ t, f i d s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Series.zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Series.congr {f g : ℝ → ℝ → ℝ} (hf : Series f)
    (h : ∀ᶠ d in 𝓝 4, ∀ s, 0 < s → f d s = g d s) : Series g := by
  obtain ⟨ρ, h0, w, h1, h2⟩ := hf
  refine ⟨ρ, h0, w, ?_, h2⟩
  filter_upwards [h1, h] with d a b s hs hs'
  exact b s hs ▸ a s hs hs'

/-! ### Integrals of analytic functions -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Taylor coefficient of number `k` as an integral over the circle of radius `ρ`. -/
def ringCoeff (ρ : ℝ) (k : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (1 / (z - 0)) ^ k • (z - 0)⁻¹ • f z

theorem ringCoeff_sum {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 ρ)) {s : ℝ} (hs : 0 < s) (hs' : s < ρ) :
    HasSum (fun k => ringCoeff ρ k f * (s : ℂ) ^ k) (f s) := by
  lift ρ to NNReal using hρ.le
  have h := hf.hasFPowerSeriesOnBall hρ
  have h1 := h.hasSum (y := (s : ℂ)) (by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact hs')
  rw [zero_add] at h1
  refine h1.congr_fun fun k => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff, smul_eq_mul,
    mul_comm]
  congr 1
  exact (cauchyPowerSeries_apply f 0 ρ k 1).symm

theorem ringCoeff_le {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ} {B : ℝ}
    (hB : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ B) (k : ℕ) : ‖ringCoeff ρ k f‖ ≤ B * (ρ⁻¹) ^ k := by
  have h : ‖ringCoeff ρ k f‖ ≤ ρ * (ρ⁻¹ ^ k * ρ⁻¹ * B) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le fun z hz => ?_
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_smul, norm_smul, norm_pow, sub_zero, norm_div, norm_one, norm_inv, hz', one_div,
      mul_assoc]
    have := hB z hz'.le
    gcongr
  refine h.trans_eq ?_
  field_simp

/-- The coefficient as an integral over the angle. -/
private theorem ringCoeff_eq (ρ : ℝ) (k : ℕ) (f : ℂ → ℂ) : ringCoeff ρ k f =
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 ρ) θ * ((1 / circleMap 0 ρ θ) ^ k * ((circleMap 0 ρ θ)⁻¹ *
        f (circleMap 0 ρ θ))) := by
  simp only [ringCoeff, circleIntegral, smul_eq_mul, sub_zero]

/-- **An integral of analytic functions.** -/
theorem Series.of_integral {g : ℝ → Ω → ℂ → ℂ} {M : Ω → ℝ} {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {A : Set Ω} (hA : ∀ᵐ x ∂μ, x ∈ A) (hM : Integrable M μ)
    (h1 : ∀ d, |d - 4| ≤ ε → ∀ x ∈ A, DiffContOnCl ℂ (g d x) (Metric.ball 0 ρ))
    (h2 : ∀ d, |d - 4| ≤ ε → ∀ x ∈ A, ∀ z : ℂ, ‖z‖ ≤ ρ → ‖g d x z‖ ≤ M x)
    (h3 : ∀ d, Measurable fun p : Ω × ℂ => g d p.1 p.2)
    (h4 : ∀ x ∈ A, ∀ z, ContinuousAt (fun d => g d x z) 4) :
    Series fun d s => ∫ x, (g d x s).re ∂μ := by
  have hball : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| ≤ ε := by
    filter_upwards [Metric.closedBall_mem_nhds (4 : ℝ) hε] with d hd
    rwa [Metric.mem_closedBall, Real.dist_eq] at hd
  have h40 : |(4 : ℝ) - 4| ≤ ε := by simpa using hε.le
  have hc : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
  have hdm : Measurable (deriv (circleMap (0 : ℂ) ρ)) := measurable_deriv _
  have meas (d : ℝ) (k : ℕ) : AEStronglyMeasurable (fun x => ringCoeff ρ k (g d x)) μ := by
    simp only [ringCoeff_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hm : Measurable fun p : Ω × ℝ => deriv (circleMap (0 : ℂ) ρ) p.2 *
        ((1 / circleMap 0 ρ p.2) ^ k * ((circleMap 0 ρ p.2)⁻¹ * g d p.1 (circleMap 0 ρ p.2))) := by
      have m1 : Measurable fun p : Ω × ℝ => circleMap (0 : ℂ) ρ p.2 :=
        hc.measurable.comp measurable_snd
      have m2 : Measurable fun p : Ω × ℝ => g d p.1 (circleMap 0 ρ p.2) :=
        (h3 d).comp (measurable_fst.prodMk m1)
      exact (hdm.comp measurable_snd).mul (((measurable_const.div m1).pow_const k).mul
        (m1.inv.mul m2))
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).aestronglyMeasurable.const_mul _
  have bd {d : ℝ} (hd : |d - 4| ≤ ε) (k : ℕ) :
      ∀ᵐ x ∂μ, ‖ringCoeff ρ k (g d x)‖ ≤ M x * ρ⁻¹ ^ k :=
    hA.mono fun x hx => ringCoeff_le hρ (h2 d hd x hx) k
  have int {d : ℝ} (hd : |d - 4| ≤ ε) (k : ℕ) : Integrable (fun x => ringCoeff ρ k (g d x)) μ :=
    (hM.mul_const _).mono' (meas d k) (bd hd k)
  have lim (k : ℕ) : ∀ x ∈ A, ContinuousAt (fun d => ringCoeff ρ k (g d x)) 4 := by
    intro x hx
    simp only [ringCoeff_eq]
    refine continuousAt_const.mul ?_
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun θ => ‖deriv (circleMap (0 : ℂ) ρ) θ * ((1 / circleMap 0 ρ θ) ^ k *
        ((circleMap 0 ρ θ)⁻¹ * (M x : ℂ)))‖) ?_ ?_ ?_ ?_
    · refine .of_forall fun d => Measurable.aestronglyMeasurable ?_
      have m2 : Measurable fun θ : ℝ => g d x (circleMap 0 ρ θ) :=
        (h3 d).comp (measurable_const.prodMk hc.measurable)
      exact hdm.mul (((measurable_const.div hc.measurable).pow_const k).mul
        (hc.measurable.inv.mul m2))
    · filter_upwards [hball] with d hd
      refine ae_of_all _ fun θ _ => ?_
      have hz : ‖circleMap (0 : ℂ) ρ θ‖ ≤ ρ := by simp [abs_of_pos hρ]
      have hb := h2 d hd x hx _ hz
      simp only [norm_mul, Complex.norm_real]
      gcongr
      exact hb.trans (le_abs_self _)
    · refine Continuous.intervalIntegrable ?_ _ _
      have hne : ∀ θ, circleMap (0 : ℂ) ρ θ ≠ 0 := fun θ => circleMap_ne_center hρ.ne'
      have hd : Continuous (deriv (circleMap (0 : ℂ) ρ)) := by
        have : deriv (circleMap (0 : ℂ) ρ) = fun θ => circleMap 0 ρ θ * Complex.I := by
          funext θ
          simp [deriv_circleMap]
        rw [this]
        fun_prop
      exact (hd.mul (((continuous_const.div hc hne).pow k).mul
        ((hc.inv₀ hne).mul continuous_const))).norm
    · refine ae_of_all _ fun θ _ => ?_
      exact continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul (h4 x hx _)))
  refine ⟨ρ, hρ, fun d k => ∫ x, (ringCoeff ρ k (g d x)).re ∂μ, ?_, fun k => ?_⟩
  · filter_upwards [hball] with d hd s hs hs'
    have hr : s * ρ⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hρ]
      exact hs'
    have hr0 : 0 ≤ s * ρ⁻¹ := by positivity
    have hi (k : ℕ) : Integrable (fun x => (ringCoeff ρ k (g d x)).re * s ^ k) μ :=
      (int hd k).re.mul_const _
    have hn : Summable fun k => ∫ x, ‖(ringCoeff ρ k (g d x)).re * s ^ k‖ ∂μ := by
      have hg := (summable_geometric_of_lt_one hr0 hr).mul_left (∫ x, M x ∂μ)
      refine hg.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
      rw [← integral_mul_const]
      refine integral_mono_ae (hi k).norm (hM.mul_const _) ((bd hd k).mono fun x hx => ?_)
      simp only
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hs.le, mul_pow, mul_comm (s ^ k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hx) (by positivity)
    have hs1 := hasSum_integral_of_summable_integral_norm hi hn
    have e : ∫ x, ∑' k, (ringCoeff ρ k (g d x)).re * s ^ k ∂μ = ∫ x, (g d x s).re ∂μ := by
      refine integral_congr_ae (hA.mono fun x hx => ?_)
      have h := Complex.hasSum_re (ringCoeff_sum hρ (h1 d hd x hx) hs hs')
      refine (h.congr_fun fun k => ?_).tsum_eq
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rw [e] at hs1
    simpa only [integral_mul_const] using hs1
  · refine tendsto_integral_filter_of_dominated_convergence (fun x => M x * ρ⁻¹ ^ k)
      (.of_forall fun d => ?_) ?_ (hM.mul_const _) ?_
    · exact Complex.continuous_re.comp_aestronglyMeasurable (meas d k)
    · filter_upwards [hball] with d hd
      exact (bd hd k).mono fun x hx => (Complex.abs_re_le_norm _).trans hx
    · exact hA.mono fun x hx => (Complex.continuous_re.tendsto _).comp (lim k x hx)

/-! ### The integral with the weight of the pieces -/

private theorem weight_integral (k : ℕ) (s : ℝ) :
    ∫ u in (0 : ℝ)..s, (s - u) * u ^ k = s ^ (k + 2) / ((k + 1) * (k + 2)) := by
  have e : ∀ u : ℝ, (s - u) * u ^ k = s * u ^ k - u ^ (k + 1) := fun u => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ => s * u ^ k)
      |>.intervalIntegrable _ _) ((by fun_prop : Continuous fun u : ℝ => u ^ (k + 1))
      |>.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  rw [zero_pow (by omega), zero_pow (by omega)]
  field_simp
  ring

/-- **The integral with the weight `s - u`.** -/
theorem Series.average {f : ℝ → ℝ → ℝ} (hf : Series f) :
    Series fun d s => (∫ u in (0 : ℝ)..s, (s - u) * f d u) / (8 * s) := by
  obtain ⟨ρ, h0, w, h1, h2⟩ := hf
  refine ⟨ρ, h0, fun d k => Nat.casesOn k 0 fun j => w d j / (8 * ((j + 1) * (j + 2))), ?_,
    fun k => ?_⟩
  · filter_upwards [h1] with d hd s hs hs'
    obtain ⟨t, t1, t2⟩ := exists_between hs'
    have t0 := hs.trans t1
    have sm := (hd t t0 t2).summable
    obtain ⟨B, hB⟩ : ∃ B, ∀ k, |w d k * t ^ k| ≤ B := by
      obtain ⟨B, hB⟩ := sm.tendsto_atTop_zero.abs.bddAbove_range
      exact ⟨B, fun k => hB (mem_range_self k)⟩
    have hr : s / t < 1 := (div_lt_one t0).2 t1
    have hr0 : 0 ≤ s / t := by positivity
    have hi := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := (0 : ℝ)) (b := s) (F := fun k u => (s - u) * (w d k * u ^ k))
      (f := fun u => (s - u) * f d u) (bound := fun k _ => s * (B * (s / t) ^ k))
      (fun k => by
        refine Continuous.aestronglyMeasurable ?_
        fun_prop)
      (fun k => ae_of_all _ fun u hu => by
        rw [uIoc_of_le hs.le] at hu
        rw [norm_mul, Real.norm_of_nonneg (by linarith [hu.2] : 0 ≤ s - u), Real.norm_eq_abs]
        refine mul_le_mul (by linarith [hu.1]) ?_ (abs_nonneg _) hs.le
        have e : w d k * u ^ k = w d k * t ^ k * (u / t) ^ k := by
          rw [div_pow]
          field_simp
        have hu0 := hu.1.le
        rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u / t) ^ k)]
        refine mul_le_mul (hB k) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
          ((abs_nonneg _).trans (hB k))
        exact div_le_div_of_nonneg_right hu.2 t0.le)
      (ae_of_all _ fun _ _ => ((summable_geometric_of_lt_one hr0 hr).mul_left B).mul_left s)
      intervalIntegrable_const
      (ae_of_all _ fun u hu => by
        rw [uIoc_of_le hs.le] at hu
        exact (hd u hu.1 (hu.2.trans_lt hs')).mul_left _)
    have hj := hi.div_const (8 * s)
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.range_one, Finset.sum_singleton]
    change HasSum _ (_ - 0 * s ^ 0)
    rw [zero_mul, sub_zero]
    refine hj.congr_fun fun k => ?_
    have e : ∀ u : ℝ, (s - u) * (w d k * u ^ k) = w d k * ((s - u) * u ^ k) := fun u => by ring
    change w d k / (8 * ((k + 1) * (k + 2))) * s ^ (k + 1) = _
    simp only [e]
    rw [intervalIntegral.integral_const_mul, weight_integral]
    have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have k2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have s0 := hs.ne'
    rw [pow_succ s (k + 1)]
    field_simp
  · cases k with
    | zero => exact tendsto_const_nhds
    | succ j => exact (h2 j).div_const _

end

end QED.FourLoop.QuenchedLoop.Num
end
