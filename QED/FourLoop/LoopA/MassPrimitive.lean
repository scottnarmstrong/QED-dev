/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.MassIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QED.DimReg.LPLiftAnalytic
import QED.FourLoop.LoopA.MassAnalytic
import QED.Polylog.RealAnalyticPrimitive
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The integral over the photon mass as a solution of a differential equation

For a function `F` of the squared photon mass, `massPrimitive F T` is, for `T > 4`, the integral of
`massWeight * F` from the threshold `4` to `T`, times `√(T / (T - 4))`. The factor removes the
square root at the threshold.

* `massPrimitive_analytic`: if `F` is analytic for `T > 0`, then so is `massPrimitive F`, also at
  the threshold and below it;
* `massPrimitive_threshold`: it vanishes at the threshold;
* `massPrimitive_eqn`: `3 T² (T - 4) h' = - 6 T h + (T - 4) (T + 2) F` for all `T > 0`;
* `tendsto_massPrimitive`: its limit at infinity is the integral over `T > 4`;
* `massInt_spec`: the function `massInt` for `F = heavyLbl`;
* `tendsto_massInt`: **its limit is the coefficient of group IV(a)**.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopA

/-- The integral of `massWeight * F` from the threshold, times `√(T / (T - 4))`, in a form which is
regular at the threshold `T = 4`. -/
noncomputable def massPrimitive (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  (T - 4) * ∫ u in (0 : ℝ)..1, √(u * T / (4 + u * (T - 4))) *
    ((1 + 2 / (4 + u * (T - 4))) / (3 * (4 + u * (T - 4)))) * F (4 + u * (T - 4))

/-- **The function vanishes at the threshold.** -/
theorem massPrimitive_threshold (F : ℝ → ℝ) : massPrimitive F 4 = 0 := by
  simp [massPrimitive]

/-! ### Off the threshold -/

/-- The integrand on one side of the threshold: `ε = 1` above and `ε = -1` below. -/
private noncomputable def side (ε : ℝ) (F : ℝ → ℝ) (τ : ℝ) : ℝ :=
  √(ε * (τ - 4) / τ) * ((1 + 2 / τ) / (3 * τ)) * F τ

private theorem side_one (F : ℝ → ℝ) {τ : ℝ} (h : 0 < τ) : side 1 F τ = massWeight τ * F τ := by
  have e : 1 * (τ - 4) / τ = 1 - 4 / τ := by field_simp
  rw [side, massWeight, e]
  ring

private theorem between {u T : ℝ} (hT : 0 < T) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 < 4 + u * (T - 4) := by
  nlinarith [mul_nonneg h0 hT.le]

private theorem massPrimitive_eq {ε T : ℝ} (hε : ε ^ 2 = 1) (hT : 0 < T) (h : 0 < ε * (T - 4))
    (F : ℝ → ℝ) : massPrimitive F T = √(ε * T / (T - 4)) * ∫ τ in (4 : ℝ)..T, side ε F τ := by
  have h4 : T - 4 ≠ 0 := fun h' => by simp [h'] at h
  have hA : 0 ≤ ε * T / (T - 4) := by
    have e : ε * T / (T - 4) = T * (ε * (T - 4)) / (T - 4) ^ 2 := by field_simp
    rw [e]; positivity
  have hs := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (side ε F) (T - 4) 4
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hs
  rw [← hs, mul_left_comm, massPrimitive,
    ← intervalIntegral.integral_const_mul (√(ε * T / (T - 4)))]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hτ := between hT hu.1 hu.2
  have e : u * T / (4 + u * (T - 4)) =
      ε * T / (T - 4) * (ε * (4 + (T - 4) * u - 4) / (4 + (T - 4) * u)) := by
    rw [mul_comm (T - 4) u]
    field_simp
    linear_combination (-u * (T - 4)) * hε
  simp only [side]
  rw [e, Real.sqrt_mul hA, mul_comm (T - 4) u]
  ring

private theorem analyticAt_sqrt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (h : 0 < f x) :
    AnalyticAt ℝ (fun y => √(f y)) x := by
  refine ((hf.log h).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp.congr ?_
  filter_upwards [hf.continuousAt.eventually_const_lt h] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  rfl

variable {F : ℝ → ℝ}

private theorem analyticAt_side {ε T : ℝ} (hF : AnalyticOnNhd ℝ F (Ioi 0)) (hT : 0 < T)
    (h : 0 < ε * (T - 4)) : AnalyticAt ℝ (side ε F) T := by
  have hd : AnalyticAt ℝ (fun τ : ℝ => ε * (τ - 4) / τ) T :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div analyticAt_id hT.ne'
  have hw : AnalyticAt ℝ (fun τ : ℝ => (1 + 2 / τ) / (3 * τ)) T :=
    (analyticAt_const.add (analyticAt_const.div analyticAt_id hT.ne')).div
      (analyticAt_const.mul analyticAt_id) (by simpa using hT.ne')
  exact ((analyticAt_sqrt hd (div_pos h hT)).mul hw).mul (hF T hT)

private theorem continuousOn_side (ε : ℝ) (hF : AnalyticOnNhd ℝ F (Ioi 0)) :
    ContinuousOn (side ε F) (Ioi 0) := by
  have h0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ h => (mem_Ioi.1 h).ne'
  have h1 : ∀ τ ∈ Ioi (0 : ℝ), 3 * τ ≠ 0 := fun τ h => mul_ne_zero three_ne_zero (h0 τ h)
  unfold side
  exact ((Real.continuous_sqrt.comp_continuousOn
    (ContinuousOn.div (by fun_prop) continuousOn_id h0)).mul
      ((continuousOn_const.add (continuousOn_const.div continuousOn_id h0)).div
        (by fun_prop) h1)).mul hF.continuousOn

private theorem hasDerivAt_integral_side {ε T : ℝ} (hF : AnalyticOnNhd ℝ F (Ioi 0)) (hT : 0 < T) :
    HasDerivAt (fun T => ∫ τ in (4 : ℝ)..T, side ε F τ) (side ε F T) T := by
  have hc := continuousOn_side ε hF
  have hs : uIcc 4 T ⊆ Ioi 0 := fun τ h => (lt_min (by norm_num) hT).trans_le h.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi T hT) (hc.continuousAt (Ioi_mem_nhds hT))

private theorem eventually_side {ε T : ℝ} (hT : 0 < T) (h : 0 < ε * (T - 4)) :
    ∀ᶠ x in 𝓝 T, 0 < x ∧ 0 < ε * (x - 4) :=
  (eventually_gt_nhds hT).and
    ((by fun_prop : Continuous fun x : ℝ => ε * (x - 4)).continuousAt.eventually_const_lt h)

private theorem off_threshold {ε T : ℝ} (hF : AnalyticOnNhd ℝ F (Ioi 0)) (hε : ε ^ 2 = 1)
    (hT : 0 < T) (h : 0 < ε * (T - 4)) : AnalyticAt ℝ (massPrimitive F) T ∧
      3 * T ^ 2 * (T - 4) * deriv (massPrimitive F) T =
        -6 * T * massPrimitive F T + (T - 4) * (T + 2) * F T := by
  have h4 : T - 4 ≠ 0 := fun h' => by simp [h'] at h
  have hev := eventually_side hT h
  have he : massPrimitive F =ᶠ[𝓝 T] fun x => √(ε * x / (x - 4)) * ∫ τ in (4 : ℝ)..x, side ε F τ :=
    hev.mono fun x hx => massPrimitive_eq hε hx.1 hx.2 F
  have hA : 0 < ε * T / (T - 4) := by
    have e : ε * T / (T - 4) = T * (ε * (T - 4)) / (T - 4) ^ 2 := by field_simp
    rw [e]; positivity
  have hP := hasDerivAt_integral_side (ε := ε) hF hT
  constructor
  · refine AnalyticAt.congr (AnalyticAt.mul (analyticAt_sqrt ?_ hA) ?_) he.symm
    · exact (analyticAt_const.mul analyticAt_id).div (analyticAt_id.sub analyticAt_const) h4
    · exact QED.Polylog.analyticAt_of_deriv_punctured (analyticAt_side hF hT h) hP.continuousAt
        (eventually_nhdsWithin_of_eventually_nhds
          (hev.mono fun x hx => hasDerivAt_integral_side hF hx.1))
  · have hQ : HasDerivAt (fun x : ℝ => ε * x / (x - 4)) (ε * (-4) / (T - 4) ^ 2) T := by
      refine ((((hasDerivAt_id' T).const_mul ε).fun_div ((hasDerivAt_id' T).sub_const 4) h4)
        ).congr_deriv ?_
      congr 1
      ring
    have hD := (hQ.sqrt hA.ne').mul hP
    rw [he.deriv_eq, massPrimitive_eq hε hT h F]
    have hd : deriv (fun x => √(ε * x / (x - 4)) * ∫ τ in (4 : ℝ)..x, side ε F τ) T = _ := hD.deriv
    rw [hd]
    have r0 : 0 < √(ε * T / (T - 4)) := Real.sqrt_pos.2 hA
    have r2 : √(ε * T / (T - 4)) ^ 2 = ε * T / (T - 4) := Real.sq_sqrt hA.le
    have hs : √(ε * T / (T - 4)) * √(ε * (T - 4) / T) = 1 := by
      rw [← Real.sqrt_mul hA.le, ← Real.sqrt_one]
      congr 1
      field_simp
      linear_combination hε
    set r := √(ε * T / (T - 4))
    set I := ∫ τ in (4 : ℝ)..T, side ε F τ
    have e1 : 3 * T ^ 2 * (T - 4) * (ε * (-4) / (T - 4) ^ 2 / (2 * r) * I) = -6 * T * (r * I) := by
      have r3 : ε * T = r ^ 2 * (T - 4) := by rw [r2]; field_simp
      field_simp
      linear_combination (-12 * I) * r3
    have e2 : 3 * T ^ 2 * (T - 4) * (r * side ε F T) = (T - 4) * (T + 2) * F T := by
      calc _ = 3 * T ^ 2 * (T - 4) * ((r * √(ε * (T - 4) / T)) *
            ((1 + 2 / T) / (3 * T)) * F T) := by rw [side]; ring
        _ = _ := by rw [hs]; field_simp
    linear_combination e1 + e2

/-! ### At the threshold -/

/-- A real analytic germ is the restriction of a holomorphic function. -/
private theorem exists_extension {g : ℝ → ℝ} {x₀ : ℝ} (h : AnalyticAt ℝ g x₀) :
    ∃ G : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ G (Metric.ball 0 ρ) ∧
      ∀ x : ℝ, |x| < ρ → G x = (g (x₀ + x) : ℂ) := by
  obtain ⟨p, r, hp⟩ := h
  obtain ⟨ρ, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast h0
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (h1.trans_le hp.r_le)
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n => (p.coeff n : ℂ)
  have hq : (ρ : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n => ?_
    have e : ‖q n‖ = ‖p n‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
    rw [e]
    exact hC n
  have hs := (q.hasFPowerSeriesOnBall (h0.trans_le hq)).mono h0 hq
  refine ⟨q.sum, ρ, hρ, ?_, fun x hx => ?_⟩
  · have := hs.differentiableOn
    rwa [Metric.eball_coe] at this
  · have hz : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rwa [mem_ball_zero_iff, Complex.norm_real]
    have h4 : HasSum (fun n => (p.coeff n : ℂ) * (x : ℂ) ^ n) (q.sum (x : ℂ)) := by
      have h5 := hs.hasSum (y := (x : ℂ)) (by rwa [Metric.eball_coe])
      rw [zero_add] at h5
      refine h5.congr_fun fun n => ?_
      simp [q, mul_comm]
    have h6 : HasSum (fun n => x ^ n • p.coeff n) (g (x₀ + x)) := by
      have h7 := hp.hasSum (y := x) (by
        refine Metric.eball_subset_eball h1.le ?_
        rwa [Metric.eball_coe, mem_ball_zero_iff])
      exact h7.congr_fun fun n => (p.apply_eq_pow_smul_coeff).symm
    refine h4.unique ((Complex.hasSum_ofReal.2 h6).congr_fun fun n => ?_)
    push_cast [smul_eq_mul]
    ring

/-- The mean of an analytic function with the weight `√u` is analytic. -/
private theorem analyticAt_mean {g : ℝ → ℝ} {x₀ : ℝ} (h : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => ∫ u in (0 : ℝ)..1, √u * g (x₀ + u * (x - x₀))) x₀ := by
  obtain ⟨G, ρ, hρ, hG, hGg⟩ := exists_extension h
  have h2 : (0 : ℝ) < ρ / 2 := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (ρ / 2)).exists_bound_of_continuousOn
    (hG.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hρ)))
  have hmem {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (ρ / 2)) :
      (u : ℂ) * z ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hz
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) (half_le_self hρ.le)
  have ha : AnalyticOnNhd ℂ (fun z => ∫ u in Ioc (0 : ℝ) 1, ((√u : ℝ) : ℂ) * G (u * z))
      (Metric.ball 0 (ρ / 2)) := by
    refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated Metric.isOpen_ball
      (fun z hz => ?_) ?_ fun z₀ hz₀ => ?_
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (by fun_prop) ?_) measurableSet_Ioc
      exact hG.continuousOn.comp (by fun_prop) fun u hu => hsub (hmem hu hz)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu z hz => ?_
      exact analyticAt_const.mul (AnalyticAt.comp (g := G) (f := fun z : ℂ => (u : ℂ) * z)
        (hG.analyticAt (Metric.isOpen_ball.mem_nhds (hsub (hmem hu hz))))
        (analyticAt_const.mul analyticAt_id))
    · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z₀ hz₀
      refine ⟨r, hr, fun _ => B, integrable_const _, fun z hz => ?_⟩
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
      have hb' := hB _ (Metric.ball_subset_closedBall (hmem hu (hb hz)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 hu.2)).trans hb'
  have h0 : AnalyticAt ℂ (fun z => ∫ u in Ioc (0 : ℝ) 1, ((√u : ℝ) : ℂ) * G (u * z))
      ((x₀ - x₀ : ℝ) : ℂ) := ha _ (by simpa using h2)
  refine (AnalyticAt.comp (g := fun y : ℝ =>
    (∫ u in Ioc (0 : ℝ) 1, ((√u : ℝ) : ℂ) * G (u * (y : ℂ))).re) (f := fun x : ℝ => x - x₀)
      h0.re_ofReal (analyticAt_id.sub analyticAt_const)).congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hρ] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have e : ∫ u in Ioc (0 : ℝ) 1, ((√u : ℝ) : ℂ) * G (u * ((x - x₀ : ℝ) : ℂ)) =
      ((∫ u in Ioc (0 : ℝ) 1, √u * g (x₀ + u * (x - x₀)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu' : |u * (x - x₀)| < ρ := by
      rw [abs_mul, abs_of_pos hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt hx
    have := hGg _ hu'
    push_cast at this ⊢
    rw [this]
  change (∫ u in Ioc (0 : ℝ) 1, ((√u : ℝ) : ℂ) * G (u * ((x - x₀ : ℝ) : ℂ))).re = _
  rw [e, Complex.ofReal_re, intervalIntegral.integral_of_le zero_le_one]

private theorem analyticAt_threshold (hF : AnalyticOnNhd ℝ F (Ioi 0)) :
    AnalyticAt ℝ (massPrimitive F) 4 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  let g : ℝ → ℝ := fun τ => (√τ)⁻¹ * ((1 + 2 / τ) / (3 * τ)) * F τ
  have hg : AnalyticAt ℝ g 4 := by
    have hw : AnalyticAt ℝ (fun τ : ℝ => (1 + 2 / τ) / (3 * τ)) 4 :=
      (analyticAt_const.add (analyticAt_const.div analyticAt_id h4.ne')).div
        (analyticAt_const.mul analyticAt_id) (by norm_num)
    exact (((analyticAt_sqrt analyticAt_id h4).inv (Real.sqrt_pos.2 h4).ne').mul hw).mul (hF 4 h4)
  refine (((analyticAt_id.sub (analyticAt_const (v := (4 : ℝ)))).mul
    (analyticAt_sqrt analyticAt_id h4)).mul (analyticAt_mean hg)).congr ?_
  filter_upwards [eventually_gt_nhds h4] with T hT
  change (T - 4) * √T * (∫ u in (0 : ℝ)..1, √u * g (4 + u * (T - 4))) = _
  rw [massPrimitive, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hτ := between hT hu.1 hu.2
  simp only [g]
  rw [Real.sqrt_div (mul_nonneg hu.1 hT.le), Real.sqrt_mul hu.1]
  ring

/-! ### The theorems -/

/-- **The function is analytic for all `T > 0`**, also at the threshold. -/
theorem massPrimitive_analytic (hF : AnalyticOnNhd ℝ F (Ioi 0)) :
    AnalyticOnNhd ℝ (massPrimitive F) (Ioi 0) := by
  intro T hT
  rcases lt_trichotomy T 4 with h | h | h
  · exact (off_threshold (ε := -1) hF (by norm_num) hT (by linarith)).1
  · exact h ▸ analyticAt_threshold hF
  · exact (off_threshold (ε := 1) hF (by norm_num) hT (by linarith)).1

/-- **The differential equation**, for all `T > 0`. -/
theorem massPrimitive_eqn (hF : AnalyticOnNhd ℝ F (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    3 * T ^ 2 * (T - 4) * deriv (massPrimitive F) T =
      -6 * T * massPrimitive F T + (T - 4) * (T + 2) * F T := by
  rcases lt_trichotomy T 4 with h | h | h
  · exact (off_threshold (ε := -1) hF (by norm_num) hT (by linarith)).2
  · subst h
    rw [massPrimitive_threshold]
    ring
  · exact (off_threshold (ε := 1) hF (by norm_num) hT (by linarith)).2

/-- Above the threshold the function is an integral from the threshold. -/
theorem massPrimitive_eq_integral (F : ℝ → ℝ) {T : ℝ} (hT : 4 < T) :
    massPrimitive F T = √(T / (T - 4)) * ∫ τ in (4 : ℝ)..T, massWeight τ * F τ := by
  rw [massPrimitive_eq (ε := 1) (by norm_num) (by linarith) (by linarith), one_mul]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hT.le] at hτ
  exact side_one F (by linarith [hτ.1])

/-- **The limit at infinity.** -/
theorem tendsto_massPrimitive (hF : IntegrableOn (fun T => massWeight T * F T) (Ioi 4)) :
    Tendsto (massPrimitive F) atTop (𝓝 (∫ T in Ioi 4, massWeight T * F T)) := by
  have h1 : Tendsto (fun T : ℝ => √(T / (T - 4))) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℝ => T / (T - 4)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun T : ℝ => 1 + 4 * (T - 4)⁻¹) atTop (𝓝 (1 + 4 * 0)) :=
        ((tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (-4 : ℝ) tendsto_id)).const_mul 4).const_add 1
      rw [mul_zero, add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 4] with T hT
      have : T - 4 ≠ 0 := by linarith
      field_simp
      ring
    have h5 := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at h5
    exact h5
  have h3 := h1.mul (intervalIntegral_tendsto_integral_Ioi 4 hF tendsto_id)
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 4] with T hT
  exact (massPrimitive_eq_integral F hT).symm

/-! ### Group IV(a) -/

/-- The function `massPrimitive` for the integral with one massive photon. -/
noncomputable def massInt : ℝ → ℝ := massPrimitive heavyLbl

/-- **The integral over the photon mass as a solution**: it is analytic for `T > 0`, satisfies the
differential equation, and has the integral over `T > 4` as its limit at infinity. -/
theorem massInt_spec : AnalyticOnNhd ℝ massInt (Ioi 0) ∧
    (∀ T, 0 < T → 3 * T ^ 2 * (T - 4) * deriv massInt T =
      -(6 * T) * massInt T + (T - 4) * (T + 2) * heavyLbl T) ∧
    Tendsto massInt atTop (𝓝 (∫ T in Ioi 4, massWeight T * heavyLbl T)) := by
  refine ⟨massPrimitive_analytic analyticOnNhd_heavyLbl, fun T hT => ?_,
    tendsto_massPrimitive integrableOn_massWeight_mul_heavyLbl⟩
  have h := massPrimitive_eqn analyticOnNhd_heavyLbl hT
  rwa [neg_mul] at h

theorem massInt_threshold : massInt 4 = 0 := massPrimitive_threshold _

/-- **The coefficient of group IV(a) is the limit at infinity.** -/
theorem tendsto_massInt : Tendsto massInt atTop (𝓝 a1EightSetIVa) := by
  rw [a1EightSetIVa_eq_integral]
  exact massInt_spec.2.2

end QED.FourLoop.LoopA
end
