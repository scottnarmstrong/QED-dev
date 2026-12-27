/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Weight
public import QED.FourLoop.SetThree.WeightKernel
public import QED.FourLoop.Statement.KsOuter
public import QED.FourLoop.Statement.OrderNineBlocks
import QED.ChainProof.SetCRegDispLim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laplace weight of the regulated dressed photon

The photon line with one renormalized vacuum polarization, at photon regulators and Pauli-Villars
masses. In units of the electron mass, with `x` the momentum squared, `a < b` the squares of the
two photon regulators and `D(x) = 1 / (x + a) - 1 / (x + b)`, the coefficient of the metric is
`jSum M₁ M₂ x * (x D(x)²)`, and the coefficient of `-k_μ k_ν` is `jSum M₁ M₂ x * D(x)²`.

* `dressedWeight_laplace`, `gaugeWeight_laplace`: these functions are the Laplace transforms of
  `dressedWeight M₁ M₂ a b` and `gaugeWeight M₁ M₂ a b`.
* `dressedWeight_bound`: `|dressedWeight M₁ M₂ a b t| ≤ 432 (1 + |log t|)` for all `M₁, M₂ ≥ 1`,
  all `0 < a < b` and all `t > 0`.
* `gaugeWeight_bound`: the longitudinal weight is bounded by a constant, with the same uniformity.
* `tendsto_dressedWeight`, `tendsto_vpWeightReg`: the limits, first `a → 0` and `b → ∞` at fixed
  `M₁, M₂`, then `M₁, M₂ → ∞`. The last limit is `vpWeight t`. For the longitudinal part it is
  `∫₀ᵗ vpWeight`.
* `dressedWeight_cutoffs`, `gaugeWeight_cutoffs`: the same with the quantifiers of `Cutoffs`.
* `integral_dressedWeight_cutoffs`, `integral_gaugeWeight_cutoffs`: the limit under an integral
  against a function that is integrable with the factor `1 + |log τ|`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPUnit QED.Chain.ChainB
open QED.WickModel (Params)
open QED.OrderNine

namespace QED.FourLoop.SetThree

variable {M M₁ M₂ a b t x : ℝ}

/-! ### The Laplace transform of the bubble weight -/

private theorem laplace_line (hx : 0 < x) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hM : M ≠ 0) :
    IntegrableOn (fun t => exp (-(x * t)) * (rho v * exp (-(4 / (1 - v ^ 2) * (M ^ 2 * t)))))
      (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), exp (-(x * t)) *
        (rho v * exp (-(4 / (1 - v ^ 2) * (M ^ 2 * t)))) =
          x⁻¹ * (rho v * (x / (x + 4 * M ^ 2 / (1 - v ^ 2)))) := by
  have h : v ^ 2 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have c0 : 0 ≤ 4 * M ^ 2 / (1 - v ^ 2) := div_nonneg (by positivity) (by linarith)
  obtain ⟨h1, e1⟩ := laplace_exp (x := x) (c := 4 * M ^ 2 / (1 - v ^ 2)) (by linarith)
  have e : (fun t => exp (-(x * t)) * (rho v * exp (-(4 / (1 - v ^ 2) * (M ^ 2 * t))))) =
      fun t => rho v * (exp (-(x * t)) * exp (-(4 * M ^ 2 / (1 - v ^ 2) * t))) := by
    funext t
    rw [show 4 / (1 - v ^ 2) * (M ^ 2 * t) = 4 * M ^ 2 / (1 - v ^ 2) * t by ring]
    ring
  rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, e1]
  field_simp

/-- **The weight of one flavour is the Laplace weight of its bubble divided by `x`.** -/
theorem vpWeight_laplace (hM : M ≠ 0) (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(x * t)) * vpWeight (M ^ 2 * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-(x * t)) * vpWeight (M ^ 2 * t) = specJ M x / x := by
  let F : ℝ → ℝ → ℝ := fun t v => exp (-(x * t)) * (rho v * exp (-(4 / (1 - v ^ 2) * (M ^ 2 * t))))
  have hm : Measurable (Function.uncurry F) := by
    simp only [F, rho]; fun_prop
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
      (laplace_line hx (Ioc_subset_Icc_self hv) hM).1, ?_⟩
    have hs := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_specJ_integrand hM hx.le)).const_mul x⁻¹
    refine hs.congr ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => ?_)
    have hv' := Ioc_subset_Icc_self hv
    refine (laplace_line hx hv' hM).2.symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le
      (mul_nonneg (rho_nonneg hv') (exp_pos _).le))).symm
  have e : ∀ t, ∫ v in Ioc (0 : ℝ) 1, F t v = exp (-(x * t)) * vpWeight (M ^ 2 * t) := fun t => by
    rw [vpWeight, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine ⟨hI.integral_prod_left.congr (Eventually.of_forall e), ?_⟩
  have sw := integral_integral_swap hI
  simp only [e] at sw
  rw [sw, setIntegral_congr_fun measurableSet_Ioc fun v hv =>
    (laplace_line hx (Ioc_subset_Icc_self hv) hM).2, integral_const_mul, specJ,
    intervalIntegral.integral_of_le zero_le_one]
  ring

/-- **The regulated weight is the Laplace weight of the regulated bubble divided by `x`.** -/
theorem vpWeightReg_laplace (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(x * t)) * vpWeightReg M₁ M₂ t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-(x * t)) * vpWeightReg M₁ M₂ t = jSum M₁ M₂ x / x := by
  obtain ⟨i0, e0⟩ := vpWeight_laplace one_ne_zero hx
  obtain ⟨i1, e1⟩ := vpWeight_laplace (by linarith : M₁ ≠ 0) hx
  obtain ⟨i2, e2⟩ := vpWeight_laplace (by linarith : M₂ ≠ 0) hx
  simp only [one_pow, one_mul] at i0 e0
  have e : (fun t => exp (-(x * t)) * vpWeightReg M₁ M₂ t) = fun t =>
      exp (-(x * t)) * vpWeight t + (pvC1 M₁ M₂ * (exp (-(x * t)) * vpWeight (M₁ ^ 2 * t)) +
        pvC2 M₁ M₂ * (exp (-(x * t)) * vpWeight (M₂ ^ 2 * t))) := by
    funext t; unfold vpWeightReg vpWeightTail; ring
  rw [e]
  have i3 := (i1.const_mul (pvC1 M₁ M₂)).add (i2.const_mul (pvC2 M₁ M₂))
  refine ⟨i0.add i3, (integral_add i0 i3).trans ?_⟩
  refine (congrArg (_ + ·) (integral_add (i1.const_mul _) (i2.const_mul _))).trans ?_
  rw [integral_const_mul, integral_const_mul, e0, e1, e2, jSum, deltaM]
  ring

/-! ### The weights of the dressed photon -/

/-- The Laplace weight of the regulated photon with one vacuum polarization, transverse part. -/
noncomputable def dressedWeight (M₁ M₂ a b : ℝ) : ℝ → ℝ :=
  wconv (photonKer a b) (vpWeightReg M₁ M₂)

/-- The Laplace weight of the longitudinal part. -/
noncomputable def gaugeWeight (M₁ M₂ a b : ℝ) : ℝ → ℝ :=
  wconv (gaugeKer a b) (vpWeightReg M₁ M₂)

/-- **The transverse weight.** -/
theorem dressedWeight_laplace (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ha : 0 < a) (hab : a < b)
    (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(x * t)) * dressedWeight M₁ M₂ a b t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-(x * t)) * dressedWeight M₁ M₂ a b t =
        jSum M₁ M₂ x * (x * (1 / (x + a) - 1 / (x + b)) ^ 2) := by
  obtain ⟨i1, e1⟩ := laplace_photonKer ha hab hx.le
  obtain ⟨i2, e2⟩ := vpWeightReg_laplace h₁ h₂ hx
  obtain ⟨i, e⟩ := wconv_laplace i1 i2
  refine ⟨i, e.trans ?_⟩
  rw [e1, e2]
  have := hx.ne'
  field_simp

/-- **The longitudinal weight.** -/
theorem gaugeWeight_laplace (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ha : 0 < a) (hab : a < b)
    (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(x * t)) * gaugeWeight M₁ M₂ a b t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), exp (-(x * t)) * gaugeWeight M₁ M₂ a b t =
        jSum M₁ M₂ x * (1 / (x + a) - 1 / (x + b)) ^ 2 := by
  obtain ⟨i1, e1⟩ := laplace_gaugeKer ha hab hx.le
  obtain ⟨i2, e2⟩ := vpWeightReg_laplace h₁ h₂ hx
  obtain ⟨i, e⟩ := wconv_laplace i1 i2
  refine ⟨i, e.trans ?_⟩
  rw [e1, e2]
  have := hx.ne'
  field_simp

theorem vpWeightReg_le_log (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (t : ℝ) (ht : 0 < t) :
    |vpWeightReg M₁ M₂ t| ≤ 6 * (1 + |log t|) :=
  (abs_vpWeightReg_le h₁ h₂ ht).trans (vpEnv_le_log ht)

/-- **The transverse weight is bounded by a logarithm, uniformly in all cutoffs.** -/
theorem dressedWeight_bound (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) : |dressedWeight M₁ M₂ a b t| ≤ 432 * (1 + |log t|) := by
  have h := abs_wconv_photonKer_le ha hab (by norm_num : (0 : ℝ) ≤ 6)
    (measurable_vpWeightReg M₁ M₂) (vpWeightReg_le_log h₁ h₂) ht
  unfold dressedWeight
  linarith

theorem measurable_vpEnv : Measurable vpEnv := by unfold vpEnv; fun_prop

/-- The majorant of the weights is integrable on the half line. -/
theorem integrableOn_vpEnv : IntegrableOn vpEnv (Ioi 0) := by
  have h (s : ℝ) (hs : 0 < s) := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1)
    (b := 2) (by linarith) one_pos two_pos).const_mul 4
  refine Integrable.mono' ((h (1 / 2) (by norm_num)).add (h 1 one_pos))
    measurable_vpEnv.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.norm_of_nonneg (vpEnv_nonneg ht0)]
  have l : log (1 + 1 / (2 * t)) ≤ 2 * t ^ ((1 : ℝ) / 2 - 1) := by
    have e : t ^ ((1 : ℝ) / 2 - 1) = √(1 / t) := by
      rw [sqrt_eq_rpow, show 1 / t = t⁻¹ from one_div t, inv_rpow ht0.le, ← rpow_neg ht0.le]
      norm_num
    rw [e]
    have s0 := sqrt_nonneg (1 / t)
    have s2 : √(1 / t) ^ 2 = 1 / t := sq_sqrt (by positivity)
    have b1 : 1 + 1 / (2 * t) ≤ (1 + √(1 / t)) ^ 2 := by
      have : 1 / (2 * t) ≤ 1 / t := by gcongr; linarith
      nlinarith
    have b2 := log_le_log (by positivity) b1
    rw [log_pow] at b2
    have b3 := log_le_sub_one_of_pos (show 0 < 1 + √(1 / t) by linarith)
    push_cast at b2
    linarith
  have p := exp_pos (-2 * t)
  simp only [Pi.add_apply, rpow_one, sub_self, rpow_zero, vpEnv]
  nlinarith [mul_le_mul_of_nonneg_left l p.le]

/-- The bound of the longitudinal weight. -/
noncomputable def gaugeBound : ℝ := 4 * ∫ s in Ioi (0 : ℝ), vpEnv s

/-- **The longitudinal weight is bounded, uniformly in all cutoffs.** -/
theorem gaugeWeight_bound (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) : |gaugeWeight M₁ M₂ a b t| ≤ gaugeBound := by
  refine (abs_wconv_gaugeKer_le ha hab (measurable_vpWeightReg M₁ M₂)
    (vpWeightReg_le_log h₁ h₂) ht).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [intervalIntegral.integral_of_le ht.le]
  have hE := integrableOn_vpEnv
  have hI : IntegrableOn (fun s => |vpWeightReg M₁ M₂ s|) (Ioc 0 t) := by
    refine Integrable.mono' (hE.mono_set Ioc_subset_Ioi_self)
      (measurable_vpWeightReg M₁ M₂).norm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_vpWeightReg_le h₁ h₂ hs.1
  refine (setIntegral_mono_on hI (hE.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun s hs => abs_vpWeightReg_le h₁ h₂ hs.1).trans ?_
  exact setIntegral_mono_set hE ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
    vpEnv_nonneg hs) Ioc_subset_Ioi_self.eventuallyLE

theorem measurable_dressedWeight (M₁ M₂ a b : ℝ) :
    Measurable ((Ioi (0 : ℝ)).indicator (dressedWeight M₁ M₂ a b)) :=
  measurable_wconv (measurable_photonKer a b) (measurable_vpWeightReg M₁ M₂)

theorem measurable_gaugeWeight (M₁ M₂ a b : ℝ) :
    Measurable ((Ioi (0 : ℝ)).indicator (gaugeWeight M₁ M₂ a b)) :=
  measurable_wconv (measurable_gaugeKer a b) (measurable_vpWeightReg M₁ M₂)

/-! ### Limits -/

/-- **The photon regulators are removed** at fixed masses of the copies, transverse part. -/
theorem tendsto_dressedWeight (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ => dressedWeight M₁ M₂ p.1 p.2 t) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (vpWeightReg M₁ M₂ t)) :=
  tendsto_wconv_photonKer (by norm_num : (0 : ℝ) ≤ 6) (measurable_vpWeightReg M₁ M₂)
    (vpWeightReg_le_log h₁ h₂) ht (continuousAt_vpWeightReg h₁ h₂ ht)

/-- **The photon regulators are removed**, longitudinal part. -/
theorem tendsto_gaugeWeight (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ => gaugeWeight M₁ M₂ p.1 p.2 t) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ s in (0 : ℝ)..t, vpWeightReg M₁ M₂ s)) :=
  tendsto_wconv_gaugeKer (measurable_vpWeightReg M₁ M₂) (vpWeightReg_le_log h₁ h₂) ht

private theorem masses_large :
    ∀ᶠ M : ℝ × ℝ in atTop ×ˢ atTop, 1 ≤ M.1 ∧ 1 ≤ M.2 := by
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (eventually_ge_atTop (1 : ℝ))] with M h
  exact h

/-- **The masses of the copies are removed**, longitudinal part. -/
theorem tendsto_integral_vpWeightReg (ht : 0 < t) :
    Tendsto (fun M : ℝ × ℝ => ∫ s in (0 : ℝ)..t, vpWeightReg M.1 M.2 s) (atTop ×ˢ atTop)
      (𝓝 (∫ s in (0 : ℝ)..t, vpWeight s)) := by
  simp only [intervalIntegral.integral_of_le ht.le]
  refine tendsto_integral_filter_of_dominated_convergence vpEnv
    (Eventually.of_forall fun M => (measurable_vpWeightReg M.1 M.2).aestronglyMeasurable) ?_
    (integrableOn_vpEnv.mono_set Ioc_subset_Ioi_self) ?_
  · filter_upwards [masses_large] with M hM
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => abs_vpWeightReg_le hM.1 hM.2 hs.1
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => tendsto_vpWeightReg hs.1

/-! ### The order of the cutoffs -/

/-- Two limits, first in the photon regulators and then in the masses of the copies, give a
statement with the quantifiers of `Cutoffs`. The arguments of `F` are the masses of the copies and
the squared photon regulators in units of the electron mass. -/
theorem cutoffs_of_limits {E : Type*} [PseudoMetricSpace E] {P : Params} (hm : 0 < P.m)
    {F : ℝ → ℝ → ℝ → ℝ → E} {G : ℝ → ℝ → E} {l : E}
    (h₁ : ∀ M₁ M₂, 1 ≤ M₁ → 1 ≤ M₂ →
      Tendsto (fun p : ℝ × ℝ => F M₁ M₂ p.1 p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (G M₁ M₂)))
    (h₂ : Tendsto (fun M : ℝ × ℝ => G M.1 M.2) (atTop ×ˢ atTop) (𝓝 l)) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (F (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2)
      (X.Λ ^ 2 / X.m ^ 2)) l < η := by
  have h := h₂.eventually (Metric.ball_mem_nhds l (half_pos hη))
  rw [prod_atTop_atTop_eq] at h
  obtain ⟨⟨K₁, K₂⟩, hK⟩ := eventually_atTop.1 h
  refine ⟨max K₁ K₂ * P.m, fun M₁ M₂ c₁ c₂ m₁ m₂ r₁ r₂ _ _ => ?_⟩
  have u₁ : 1 ≤ M₁ / P.m := (one_le_div hm).2 m₁.le
  have u₂ : 1 ≤ M₂ / P.m := (one_le_div hm).2 m₂.le
  have b1 := hK (M₁ / P.m, M₂ / P.m) ⟨(le_max_left K₁ K₂).trans ((lt_div_iff₀ hm).2 r₁).le,
    (le_max_right K₁ K₂).trans ((lt_div_iff₀ hm).2 r₂).le⟩
  have hs : Tendsto (fun p : ℝ × ℝ => (p.1 ^ 2 / P.m ^ 2, p.2 ^ 2 / P.m ^ 2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0 ×ˢ atTop) := by
    refine Tendsto.prodMap (f := fun x : ℝ => x ^ 2 / P.m ^ 2)
      (g := fun x : ℝ => x ^ 2 / P.m ^ 2) ?_ ?_
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun x : ℝ => x ^ 2 / P.m ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have : (0 : ℝ) < x := hx
        exact mem_Ioi.2 (by positivity)
    · exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
  have b2 := ((h₁ _ _ u₁ u₂).comp hs).eventually (Metric.ball_mem_nhds _ (half_pos hη))
  obtain ⟨δ, hδ, R, hR⟩ := QED.ChainProof.SetCRegDisp.exists_of_eventually_regRange b2
  refine ⟨δ, hδ, R, fun mγ Λ h0 _ h1 h2 => ?_⟩
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hR mγ Λ h0 h1 h2) b1).trans_eq
    (add_halves η))

/-- **The limit of the transverse weight in the order of the cutoffs.** -/
theorem dressedWeight_cutoffs {P : Params} (hm : 0 < P.m) (ht : 0 < t) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (dressedWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2)
      (X.Λ ^ 2 / X.m ^ 2) t) (vpWeight t) < η :=
  cutoffs_of_limits hm (F := fun M₁ M₂ a b => dressedWeight M₁ M₂ a b t)
    (fun _ _ h₁ h₂ => tendsto_dressedWeight h₁ h₂ ht) (tendsto_vpWeightReg ht) hη

/-- **The limit of the longitudinal weight in the order of the cutoffs.** -/
theorem gaugeWeight_cutoffs {P : Params} (hm : 0 < P.m) (ht : 0 < t) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (gaugeWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2)
      (X.Λ ^ 2 / X.m ^ 2) t) (∫ s in (0 : ℝ)..t, vpWeight s) < η :=
  cutoffs_of_limits hm (F := fun M₁ M₂ a b => gaugeWeight M₁ M₂ a b t)
    (fun _ _ h₁ h₂ => tendsto_gaugeWeight h₁ h₂ ht) (tendsto_integral_vpWeightReg ht) hη

/-! ### The limit under an integral -/

section Integral

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {τ : α → ℝ} {B : α → E}

private theorem aesm_weight {w : ℝ → ℝ} (hw : Measurable ((Ioi (0 : ℝ)).indicator w))
    (hτ : Measurable τ) (h0 : ∀ᵐ x ∂μ, 0 < τ x) :
    AEStronglyMeasurable (fun x => w (τ x)) μ :=
  (hw.comp hτ).aestronglyMeasurable.congr (h0.mono fun _ h => indicator_of_mem (mem_Ioi.2 h) w)

/-- A family of weights with a common bound and pointwise limits, under an integral. -/
private theorem tendsto_weight_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → ℝ → ℝ} {w e : ℝ → ℝ} (hW : ∀ i, Measurable ((Ioi (0 : ℝ)).indicator (W i)))
    (hτ : Measurable τ) (h0 : ∀ᵐ x ∂μ, 0 < τ x) (hB : AEStronglyMeasurable B μ)
    (he : Integrable (fun x => e (τ x) * ‖B x‖) μ)
    (b : ∀ᶠ i in l, ∀ t, 0 < t → |W i t| ≤ e t)
    (lim : ∀ t, 0 < t → Tendsto (fun i => W i t) l (𝓝 (w t))) :
    Tendsto (fun i => ∫ x, W i (τ x) • B x ∂μ) l (𝓝 (∫ x, w (τ x) • B x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => e (τ x) * ‖B x‖)
    (Eventually.of_forall fun i => (aesm_weight (hW i) hτ h0).smul hB) ?_ he ?_
  · filter_upwards [b] with i hi
    refine h0.mono fun x hx => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hi _ hx) (norm_nonneg _)
  · exact h0.mono fun x hx => (lim _ hx).smul_const _

private theorem photon_order : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 < p.2 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [h1.prod_mk (eventually_gt_atTop (1 : ℝ))] with p h
  exact ⟨h.1.1, h.1.2.trans h.2⟩

/-- **The transverse weight under an integral.** If `(1 + |log τ|) ‖B‖` is integrable, the
integral of `B` with the regulated weight at `τ` tends to the one with `vpWeight`, in the order of
the cutoffs. -/
theorem integral_dressedWeight_cutoffs {P : Params} (hm : 0 < P.m) (hτ : Measurable τ)
    (h0 : ∀ᵐ x ∂μ, 0 < τ x) (hB : AEStronglyMeasurable B μ)
    (hi : Integrable (fun x => (1 + |log (τ x)|) * ‖B x‖) μ) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (∫ x, dressedWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2)
      (X.Λ ^ 2 / X.m ^ 2) (τ x) • B x ∂μ) (∫ x, vpWeight (τ x) • B x ∂μ) < η := by
  refine cutoffs_of_limits hm (F := fun M₁ M₂ a b => ∫ x, dressedWeight M₁ M₂ a b (τ x) • B x ∂μ)
    (G := fun M₁ M₂ => ∫ x, vpWeightReg M₁ M₂ (τ x) • B x ∂μ) (fun M₁ M₂ h₁ h₂ => ?_) ?_ hη
  · refine tendsto_weight_integral (e := fun t => 432 * (1 + |log t|))
      (fun p => measurable_dressedWeight M₁ M₂ p.1 p.2) hτ h0 hB
      ((hi.const_mul 432).congr (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)) ?_
      fun t ht => tendsto_dressedWeight h₁ h₂ ht
    filter_upwards [photon_order] with p hp t ht
    exact dressedWeight_bound h₁ h₂ hp.1 hp.2 ht
  · refine tendsto_weight_integral (W := fun M : ℝ × ℝ => vpWeightReg M.1 M.2)
      (e := fun t => 6 * (1 + |log t|))
      (fun M => (measurable_vpWeightReg M.1 M.2).indicator measurableSet_Ioi) hτ h0 hB
      ((hi.const_mul 6).congr (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)) ?_
      fun t ht => tendsto_vpWeightReg ht
    filter_upwards [masses_large] with M hM t ht
    exact vpWeightReg_le_log hM.1 hM.2 t ht

/-- **The longitudinal weight under an integral**, against an integrable function. -/
theorem integral_gaugeWeight_cutoffs {P : Params} (hm : 0 < P.m) (hτ : Measurable τ)
    (h0 : ∀ᵐ x ∂μ, 0 < τ x) (hi : Integrable B μ) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (∫ x, gaugeWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2)
      (X.Λ ^ 2 / X.m ^ 2) (τ x) • B x ∂μ)
        (∫ x, (∫ s in (0 : ℝ)..τ x, vpWeight s) • B x ∂μ) < η := by
  have ev : ∀ M : ℝ × ℝ, 1 ≤ M.1 ∧ 1 ≤ M.2 → ∀ t, 0 < t →
      |∫ s in (0 : ℝ)..t, vpWeightReg M.1 M.2 s| ≤ gaugeBound := fun M hM t ht =>
    le_of_tendsto ((tendsto_gaugeWeight hM.1 hM.2 ht).abs)
      (photon_order.mono fun p hp => gaugeWeight_bound hM.1 hM.2 hp.1 hp.2 ht)
  have mv : ∀ M : ℝ × ℝ, 1 ≤ M.1 ∧ 1 ≤ M.2 → Measurable ((Ioi (0 : ℝ)).indicator
      fun t => ∫ s in (0 : ℝ)..t, vpWeightReg M.1 M.2 s) := fun M hM => by
    refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
      (f := fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (gaugeWeight M.1 M.2 p.1 p.2))
      (fun p => measurable_gaugeWeight M.1 M.2 p.1 p.2) (tendsto_pi_nhds.2 fun t => ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem ht] using tendsto_gaugeWeight hM.1 hM.2 ht
    · simpa only [indicator_of_notMem ht] using tendsto_const_nhds
  refine cutoffs_of_limits hm (F := fun M₁ M₂ a b => ∫ x, gaugeWeight M₁ M₂ a b (τ x) • B x ∂μ)
    (G := fun M₁ M₂ => ∫ x, (∫ s in (0 : ℝ)..τ x, vpWeightReg M₁ M₂ s) • B x ∂μ)
    (fun M₁ M₂ h₁ h₂ => ?_) ?_ hη
  · refine tendsto_weight_integral (W := fun p : ℝ × ℝ => gaugeWeight M₁ M₂ p.1 p.2)
      (w := fun t => ∫ s in (0 : ℝ)..t, vpWeightReg M₁ M₂ s) (e := fun _ => gaugeBound)
      (fun p => measurable_gaugeWeight M₁ M₂ p.1 p.2) hτ h0 hi.1 (hi.norm.const_mul _) ?_
      fun t ht => tendsto_gaugeWeight h₁ h₂ ht
    filter_upwards [photon_order] with p hp t ht
    exact gaugeWeight_bound h₁ h₂ hp.1 hp.2 ht
  · -- outside the range of the masses the family is replaced by zero
    classical
    have h := tendsto_weight_integral (l := (atTop ×ˢ atTop : Filter (ℝ × ℝ)))
      (W := fun (M : ℝ × ℝ) t => if 1 ≤ M.1 ∧ 1 ≤ M.2 then
        ∫ s in (0 : ℝ)..t, vpWeightReg M.1 M.2 s else 0) (e := fun _ => gaugeBound)
      (w := fun t => ∫ s in (0 : ℝ)..t, vpWeight s) (fun M => ?_) hτ h0 hi.1
      (hi.norm.const_mul _) ?_ fun t ht => ?_
    · refine h.congr' ?_
      filter_upwards [masses_large] with M hM
      simp only [ite_eq_left hM]
    · by_cases hM : 1 ≤ M.1 ∧ 1 ≤ M.2
      · simpa only [ite_eq_left hM] using mv M hM
      · simp only [ite_eq_right hM]; exact measurable_const.indicator measurableSet_Ioi
    · filter_upwards [masses_large] with M hM t ht
      simpa only [ite_eq_left hM] using ev M hM t ht
    · refine (tendsto_integral_vpWeightReg ht).congr' ?_
      filter_upwards [masses_large] with M hM
      simp only [ite_eq_left hM]

end Integral

/-! ### Physical units -/

/-- The Laplace representation of the regulated photon with one vacuum polarization in physical
units, for the functions `dressed` and `bubble` of the outer photon. The first equation is the
coefficient of the metric, the second one the coefficient of `-k_μ k_ν`. -/
theorem dressed_laplace {P X : Params} (h : QED.ChainPilot.KS.Valid P X) {s : ℝ} (hs : 0 < s) :
    QED.ChainPilot.KS.dressed P X s * photonD X.mγ X.Λ s =
        1 / P.m ^ 2 * ∫ t in Ioi (0 : ℝ), exp (-(s / P.m ^ 2 * t)) *
          dressedWeight (X.M₁ / P.m) (X.M₂ / P.m) (X.mγ ^ 2 / P.m ^ 2) (X.Λ ^ 2 / P.m ^ 2) t ∧
      QED.ChainPilot.KS.bubble P X s * photonD X.mγ X.Λ s ^ 2 =
        1 / P.m ^ 4 * ∫ t in Ioi (0 : ℝ), exp (-(s / P.m ^ 2 * t)) *
          gaugeWeight (X.M₁ / P.m) (X.M₂ / P.m) (X.mγ ^ 2 / P.m ^ 2) (X.Λ ^ 2 / P.m ^ 2) t := by
  have hm := h.hm
  have hg := h.hg
  have hL := hg.trans h.hL
  have ha : 0 < X.mγ ^ 2 / P.m ^ 2 := by positivity
  have hab : X.mγ ^ 2 / P.m ^ 2 < X.Λ ^ 2 / P.m ^ 2 :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ h.hL hg.le two_ne_zero) (by positivity)
  have hx : 0 < s / P.m ^ 2 := by positivity
  rw [(dressedWeight_laplace h.one.1 h.one.2 ha hab hx).2,
    (gaugeWeight_laplace h.one.1 h.one.2 ha hab hx).2]
  have e : 1 / (s / P.m ^ 2 + X.mγ ^ 2 / P.m ^ 2) - 1 / (s / P.m ^ 2 + X.Λ ^ 2 / P.m ^ 2) =
      P.m ^ 2 * photonD X.mγ X.Λ s := by
    unfold photonD
    rw [← add_div, ← add_div, one_div_div, one_div_div]
    ring
  rw [e]
  unfold QED.ChainPilot.KS.dressed QED.ChainPilot.KS.bubble
  constructor <;> field_simp

end QED.FourLoop.SetThree
