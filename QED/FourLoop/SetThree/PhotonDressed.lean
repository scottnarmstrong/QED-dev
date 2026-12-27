/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.PhotonExchange
public import QED.FourLoop.SetThree.WeightDressed
public import QED.FourLoop.SetFour.LinkGain
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon with one vacuum polarization as a weight in the Schwinger parameter

At fixed regulators, for squared momenta `s` with real part above a negative number.

* `photonWeight_dressed`, `photonWeight_gauge`: `dressedWeight M₁ M₂ a b` and
  `gaugeWeight M₁ M₂ a b` satisfy `PhotonWeight c` for `0 < c ≤ a`, `c ≤ 1`.
* `PhotonWeight.differentiableOn`: a photon function is holomorphic for `Re z > -c`.
* `photC_eq_photonOf`: the regulated propagator `photC`.
* `photC_gainC_eq_photonOf`: the metric part of the renormalized photon, `photC * gainC`.
* `photC_transC_eq_photonOf`: the coefficient `photC² * transC` of the longitudinal part.

The last two are known at `s > 0` from `dressed_laplace`. Both sides are holomorphic, so they agree
in the half plane.

`photC_unit`, `photC_gainC_unit` and `photC_transC_unit` state the three identities in units of the
electron mass; `exists_rate_gt` gives a common `c` for the half plane of the rotation.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot QED.ChainPilot.KS
open QED.WickModel (Params)
open QED.OrderNine QED.Graded
open QED.FourLoop.Link
open QED.ThreeLoopE (ctReg)
open QED.TwoLoop.UnitVPLink (photonD)

namespace QED.FourLoop.SetThree

/-! ### The bound of the weights -/

section Bound

variable {a b c s t K : ℝ}

private theorem exp_gap (hab : a < b) (hs : 0 ≤ s) :
    ∃ q, exp (-(b * s)) = exp (-(a * s)) * q ∧ 0 ≤ q ∧ q ≤ 1 ∧ 1 - q ≤ (b - a) * s := by
  refine ⟨exp (-((b - a) * s)), by rw [← exp_add]; ring_nf, (exp_pos _).le, ?_, ?_⟩
  · exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sub_nonneg.2 hab.le) hs))
  · linarith [add_one_le_exp (-((b - a) * s))]

theorem abs_photonKer_le_linear (ha : 0 < a) (hab : a < b) (hs : 0 ≤ s) :
    |photonKer a b s| ≤ (a + b) ^ 2 * (s * exp (-(a * s))) := by
  obtain ⟨q, e, q0, q1, q2⟩ := exp_gap hab hs
  have hd : 0 < b - a := sub_pos.2 hab
  have hb : 0 < b := ha.trans hab
  have hE := exp_pos (-(a * s))
  have e1 : photonKer a b s = exp (-(a * s)) *
      (b ^ 2 * s * q - 2 * (a * b / (b - a) * (1 - q)) + a ^ 2 * s) := by
    unfold photonKer gamKer crossKer; rw [e]; ring
  have c0 : 0 ≤ a * b / (b - a) * (1 - q) := mul_nonneg (by positivity) (by linarith)
  have c1 : a * b / (b - a) * (1 - q) ≤ a * b * s := by
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans_eq ?_
    field_simp
  have c2 : b ^ 2 * s * q ≤ b ^ 2 * s := mul_le_of_le_one_right (by positivity) q1
  have c3 : 0 ≤ b ^ 2 * s * q := by positivity
  have c4 : 0 ≤ a ^ 2 * s := by positivity
  have c5 : 0 ≤ a * b * s := by positivity
  have b0 : |b ^ 2 * s * q - 2 * (a * b / (b - a) * (1 - q)) + a ^ 2 * s| ≤ (a + b) ^ 2 * s :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [e1, abs_mul, abs_of_pos hE]
  exact (mul_le_mul_of_nonneg_left b0 hE.le).trans_eq (by ring)

theorem abs_gaugeKer_le_linear (ha : 0 < a) (hab : a < b) (hs : 0 ≤ s) :
    |gaugeKer a b s| ≤ 4 * b * (s * exp (-(a * s))) := by
  obtain ⟨q, e, q0, q1, q2⟩ := exp_gap hab hs
  have hd : 0 < b - a := sub_pos.2 hab
  have hb : 0 < b := ha.trans hab
  have hE := exp_pos (-(a * s))
  have e1 : gaugeKer a b s = exp (-(a * s)) *
      (2 * (b / (b - a) * (1 - q)) - (1 - q) - a * s - b * s * q) := by
    unfold gaugeKer; rw [e]; field_simp; ring
  have c0 : 0 ≤ b / (b - a) * (1 - q) := mul_nonneg (by positivity) (by linarith)
  have c1 : b / (b - a) * (1 - q) ≤ b * s := by
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans_eq ?_
    field_simp
  have c2 : b * s * q ≤ b * s := mul_le_of_le_one_right (by positivity) q1
  have c3 : 0 ≤ b * s * q := by positivity
  have c4 : 0 ≤ a * s := by positivity
  have c5 : a * s ≤ b * s := mul_le_mul_of_nonneg_right hab.le hs
  have b0 : |2 * (b / (b - a) * (1 - q)) - (1 - q) - a * s - b * s * q| ≤ 4 * b * s :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [e1, abs_mul, abs_of_pos hE]
  exact (mul_le_mul_of_nonneg_left b0 hE.le).trans_eq (by ring)

/-- The majorant of the bubble weights stays integrable with an additional exponential. -/
private theorem integrable_env : IntegrableOn (fun s => exp s * vpEnv s) (Ioi 0) := by
  have h : IntegrableOn (fun s => vpEnv (1 / 2 * s)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff vpEnv 0 (one_half_pos (α := ℝ))).2
      (by simpa using integrableOn_vpEnv)
    exact this
  refine h.mono' (measurable_exp.mul measurable_vpEnv).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  have hs0 : (0 : ℝ) < s := hs
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (vpEnv_nonneg hs0)), vpEnv, vpEnv,
    ← mul_assoc, ← exp_add, show s + -2 * s = -2 * (1 / 2 * s) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have := log_le_log (by positivity) (show 1 + 1 / (2 * s) ≤ 1 + 1 / (2 * (1 / 2 * s)) by
    gcongr; linarith)
  linarith

/-- The convolution of a kernel that vanishes at zero with a bubble weight. -/
private theorem wconv_le {k f : ℝ → ℝ} (hca : c ≤ a) (h1 : c ≤ 1) (hK : 0 ≤ K)
    (hk : ∀ s, 0 ≤ s → |k s| ≤ K * (s * exp (-(a * s))))
    (hf : ∀ s, 0 < s → |f s| ≤ vpEnv s) (ht : 0 < t) :
    |wconv k f t| ≤ (K * ∫ s in Ioi (0 : ℝ), exp s * vpEnv s) * (t * exp (-(c * t))) := by
  have hi := integrable_env
  have hI : IntervalIntegrable (fun s => exp s * vpEnv s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hI' : IntervalIntegrable (fun s => exp (t - s) * vpEnv (t - s)) volume 0 t := by
    have := (hI.comp_sub_left t).symm
    simpa using this
  have key : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ‖k s * f (t - s)‖ ≤
      K * (t * exp (-(c * t))) * (exp (t - s) * vpEnv (t - s)) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hs hst
    have hs' : s < t := lt_of_le_of_ne hst.2 hs
    have hs0 := hst.1
    have p : 0 < t - s := sub_pos.2 hs'
    have e : exp (-(a * s)) ≤ exp (-(c * t)) * exp (t - s) := by
      rw [← exp_add, exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hca hs0.le, mul_le_mul_of_nonneg_right h1 p.le]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ K * (t * (exp (-(c * t)) * exp (t - s))) * vpEnv (t - s) := by
          refine mul_le_mul ((hk s hs0.le).trans ?_) (hf _ p) (abs_nonneg _) (by positivity)
          gcongr
      _ = _ := by ring
  rw [wconv, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le key (hI'.const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s => exp s * vpEnv s) t, sub_self, sub_zero,
    intervalIntegral.integral_of_le ht.le]
  have m := setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
    mul_nonneg (exp_pos s).le (vpEnv_nonneg hs)) (show Ioc 0 t ⊆ Ioi 0 from
      Ioc_subset_Ioi_self).eventuallyLE
  calc _ ≤ K * (t * exp (-(c * t))) * ∫ s in Ioi (0 : ℝ), exp s * vpEnv s :=
        mul_le_mul_of_nonneg_left m (by positivity)
    _ = _ := by ring

variable {M₁ M₂ : ℝ}

/-- **The weight of the metric part** is a photon weight. -/
theorem photonWeight_dressed (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (hab : a < b) (hc : 0 < c)
    (hca : c ≤ a) (hc1 : c ≤ 1) : PhotonWeight c (dressedWeight M₁ M₂ a b) :=
  ⟨hc, measurable_dressedWeight M₁ M₂ a b, _, fun _ ht => wconv_le hca hc1 (sq_nonneg _)
    (fun _ => abs_photonKer_le_linear (hc.trans_le hca) hab)
    (fun _ => abs_vpWeightReg_le h₁ h₂) ht⟩

/-- **The weight of the longitudinal part** is a photon weight. -/
theorem photonWeight_gauge (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (hab : a < b) (hc : 0 < c)
    (hca : c ≤ a) (hc1 : c ≤ 1) : PhotonWeight c (gaugeWeight M₁ M₂ a b) :=
  ⟨hc, measurable_gaugeWeight M₁ M₂ a b, _, fun _ ht => wconv_le hca hc1
    (by linarith [hc.trans_le hca]) (fun _ => abs_gaugeKer_le_linear (hc.trans_le hca) hab)
    (fun _ => abs_vpWeightReg_le h₁ h₂) ht⟩

end Bound

/-! ### Photon functions are holomorphic -/

theorem isOpen_right (r : ℝ) : IsOpen {z : ℂ | r < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_right (r : ℝ) : IsPreconnected {z : ℂ | r < z.re} :=
  (convex_halfSpace_re_gt r).isPreconnected

/-- **A photon function is holomorphic** for `Re z > -c`. -/
theorem PhotonWeight.differentiableOn {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) :
    DifferentiableOn ℂ (photonOf w) {z | -c < z.re} := by
  intro z₀ hz₀
  obtain ⟨C, hC0, hC⟩ := h.exists_bound
  have h0 : 0 < c + z₀.re := by have : -c < z₀.re := hz₀; linarith
  set r := (c + z₀.re) / 2 with hr
  have hr0 : 0 < r := half_pos h0
  have hre : ∀ z ∈ Metric.ball z₀ r, r < (z + c).re := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [dist_eq_norm] using hz)
    rw [Complex.sub_re] at h1
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [(abs_lt.1 h1).1]
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun a : ℝ => (w a : ℂ) * Complex.exp (-(a * z)))
      (volume.restrict (Ioi 0)) := fun z =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).mul (by fun_prop)
  have hb : IntegrableOn (fun a : ℝ => C * (a ^ (2 : ℝ) * exp (-r * a ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hr0).const_mul C
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (a : ℝ) => (w a : ℂ) * Complex.exp (-(a * z)))
    (F' := fun (z : ℂ) (a : ℝ) => -(a : ℂ) * ((w a : ℂ) * Complex.exp (-(a * z))))
    (x₀ := z₀) (bound := fun a => C * (a ^ (2 : ℝ) * exp (-r * a ^ (1 : ℝ))))
    (Metric.ball_mem_nhds z₀ hr0) (.of_forall hm)
    (h.integrable (hr0.trans (hre z₀ (Metric.mem_ball_self hr0))))
    ((by fun_prop : AEStronglyMeasurable (fun a : ℝ => -(a : ℂ)) _).mul (hm z₀)) ?_ hb ?_
  · exact H.2.differentiableAt.differentiableWithinAt
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha z hz => ?_
    have ha0 : (0 : ℝ) < a := ha
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    refine (mul_le_mul_of_nonneg_left (PhotonWeight.norm_le (z := z) hC ha0) ha0.le).trans ?_
    have e : exp (-(a * (z + c).re)) ≤ exp (-r * a) :=
      exp_le_exp.2 (by nlinarith [hre z hz])
    rw [rpow_one, rpow_two, pow_one]
    calc _ = C * (a ^ 2 * exp (-(a * (z + c).re))) := by ring
      _ ≤ _ := by gcongr
  · refine .of_forall fun a z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -((a : ℂ) * z)) (-(a : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).fun_neg
    exact (h1.cexp.const_mul (w a : ℂ)).congr_deriv (by ring)

/-- Two holomorphic functions on a half plane that agree at positive numbers are equal. -/
theorem eq_of_eq_pos {f g : ℂ → ℂ} {r : ℝ} (hr : r ≤ 0)
    (hf : DifferentiableOn ℂ f {z | r < z.re}) (hg : DifferentiableOn ℂ g {z | r < z.re})
    (h : ∀ x : ℝ, 0 < x → f x = g x) {z : ℂ} (hz : r < z.re) : f z = g z := by
  have h1 : (1 : ℂ) ∈ {z : ℂ | r < z.re} := by simp; linarith
  refine (hf.analyticOnNhd (isOpen_right r)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_right r)) (isPreconnected_right r) h1 ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 1) (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (1 : ℝ) < x := hx
      simp only [mem_compl_iff, mem_singleton_iff]
      exact_mod_cast this.ne'
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x (one_pos.trans hx)

/-! ### The functions of the renormalized photon -/

section Physical

variable {X : Params} {D : Ct} {s : ℂ}

private theorem side_re (h : Physical X) {M : ℝ} (hM : X.m < M) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hs : -(X.mγ ^ 2 / 2) < s.re) :
    X.m ^ 2 / 2 ≤ (sideDen X M 0 s z).re := by
  have e : (sideDen X M 0 s z).re =
      X.m ^ 2 + z.2 * (M ^ 2 - X.m ^ 2) + z.1 * (1 - z.1) * s.re := by
    simp only [sideDen, Complex.ofReal_zero, zero_mul, sub_zero, Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have h1 := mul_nonneg hz.2.1 (sub_pos.2 (pow_lt_pow_left₀ hM h.hm.le two_ne_zero)).le
  have h2 := mul_nonneg hz.1.1 (sub_nonneg.2 hz.1.2)
  have h3 : z.1 * (1 - z.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (z.1 - 1 / 2)]
  have h4 := pow_lt_pow_left₀ h.ht h.hγ.le two_ne_zero
  have h5 := mul_le_mul_of_nonneg_left hs.le h2
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ X.mγ ^ 2 / 2)
  rw [e]
  nlinarith

/-- The superposition of the poles of a pair is holomorphic near the Euclidean region. -/
theorem differentiableOn_hump (h : Physical X) {M : ℝ} (hM : X.m < M) {w : ℝ → ℝ}
    (hw : Continuous w) : DifferentiableOn ℂ (hump X M w 0) {s | -(X.mγ ^ 2 / 2) < s.re} := by
  intro s₀ hs₀
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hcS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hfin : volume S < ⊤ := hcS.measure_lt_top
  let k : ℝ × ℝ → ℂ := fun z => ((w z.1 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ)
  have hk : Continuous k := by fun_prop
  obtain ⟨B, hB⟩ := hcS.exists_bound_of_continuousOn hk.continuousOn
  have hm2 : 0 < X.m ^ 2 / 2 := half_pos (pow_pos h.hm 2)
  have hden : ∀ s : ℂ, Measurable fun z => sideDen X M 0 s z := fun s => by
    unfold sideDen; fun_prop
  have hn : ∀ s ∈ {s : ℂ | -(X.mγ ^ 2 / 2) < s.re}, ∀ z ∈ S,
      X.m ^ 2 / 2 ≤ ‖sideDen X M 0 s z‖ := fun s hs z hz =>
    (side_re h hM hz hs).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hinv : ∀ s ∈ {s : ℂ | -(X.mγ ^ 2 / 2) < s.re}, ∀ z ∈ S,
      ‖(sideDen X M 0 s z)⁻¹‖ ≤ (X.m ^ 2 / 2)⁻¹ := fun s hs z hz => by
    rw [norm_inv]; exact inv_anti₀ hm2 (hn s hs z hz)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := fun (s : ℂ) z => k z * (sideDen X M 0 s z)⁻¹)
    (F' := fun (s : ℂ) z => k z * (-(((z.1 * (1 - z.1) : ℝ) : ℂ)) / (sideDen X M 0 s z) ^ 2))
    (x₀ := s₀) (bound := fun _ => |B| * (1 * ((X.m ^ 2 / 2)⁻¹) ^ 2))
    ((isOpen_right _).mem_nhds hs₀)
    (.of_forall fun s => (hk.measurable.mul (hden s).inv).aestronglyMeasurable) ?_
    (hk.measurable.mul (by have := hden s₀; fun_prop)).aestronglyMeasurable ?_
    (integrableOn_const hfin.ne) ?_
  · exact H.2.differentiableAt.differentiableWithinAt
  · refine Integrable.mono' (g := fun _ => |B| * (X.m ^ 2 / 2)⁻¹) (integrableOn_const hfin.ne)
      (hk.measurable.mul (hden s₀).inv).aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun z hz => ?_)
    rw [norm_mul]
    exact mul_le_mul ((hB z hz).trans (le_abs_self B)) (hinv s₀ hs₀ z hz) (norm_nonneg _)
      (abs_nonneg _)
  · refine (ae_restrict_mem hS).mono fun z hz s hs => ?_
    have h1 : ‖(((z.1 * (1 - z.1) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hz.1.1 (sub_nonneg.2 hz.1.2))]
      nlinarith [hz.1.1, hz.1.2]
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_neg, ← inv_pow, norm_pow]
    exact mul_le_mul ((hB z hz).trans (le_abs_self B)) (mul_le_mul h1
      (pow_le_pow_left₀ (norm_nonneg _) (hinv s hs z hz) 2) (by positivity) zero_le_one)
      (by positivity) (abs_nonneg _)
  · refine (ae_restrict_mem hS).mono fun z hz s hs => ?_
    have hne : sideDen X M 0 s z ≠ 0 := norm_pos_iff.1 (hm2.trans_le (hn s hs z hz))
    have h1 : HasDerivAt (fun s => sideDen X M 0 s z) ((z.1 * (1 - z.1) : ℝ) : ℂ) s := by
      unfold sideDen
      simpa using (((hasDerivAt_id s).const_mul ((z.1 * (1 - z.1) : ℝ) : ℂ)).const_add
        ((X.m ^ 2 + z.2 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ)).sub_const (((0 : ℝ) : ℂ) * Complex.I)
    exact (h1.inv hne).const_mul _

theorem differentiableOn_transC (h : Physical X) (D : Ct) :
    DifferentiableOn ℂ (transC X D 0) {s | -(X.mγ ^ 2 / 2) < s.re} := by
  have hw : Continuous fun x : ℝ => x * (1 - x) := by fun_prop
  exact ((((differentiableOn_hump h h.h₁ hw).const_mul _).add
    ((differentiableOn_hump h h.h₂ hw).const_mul _)).const_mul _).sub_const _

private theorem pole_ne {γ : ℝ} (hγ : X.mγ ≤ γ) (h0 : 0 < X.mγ) (hs : -(X.mγ ^ 2 / 2) < s.re) :
    0 < (s + (γ : ℂ) ^ 2).re := by
  rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]
  have := pow_le_pow_left₀ h0.le hγ 2
  nlinarith [pow_pos h0 2]

theorem differentiableOn_photC (h : Physical X) :
    DifferentiableOn ℂ (photC X 0) {s | -(X.mγ ^ 2 / 2) < s.re} := by
  have k {γ : ℝ} (hγ : X.mγ ≤ γ) : DifferentiableOn ℂ
      (fun s : ℂ => (s + (γ : ℂ) ^ 2 - ((0 : ℝ) : ℂ) * Complex.I)⁻¹)
      {s | -(X.mγ ^ 2 / 2) < s.re} := by
    refine DifferentiableOn.inv (by fun_prop) fun s hs h0 => ?_
    have := pole_ne hγ h.hγ hs
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h0
    simp [h0] at this
  exact (k le_rfl).sub (k h.hL.le)

private theorem photC_real (x : ℝ) :
    photC X 0 x = (photonD X.mγ X.Λ x : ℂ) := by
  unfold photC photonD
  push_cast
  simp

private theorem scale {c : ℝ} (hm : 0 < X.m) (hs : -(c * X.m ^ 2) < s.re) :
    -c < (s / (X.m : ℂ) ^ 2).re := by
  have := pow_pos hm 2
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, lt_div_iff₀ this]
  linarith

private theorem scaled_diff {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) (hm : 0 < X.m) (r : ℂ) :
    DifferentiableOn ℂ (fun s => r * photonOf w (s / (X.m : ℂ) ^ 2)) {s | -(c * X.m ^ 2) < s.re} :=
  (h.differentiableOn.comp (t := {z : ℂ | -c < z.re}) (by fun_prop)
    fun _ hs => scale hm hs).const_mul r

/-- **The regulated propagator** in units of the electron mass. -/
theorem photC_eq_photonOf (h : Physical X) (hs : -(X.mγ ^ 2 / 2) < s.re) :
    photC X 0 s = 1 / (X.m : ℂ) ^ 2 *
      photonOf (ctReg (X.mγ / X.m) (X.Λ / X.m)) (s / (X.m : ℂ) ^ 2) := by
  have hm : (X.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.hm.ne'
  have key {γ : ℝ} (hγ : X.mγ ≤ γ) :
      0 < (s / (X.m : ℂ) ^ 2 + ((γ / X.m : ℝ) : ℂ) ^ 2).re := by
    have e : s / (X.m : ℂ) ^ 2 + ((γ / X.m : ℝ) : ℂ) ^ 2 =
        (s + (γ : ℂ) ^ 2) / ((X.m ^ 2 : ℝ) : ℂ) := by push_cast; field_simp
    rw [e, Complex.div_ofReal_re]
    exact div_pos (pole_ne hγ h.hγ hs) (pow_pos h.hm 2)
  rw [photonOf_pair (key le_rfl) (key h.hL.le)]
  have n {γ : ℝ} (hγ : X.mγ ≤ γ) : s + (γ : ℂ) ^ 2 ≠ 0 := fun h0 => by
    have := pole_ne hγ h.hγ hs
    simp [h0] at this
  have e {γ : ℝ} (hγ : X.mγ ≤ γ) : (s / (X.m : ℂ) ^ 2 + ((γ / X.m : ℝ) : ℂ) ^ 2)⁻¹ =
      (X.m : ℂ) ^ 2 * (s + (γ : ℂ) ^ 2)⁻¹ := by
    have := n hγ
    push_cast
    rw [div_pow, ← add_div, inv_div, div_eq_mul_inv]
  rw [e le_rfl, e h.hL.le, photC]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  field_simp

private theorem real_laplace (w : ℝ → ℝ) (x m : ℝ) :
    ((∫ t in Ioi (0 : ℝ), exp (-(x / m ^ 2 * t)) * w t : ℝ) : ℂ) =
      photonOf w ((x : ℂ) / (m : ℂ) ^ 2) := by
  rw [photonOf, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  push_cast
  ring_nf

private theorem valid (h : Physical X) (he : X.e ≠ 0) : Valid X X :=
  ⟨h.hm, he, h.h₁, h.h₂, h.hγ, h.hL⟩

private theorem masses (h : Physical X) : 1 ≤ X.M₁ / X.m ∧ 1 ≤ X.M₂ / X.m ∧
    X.mγ ^ 2 / X.m ^ 2 < X.Λ ^ 2 / X.m ^ 2 :=
  ⟨(one_le_div h.hm).2 h.h₁.le, (one_le_div h.hm).2 h.h₂.le,
    div_lt_div_of_pos_right (pow_lt_pow_left₀ h.hL h.hγ.le two_ne_zero) (pow_pos h.hm 2)⟩

/-- The rate `c` allowed for the dressed photon: `c ≤ 1` and `2 c m² ≤ m_γ²`. -/
def Rate (X : Params) (c : ℝ) : Prop := 0 < c ∧ c ≤ 1 ∧ 2 * (c * X.m ^ 2) ≤ X.mγ ^ 2

theorem Rate.le (h : Physical X) {c : ℝ} (hc : Rate X c) : c ≤ X.mγ ^ 2 / X.m ^ 2 := by
  have := pow_pos h.hm 2
  rw [le_div_iff₀ this]
  linarith [hc.2.2, mul_pos hc.1 this]

/-- The weight of the metric part at the parameters `X`. -/
noncomputable def metricWeight (X : Params) : ℝ → ℝ :=
  dressedWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2)

/-- The weight of the longitudinal part at the parameters `X`. -/
noncomputable def longWeight (X : Params) : ℝ → ℝ :=
  gaugeWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2)

theorem photonWeight_plain (h : Physical X) {c : ℝ} (hc : Rate X c) :
    PhotonWeight c (ctReg (X.mγ / X.m) (X.Λ / X.m)) :=
  (photonWeight_pair (div_pos h.hγ h.hm) (div_le_div_of_nonneg_right h.hL.le h.hm.le)).mono hc.1
    (by rw [div_pow]; exact hc.le h)

theorem photonWeight_metric (h : Physical X) {c : ℝ} (hc : Rate X c) :
    PhotonWeight c (metricWeight X) :=
  photonWeight_dressed (masses h).1 (masses h).2.1 (masses h).2.2 hc.1 (hc.le h) hc.2.1

theorem photonWeight_long (h : Physical X) {c : ℝ} (hc : Rate X c) :
    PhotonWeight c (longWeight X) :=
  photonWeight_gauge (masses h).1 (masses h).2.1 (masses h).2.2 hc.1 (hc.le h) hc.2.1

private theorem domain {c : ℝ} (hc : Rate X c) (hs : -(c * X.m ^ 2) < s.re) :
    -(X.mγ ^ 2 / 2) < s.re := by linarith [hc.2.2]

/-- **The metric part of the renormalized photon** is given by the weight `metricWeight X`. -/
theorem photC_gainC_eq_photonOf (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) {c : ℝ}
    (hc : Rate X c) (hs : -(c * X.m ^ 2) < s.re) :
    photC X 0 s * gainC X D 0 s = ((X.e ^ 2 / (4 * π ^ 2) / X.m ^ 2 : ℝ) : ℂ) *
      photonOf (metricWeight X) (s / (X.m : ℂ) ^ 2) := by
  have hr : -(c * X.m ^ 2) ≤ 0 := by have := hc.1; have := pow_pos h.hm 2; nlinarith
  refine eq_of_eq_pos (f := fun s => photC X 0 s * gainC X D 0 s) hr ?_
    (scaled_diff (photonWeight_metric h hc) h.hm _) (fun x hx => ?_) hs
  · have p := (differentiableOn_photC h).mono fun s hs => domain hc hs
    have t := (differentiableOn_transC h D).mono fun s hs => domain hc hs
    unfold gainC
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact p.mul (p.mul (differentiableOn_id.mul t))
  · rw [metricWeight, ← real_laplace]
    have e := (dressed_laplace (valid h he) hx).1
    simp only [gainC, photC_real, transC_zero h hd hx.le, onePol, Complex.ofReal_zero,
      zero_mul, sub_zero]
    norm_cast
    unfold dressed at e
    linear_combination (X.e ^ 2 / (4 * π ^ 2)) * e

/-- **The longitudinal part of the renormalized photon** is given by the weight `longWeight X`. -/
theorem photC_transC_eq_photonOf (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) {c : ℝ}
    (hc : Rate X c) (hs : -(c * X.m ^ 2) < s.re) :
    photC X 0 s ^ 2 * transC X D 0 s = ((X.e ^ 2 / (4 * π ^ 2) / X.m ^ 4 : ℝ) : ℂ) *
      photonOf (longWeight X) (s / (X.m : ℂ) ^ 2) := by
  have hr : -(c * X.m ^ 2) ≤ 0 := by have := hc.1; have := pow_pos h.hm 2; nlinarith
  refine eq_of_eq_pos (f := fun s => photC X 0 s ^ 2 * transC X D 0 s) hr ?_
    (scaled_diff (photonWeight_long h hc) h.hm _) (fun x hx => ?_) hs
  · have p := (differentiableOn_photC h).mono fun s hs => domain hc hs
    have t := (differentiableOn_transC h D).mono fun s hs => domain hc hs
    exact (p.pow 2).mul t
  · rw [longWeight, ← real_laplace]
    have e := (dressed_laplace (valid h he) hx).2
    simp only [photC_real, transC_zero h hd hx.le, onePol]
    norm_cast
    linear_combination (X.e ^ 2 / (4 * π ^ 2)) * e

/-! ### In units of the electron mass

The rotation of part B uses the photon functions at `ε = 0` and `s = m² z`, on the half plane
`-(G / m)² ≤ Re z` with `G = m_γ / 2`. -/

/-- A rate that is allowed for all photons on the half plane of the rotation. -/
theorem exists_rate_gt (h : Physical X) : ∃ c, Rate X c ∧ (X.mγ / 2 / X.m) ^ 2 < c := by
  have hm := h.hm
  have hγ := h.hγ
  have h1 := pow_pos hm 2
  have h2 := pow_pos hγ 2
  have h3 := pow_lt_pow_left₀ h.ht hγ.le two_ne_zero
  refine ⟨min 1 (X.mγ ^ 2 / (2 * X.m ^ 2)), ⟨by positivity, min_le_left _ _, ?_⟩, lt_min ?_ ?_⟩
  · have := mul_le_mul_of_nonneg_right (min_le_right 1 (X.mγ ^ 2 / (2 * X.m ^ 2))) h1.le
    refine (mul_le_mul_of_nonneg_left this two_pos.le).trans_eq ?_
    field_simp
  · rw [div_pow, div_lt_one h1]
    nlinarith
  · rw [div_pow, div_lt_div_iff₀ h1 (by positivity)]
    nlinarith [mul_pos h1 h2]

private theorem unit_scale (h : Physical X) {c : ℝ} {z : ℂ} (hz : -c < z.re) :
    -(c * X.m ^ 2) < ((X.m : ℂ) ^ 2 * z).re ∧ (X.m : ℂ) ^ 2 * z / (X.m : ℂ) ^ 2 = z := by
  refine ⟨?_, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 h.hm.ne'))⟩
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  nlinarith [pow_pos h.hm 2]

/-- **The regulated propagator** in units of the electron mass. -/
theorem photC_unit (h : Physical X) {c : ℝ} (hc : Rate X c) {z : ℂ} (hz : -c < z.re) :
    photC X 0 ((X.m : ℂ) ^ 2 * z) =
      1 / (X.m : ℂ) ^ 2 * photonOf (ctReg (X.mγ / X.m) (X.Λ / X.m)) z := by
  have e := unit_scale h hz
  rw [photC_eq_photonOf h (domain hc e.1), e.2]

/-- **The metric part of the renormalized photon** in units of the electron mass. -/
theorem photC_gainC_unit (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) {c : ℝ}
    (hc : Rate X c) {z : ℂ} (hz : -c < z.re) :
    photC X 0 ((X.m : ℂ) ^ 2 * z) * gainC X D 0 ((X.m : ℂ) ^ 2 * z) =
      ((X.e ^ 2 / (4 * π ^ 2) / X.m ^ 2 : ℝ) : ℂ) * photonOf (metricWeight X) z := by
  have e := unit_scale h hz
  rw [photC_gainC_eq_photonOf h he hd hc e.1, e.2]

/-- **The longitudinal part of the renormalized photon** in units of the electron mass. -/
theorem photC_transC_unit (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) {c : ℝ}
    (hc : Rate X c) {z : ℂ} (hz : -c < z.re) :
    photC X 0 ((X.m : ℂ) ^ 2 * z) ^ 2 * transC X D 0 ((X.m : ℂ) ^ 2 * z) =
      ((X.e ^ 2 / (4 * π ^ 2) / X.m ^ 4 : ℝ) : ℂ) * photonOf (longWeight X) z := by
  have e := unit_scale h hz
  rw [photC_transC_eq_photonOf h he hd hc e.1, e.2]

end Physical

end QED.FourLoop.SetThree

end
