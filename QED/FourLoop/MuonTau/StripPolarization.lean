module

public import QED.FourLoop.MuonTau.MassOrder
public import QED.Quadrature.StripTail
import QED.DimReg.CubeMellin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Holomorphic spectral insertions on the logistic photon variable -/

@[expose] public section

open MeasureTheory Set Complex
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The real logistic map from the line to the open unit interval. -/
def logistic (p : ℝ) : ℝ := Real.exp p / (1 + Real.exp p)

theorem logistic_mem (p : ℝ) : logistic p ∈ Ioo 0 1 := by
  unfold logistic
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem logistic_one_sub (p : ℝ) : 1 - logistic p = 1 / (1 + Real.exp p) := by
  unfold logistic
  field_simp
  ring

theorem hasDerivAt_logistic (p : ℝ) : HasDerivAt logistic (logistic p * (1 - logistic p)) p := by
  have h := (Real.hasDerivAt_exp p).div ((Real.hasDerivAt_exp p).const_add 1) (by positivity)
  refine h.congr_deriv ?_
  rw [logistic_one_sub]
  unfold logistic
  field_simp
  ring

theorem logistic_injective : Function.Injective logistic := by
  intro p q h
  unfold logistic at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Real.exp_injective (by linarith)

theorem logistic_range : range logistic = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact logistic_mem p
  · intro hx
    have hx' : 0 < 1 - x := by linarith [hx.2]
    refine ⟨Real.log (x / (1 - x)), ?_⟩
    unfold logistic
    rw [Real.exp_log (div_pos hx.1 hx')]
    field_simp
    ring

/-- Logistic change of variables for any real integrand. -/
theorem integral_logistic (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ p : ℝ, logistic p * (1 - logistic p) * f (logistic p) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun p _ => (hasDerivAt_logistic p).hasDerivWithinAt) logistic_injective.injOn f
  rw [image_univ, logistic_range, Measure.restrict_univ] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hp := logistic_mem p
  change |logistic p * (1 - logistic p)| • f (logistic p) = _
  rw [abs_of_nonneg (mul_nonneg hp.1.le (by linarith [hp.2])), smul_eq_mul]

/-- The spectral measure after the threshold denominator is cleared. -/
def spectralWeightTwo (v : ℝ) : ℝ := v ^ 2 * (1 - v ^ 2 / 3)

/-- The analogous measure for the two-loop insertion. -/
def spectralWeightFour (v : ℝ) : ℝ := 2 * v * ThreeLoop.ksRhoFour v

/-- Rational kernel with the quadratic exponential cleared from the photon argument. -/
def resolvent (y v : ℝ) (z : ℂ) : ℂ :=
  (y : ℂ) ^ 2 * exp (2 * z) /
    (4 + 4 * exp z + ((y ^ 2 * (1 - v ^ 2) : ℝ) : ℂ) * exp (2 * z))

/-- Holomorphic polarization expressed using its fixed real spectral measure. -/
def stripInsertion (ρ : ℝ → ℝ) (y : ℝ) (z : ℂ) : ℂ :=
  ∫ v in Ioo (0 : ℝ) 1, (ρ v : ℂ) * resolvent y v z

private theorem exp_re_lower {z : ℂ} (hz : |z.im| ≤ 6 / 5) : Real.exp z.re / 4 ≤ (exp z).re := by
  rw [exp_re]
  have hc := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have hsq : z.im ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hcos : 1 / 4 ≤ Real.cos z.im := by linarith
  linarith [mul_le_mul_of_nonneg_left hcos (Real.exp_pos z.re).le]

private theorem denominator_bound {y v : ℝ} {z : ℂ} (hv : v ∈ Ioo 0 1)
    (hz : |z.im| ≤ 6 / 5) :
    (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)) / 4 ≤
      ‖4 + 4 * exp z + ((y ^ 2 * (1 - v ^ 2) : ℝ) : ℂ) * exp (2 * z)‖ := by
  set A := y ^ 2 * (1 - v ^ 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) (by nlinarith [hv.1, hv.2])
  have h1 := exp_re_lower hz
  have h2 := exp_re_lower (z := -z) (by simpa using hz)
  simp only [neg_re] at h2
  have he : exp (-z) * (4 + 4 * exp z + (A : ℂ) * exp (2 * z)) =
      4 * exp (-z) + 4 + (A : ℂ) * exp z := by
    have e1 : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
    have e2 : exp (-z) * exp (2 * z) = exp z := by rw [← exp_add]; congr 1; ring
    linear_combination (4 : ℂ) * e1 + (A : ℂ) * e2
  have h : (4 * Real.exp (-z.re) + 4 + A * Real.exp z.re) / 4 ≤
      ‖4 * exp (-z) + 4 + (A : ℂ) * exp z‖ := by
    calc _ ≤ (4 * exp (-z) + 4 + (A : ℂ) * exp z).re := by
          norm_num [add_re, mul_re]
          linarith [mul_le_mul_of_nonneg_left h1 hA0]
      _ ≤ _ := re_le_norm _
  rw [← he, norm_mul, norm_exp, neg_re] at h
  have hE := Real.exp_pos (-z.re)
  have hx := (div_le_iff₀ hE).2 (by simpa only [mul_comm (Real.exp (-z.re))] using h)
  refine le_of_eq_of_le ?_ hx
  rw [Real.exp_neg, div_inv_eq_mul, show Real.exp (2 * z.re) = Real.exp z.re ^ 2 by
    simpa using Real.exp_nat_mul z.re 2]
  field_simp

private theorem denominator_ne {y v : ℝ} {z : ℂ} (hv : v ∈ Ioo 0 1) (hz : |z.im| ≤ 6 / 5) :
    4 + 4 * exp z + ((y ^ 2 * (1 - v ^ 2) : ℝ) : ℂ) * exp (2 * z) ≠ 0 := by
  intro h
  have hb := denominator_bound (y := y) hv hz
  rw [h, norm_zero] at hb
  have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have : 0 < (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)) / 4 := by positivity
  linarith

private theorem resolvent_bound {y v : ℝ} {z : ℂ} (hv : v ∈ Ioo 0 1) (hz : |z.im| ≤ 6 / 5) :
    ‖resolvent y v z‖ ≤ 4 * (y ^ 2 * Real.exp (2 * z.re) /
      (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re))) := by
  have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hp : 0 < (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)) / 4 := by positivity
  have hRe : (2 * z).re = 2 * z.re := by norm_num [mul_re]
  unfold resolvent
  simp only [norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_exp, sq_abs, hRe]
  calc _ ≤ y ^ 2 * Real.exp (2 * z.re) /
      ((4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)) / 4) :=
        div_le_div_of_nonneg_left (by positivity) hp (denominator_bound hv hz)
    _ = _ := by field_simp

private theorem resolvent_real (y v p : ℝ) :
    resolvent y v (p : ℂ) = ((y ^ 2 * Real.exp (2 * p) /
      (4 + 4 * Real.exp p + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * p)) : ℝ) : ℂ) := by
  unfold resolvent
  norm_cast

private theorem real_resolvent_eq (y v p : ℝ) (hv : v ∈ Ioo 0 1) :
    y ^ 2 * Real.exp (2 * p) / (4 + 4 * Real.exp p + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * p)) =
      (y ^ 2 * (logistic p ^ 2 / (1 - logistic p))) /
        (4 + y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) * (1 - v ^ 2)) := by
  rw [logistic_one_sub, show Real.exp (2 * p) = Real.exp p ^ 2 by
    simpa using Real.exp_nat_mul p 2]
  unfold logistic
  have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have he : 0 < 1 + Real.exp p := by positivity
  have hd : 0 < 4 + 4 * Real.exp p + y ^ 2 * (1 - v ^ 2) * Real.exp p ^ 2 := by positivity
  field_simp

/-- A real spectral numerator for P is integrable. -/
theorem spectralWeightTwo_integrable : IntegrableOn spectralWeightTwo (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (show Continuous spectralWeightTwo by unfold spectralWeightTwo; fun_prop).intervalIntegrable _ _

/-- The positive two-loop spectral numerator is integrable. -/
theorem spectralWeightFour_integrable : IntegrableOn spectralWeightFour (Ioo 0 1) := by
  have hi := QED.Chain.integrableOn_ksRho.mono_set Ioo_subset_Ioc_self
  refine Integrable.mono' (hi.norm.const_mul 2) ?_ ?_
  · unfold spectralWeightFour
    exact ((aestronglyMeasurable_const.mul aestronglyMeasurable_id).mul hi.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    unfold spectralWeightFour
    change ‖2 * v * QED.Chain.ksRho v‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), Real.norm_of_nonneg hv.1.le]
    gcongr
    linarith [hv.2]

/-- The complex lift agrees with the original one-loop insertion on the line. -/
theorem stripInsertion_two_real (y p : ℝ) :
    stripInsertion spectralWeightTwo y (p : ℂ) = (bubble y (logistic p) : ℂ) := by
  unfold stripInsertion bubble
  have hx := logistic_mem p
  have hw : 0 < 1 - logistic p := by linarith [hx.2]
  have hu : 0 ≤ y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) := by positivity
  change _ = (QED.Chain.piHat (y ^ 2 * (logistic p ^ 2 / (1 - logistic p))) : ℂ)
  rw [QED.Chain.piHat_eq_spectral (by linarith), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [resolvent_real, real_resolvent_eq y v p hv, ← ofReal_mul, spectralWeightTwo]
  congr 1
  have hv' : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hd : 0 < 4 + y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) * (1 - v ^ 2) := by positivity
  field_simp
  ring

/-- The same identity for the fourth-order insertion. -/
theorem stripInsertion_four_real (y p : ℝ) :
    stripInsertion spectralWeightFour y (p : ℂ) = (polarization y (logistic p) : ℂ) := by
  unfold stripInsertion polarization ThreeLoop.piHatFour
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [resolvent_real, real_resolvent_eq y v p hv, ← ofReal_mul, spectralWeightFour]
  congr 1
  have hv' : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hx := logistic_mem p
  have hw : 0 < 1 - logistic p := by linarith [hx.2]
  have hu : 0 ≤ y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) := by positivity
  have hd : 0 < 4 + y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) * (1 - v ^ 2) := by positivity
  field_simp
  ring

private theorem resolvent_meas (y : ℝ) (z : ℂ) : Measurable (fun v : ℝ => resolvent y v z) := by
  unfold resolvent
  fun_prop

private theorem resolvent_differentiable {y v : ℝ} {z : ℂ} (hv : v ∈ Ioo 0 1)
    (hz : |z.im| ≤ 6 / 5) : DifferentiableAt ℂ (resolvent y v) z := by
  unfold resolvent
  exact (by fun_prop : DifferentiableAt ℂ (fun z => (y : ℂ) ^ 2 * exp (2 * z)) z).div
    (by fun_prop) (denominator_ne hv hz)

/-- Integrating the spectral resolvent preserves holomorphy in the open strip. -/
theorem stripInsertion_differentiable {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Ioo 0 1))
    (y : ℝ) {z : ℂ} (hz : |z.im| < 6 / 5) : DifferentiableAt ℂ (stripInsertion ρ y) z := by
  let r : ℝ := 6 / 5 - |z.im|
  have hr : 0 < r := by dsimp [r]; linarith
  have mem {w : ℂ} (hw : w ∈ Metric.ball z r) : |w.im| ≤ 6 / 5 ∧ w.re ≤ z.re + r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (abs_im_le_norm (w - z)).trans hw.le
    have h2 := (abs_re_le_norm (w - z)).trans hw.le
    simp only [sub_im, sub_re] at h1 h2
    constructor
    · calc |w.im| = |(w.im - z.im) + z.im| := by ring_nf
        _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
        _ ≤ 6 / 5 := by dsimp [r] at h1; linarith
    · linarith [(abs_le.mp h2).2]
  unfold stripInsertion
  refine QED.DimReg.differentiableAt_integral_of_holomorphic hr
    (hρ.norm.const_mul (y ^ 2 * Real.exp (2 * (z.re + r)))) ?_ ?_ ?_
  · intro w hw
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable).mul (resolvent_meas y w).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv w hw
    rw [norm_mul, norm_real, mul_comm ‖ρ v‖]
    refine mul_le_mul_of_nonneg_right ((resolvent_bound (y := y) hv (mem hw).1).trans ?_) (norm_nonneg _)
    have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    calc 4 * (y ^ 2 * Real.exp (2 * w.re) /
        (4 + 4 * Real.exp w.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * w.re)))
          ≤ 4 * (y ^ 2 * Real.exp (2 * w.re) / 4) := by
            gcongr
            linarith [Real.exp_pos w.re,
              show 0 ≤ y ^ 2 * (1 - v ^ 2) * Real.exp (2 * w.re) by positivity]
      _ ≤ y ^ 2 * Real.exp (2 * w.re) := by nlinarith [show 0 ≤ y ^ 2 * Real.exp (2 * w.re) by positivity]
      _ ≤ _ := by gcongr; exact (mem hw).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv w hw
    exact ((differentiableAt_const _).mul (resolvent_differentiable hv (mem hw).1)).differentiableWithinAt

/-- The pointwise strip bound is expressed by the same positive integral on the real line. -/
theorem norm_stripInsertion_le {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Ioo 0 1))
    (hρ0 : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ v) (y : ℝ) {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    ‖stripInsertion ρ y z‖ ≤ 4 * (stripInsertion ρ y (z.re : ℂ)).re := by
  let f : ℝ → ℝ := fun v => ρ v * (y ^ 2 * Real.exp (2 * z.re) /
    (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)))
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) := by
    exact hρ.aestronglyMeasurable.mul ((show Measurable (fun v : ℝ => y ^ 2 * Real.exp (2 * z.re) /
      (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re))) by fun_prop).aestronglyMeasurable)
  have hf0 (v : ℝ) (hv : v ∈ Ioo 0 1) : 0 ≤ f v := by
    have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    unfold f
    have := hρ0 v hv
    positivity
  have hfi : IntegrableOn f (Ioo 0 1) := by
    refine Integrable.mono' ((hρ.norm).const_mul (y ^ 2 * Real.exp (2 * z.re))) hfmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv' : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hd : 1 ≤ 4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re) := by
      linarith [show 0 ≤ y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re) by positivity,
        Real.exp_pos z.re]
    rw [Real.norm_of_nonneg (hf0 v hv)]
    have hpos := hρ0 v hv
    unfold f
    rw [Real.norm_of_nonneg hpos]
    rw [mul_comm (y ^ 2 * Real.exp (2 * z.re))]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hd) hpos
  have hr : stripInsertion ρ y (z.re : ℂ) = Complex.ofReal (∫ v in Ioo 0 1, f v) := by
    unfold stripInsertion
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [resolvent_real]
    norm_cast
  unfold stripInsertion at hr ⊢
  change ‖∫ v in Ioo (0 : ℝ) 1, (ρ v : ℂ) * resolvent y v z‖ ≤ 4 * _
  rw [hr, ofReal_re, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.const_mul 4) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hρ0 v hv)]
  calc ρ v * ‖resolvent y v z‖ ≤ ρ v * (4 * (y ^ 2 * Real.exp (2 * z.re) /
        (4 + 4 * Real.exp z.re + y ^ 2 * (1 - v ^ 2) * Real.exp (2 * z.re)))) :=
          mul_le_mul_of_nonneg_left (resolvent_bound hv hz) (hρ0 v hv)
    _ = 4 * f v := by unfold f; ring

/-- The complex one-loop insertion is bounded by four times its real counterpart. -/
theorem norm_stripTwo_le (y : ℝ) {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    ‖stripInsertion spectralWeightTwo y z‖ ≤ 4 * bubble y (logistic z.re) := by
  have h := norm_stripInsertion_le spectralWeightTwo_integrable (fun v hv => by
    unfold spectralWeightTwo
    exact mul_nonneg (sq_nonneg _) (by nlinarith [hv.1, hv.2])) y hz
  rw [stripInsertion_two_real, ofReal_re] at h
  exact h

/-- The complex two-loop insertion satisfies the same comparison. -/
theorem norm_stripFour_le (y : ℝ) {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    ‖stripInsertion spectralWeightFour y z‖ ≤ 4 * polarization y (logistic z.re) := by
  have h := norm_stripInsertion_le spectralWeightFour_integrable (fun v hv => by
    unfold spectralWeightFour
    exact mul_nonneg (by linarith [hv.1]) (QED.TotalProof.LeptonInt.ksRhoFour_nonneg hv.1 hv.2)) y hz
  rw [stripInsertion_four_real, ofReal_re] at h
  exact h

end
end QED.FourLoop.MuonTau
end
