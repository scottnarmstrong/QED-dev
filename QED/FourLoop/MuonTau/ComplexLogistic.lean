module

public import QED.FourLoop.MuonTau.ComplexDilog
public import QED.FourLoop.MuonTau.StripPolarization
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Complex logistic variables in a strip inside the right half-plane -/

@[expose] public section

open Complex Set
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The strip used for the inner spectral quadrature. -/
def innerStrip (z : ℂ) : Prop := |z.im| ≤ 31/20

theorem inner_exp_re_pos {z : ℂ} (hz : innerStrip z) : 0 < (exp z).re := by
  unfold innerStrip at hz
  have h := abs_le.mp hz
  have hcos : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩
  rw [exp_re]
  positivity

/-- The denominator of the logistic map exceeds both one and the norm of its exponential. -/
theorem logistic_den_bounds {z : ℂ} (hz : innerStrip z) :
    1 < ‖1 + exp z‖ ∧ ‖exp z‖ < ‖1 + exp z‖ := by
  have hr := inner_exp_re_pos hz
  have h : 1 + ‖exp z‖ ^ 2 + 2 * (exp z).re = ‖1 + exp z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq (exp z), ← normSq_eq_norm_sq (1+exp z), normSq_add]
    simp [normSq_eq_norm_sq]
  constructor <;> nlinarith [norm_nonneg (1 + exp z), norm_nonneg (exp z)]

/-- Complex velocity and its complementary variable. -/
def velocityC (z : ℂ) : ℂ := exp z / (1 + exp z)

/-- The complement of the complex velocity, without subtractive cancellation. -/
def complementC (z : ℂ) : ℂ := (1 + exp z)⁻¹

/-- The dilogarithm argument in the spectral formula. -/
def spectralRatioC (z : ℂ) : ℂ := (1 + 2 * exp z)⁻¹

theorem velocityC_bounds {z : ℂ} (hz : innerStrip z) :
    ‖velocityC z‖ < 1 ∧ ‖velocityC z‖ ≤ Real.exp z.re := by
  have h := logistic_den_bounds hz
  unfold velocityC
  rw [norm_div]
  exact ⟨(div_lt_one (by linarith [h.1])).2 h.2,
    by rw [norm_exp]; exact div_le_self (by positivity) h.1.le⟩

theorem complementC_bounds {z : ℂ} (hz : innerStrip z) :
    ‖complementC z‖ < 1 ∧ ‖complementC z‖ ≤ Real.exp (-z.re) := by
  have h := logistic_den_bounds hz
  unfold complementC
  rw [norm_inv]
  refine ⟨(inv_lt_one₀ (by linarith [h.1])).2 h.1, ?_⟩
  rw [Real.exp_neg, ← norm_exp]
  exact inv_anti₀ (by rw [norm_exp]; positivity) h.2.le

theorem spectralRatioC_norm {z : ℂ} (hz : innerStrip z) : ‖spectralRatioC z‖ < 1 := by
  have h := inner_exp_re_pos hz
  have h' : 1 < (1 + 2 * exp z).re := by norm_num [add_re,mul_re]; linarith
  have hn := h'.trans_le (re_le_norm _)
  unfold spectralRatioC
  rw [norm_inv]
  exact (inv_lt_one₀ (by linarith)).2 hn

theorem velocityC_diff {z : ℂ} (hz : innerStrip z) : DifferentiableAt ℂ velocityC z := by
  have h : 1 + exp z ≠ 0 := by
    intro e
    have h := (logistic_den_bounds hz).1
    rw [e,norm_zero] at h
    norm_num at h
  unfold velocityC
  exact differentiable_exp.differentiableAt.div (by fun_prop) h

theorem complementC_diff {z : ℂ} (hz : innerStrip z) : DifferentiableAt ℂ complementC z := by
  have h : 1 + exp z ≠ 0 := by
    intro e
    have h := (logistic_den_bounds hz).1
    rw [e,norm_zero] at h
    norm_num at h
  unfold complementC
  exact (by fun_prop : DifferentiableAt ℂ (fun z => 1 + exp z) z).inv h

theorem spectralRatioC_diff {z : ℂ} (hz : innerStrip z) : DifferentiableAt ℂ spectralRatioC z := by
  have h : 1 + 2 * exp z ≠ 0 := by
    intro e
    have hre := congrArg Complex.re e
    norm_num [add_re,mul_re] at hre
    linarith [inner_exp_re_pos hz]
  unfold spectralRatioC
  exact (by fun_prop : DifferentiableAt ℂ (fun z => 1 + 2 * exp z) z).inv h

/-- A branch of the logarithm on the strip, with a positive coefficient of the exponential. -/
def stripLog (c : ℝ) (z : ℂ) : ℂ := log (1+(c:ℂ)*exp z)

theorem stripLog_diff {z : ℂ} (hz : innerStrip z) {c : ℝ} (hc : 0 ≤ c) : DifferentiableAt ℂ (stripLog c) z := by
  have h : 1 + (c:ℂ)*exp z ∈ slitPlane := by
    apply Or.inl
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    have hr := inner_exp_re_pos hz
    positivity
  unfold stripLog
  exact (differentiableAt_log h).comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 + (c:ℂ)*exp z) z)

theorem stripLog_norm {z : ℂ} (hz : innerStrip z) {c : ℝ} (hc : c ∈ Icc 0 2) :
    ‖stripLog c z‖ ≤ |z.re| + 6 := by
  have hr := inner_exp_re_pos hz
  have hD : 1 ≤ ‖1 + (c:ℂ)*exp z‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith [mul_nonneg hc.1 hr.le]
  have hU : ‖1 + (c:ℂ)*exp z‖ ≤ 1 + 2*Real.exp z.re := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_real,Real.norm_of_nonneg hc.1,norm_exp]
    linarith [mul_le_mul_of_nonneg_right hc.2 (Real.exp_pos z.re).le]
  have hl : Real.log (1 + 2*Real.exp z.re) ≤ 2 + |z.re| := by
    rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
    have h1 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
    have h2 : 1 ≤ Real.exp |z.re| := by simpa using Real.exp_le_exp.mpr (abs_nonneg z.re)
    have h3 : (3:ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by simpa using Real.exp_nat_mul 1 2]
      nlinarith [Real.exp_one_gt_two]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos |z.re|).le
    linarith
  unfold stripLog
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re,log_im,abs_of_nonneg (Real.log_nonneg hD)]
  have h := Real.log_le_log (by linarith : 0 < ‖1+(c:ℂ)*exp z‖) hU
  have ha := abs_arg_le_pi (1+(c:ℂ)*exp z)
  linarith [Real.pi_lt_d4]

/-- The real restrictions of the velocity, complement, and ratio. -/
theorem velocityC_real (p : ℝ) : velocityC (p:ℂ) = (logistic p : ℂ) := by
  unfold velocityC logistic
  push_cast
  rfl

theorem complementC_real (p : ℝ) : complementC (p:ℂ) = ((1-logistic p : ℝ):ℂ) := by
  rw [logistic_one_sub]
  unfold complementC
  push_cast
  simp

theorem stripLog_real (c p : ℝ) (hc : 0 ≤ c) : stripLog c (p:ℂ) = (Real.log (1+c*Real.exp p):ℂ) := by
  unfold stripLog
  rw [← ofReal_exp, ← ofReal_mul, ← ofReal_one, ← ofReal_add, Complex.ofReal_log (by positivity)]

end
end QED.FourLoop.MuonTau
end
