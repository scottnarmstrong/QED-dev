/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.BesselK
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper tail of the five-mass Bessel moment -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
namespace QFT.FiveMass

theorem gamma_power (n : ℕ) {z : ℝ} (hz : 0 < z) :
    (∫ t : ℝ in Ioi 0, t^n * exp (-(z*t))) = n.factorial/z^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hz
  rw [Gamma_nat_eq_factorial,← Nat.cast_succ,Real.rpow_natCast] at h
  simpa only [Nat.cast_succ,add_sub_cancel_right,Real.rpow_natCast,div_pow,one_pow,
    one_div,inv_pow,inv_mul_eq_div] using h

theorem gamma_finite (n : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => t^n * exp (-(z*t))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gamma_power n hz]
  positivity

theorem major_tail_value :
    (∫ r in Ioi (25:ℝ), 32 * exp (-(8*√r))) = 41 * exp (-40) := by
  have im : (fun t : ℝ => (t+5)^2) '' Ioi 0 = Ioi 25 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have : 0 < t := ht
      exact show 25 < (t+5)^2 by nlinarith
    · intro hx
      have : 25 < x := hx
      refine ⟨√x-5,?_,?_⟩
      · exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith))
      · simp [Real.sq_sqrt (show 0 ≤ x by linarith)]
  have di : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun x => (x+5)^2) (2*(t+5)) (Ioi 0) t :=
    fun t _ => by
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).add_const 5).pow 2 using 1
      norm_num
  have inj : InjOn (fun t : ℝ => (t+5)^2) (Ioi 0) := by
    intro t ht u hu h
    simp only [mem_Ioi] at ht hu
    nlinarith
  have h : 0 < (8:ℝ) := by norm_num
  have h0 := gamma_finite 0 h
  have h1 := gamma_finite 1 h
  have val : (∫ t in Ioi (0:ℝ), 64 * exp (-40) *
      (t^1 * exp (-(8*t)) + 5*(t^0 * exp (-(8*t))))) = 41 * exp (-40) := by
    rw [integral_const_mul,integral_add h1 (h0.const_mul _),integral_const_mul,
      gamma_power 1 h,gamma_power 0 h]
    norm_num
    ring
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi di inj,← val]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  simp only [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*(t+5)),
    Real.sqrt_sq (by positivity : 0 ≤ t+5),show -(8*(t+5)) = -40+ -(8*t) by ring,Real.exp_add]
  ring

theorem density_tail :
    IntegrableOn density (Ioi 25) ∧
    (∫ r in Ioi (25:ℝ), density r) ∈ Icc (0:ℝ) (2/10^16) := by
  have hi := Integrable.of_integral_ne_zero (major_tail_value.trans_ne (by positivity))
  have hp : ∀ᵐ r ∂volume.restrict (Ioi (25:ℝ)), 0 ≤ density r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have : 25 < r := hr
    exact mul_nonneg (J_pos (by linarith : 0 ≤ r)).le (pow_nonneg (K_nonneg r) _)
  have hq : ∀ᵐ r ∂volume.restrict (Ioi (25:ℝ)), density r ≤ 32*exp (-(8*√r)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hr => big (le_of_lt hr)
  have hd := hi.mono' density_measurable.aestronglyMeasurable
    (hp.and hq |>.mono (fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2))
  refine ⟨hd,integral_nonneg_of_ae hp,(integral_mono_ae hd hi hq).trans ?_⟩
  rw [major_tail_value,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 40
  rw [← exp_nat_mul] at he
  norm_num at he
  linarith

end QFT.FiveMass
end
