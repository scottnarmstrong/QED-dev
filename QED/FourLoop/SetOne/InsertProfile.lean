/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerRho
public import QED.FourLoop.SetTwo.SamePV
public import QED.ChainProof.SetAKSKWRhoBK
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mass subtraction in the two-loop polarization at finite fermion masses
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

variable {x z s : ℝ}

/-- The spectral weight includes the mass counterterm. Here s is a squared mass ratio. -/
def profile (s z : ℝ) := sigma z + (3/4)*(1-z^2)*log s
def amplitude (s q : ℝ) := piHat4 (q/s) - 3/4*log s*ksDm (q/s)
def jointAt (s : ℝ) (z : ℝ × ℝ) :=
  setCLambda z.1 * (profile s z.2 * (setCKQ z.1 / (setCKQ z.1 + s*mass z.2)))
def pair (s z : ℝ) := profile s z * setCKKernelPairSum (s * mass z)
def lineAt (s x : ℝ) := setCLambda x * amplitude s (setCKQ x)
def part (s : ℝ) := ∫ z, pair s z ∂μ

theorem profile_spec (s : ℝ) (hz : z ∈ J) :
    profile s z = 2*z/(1-z^2) * ksSpecRho (log s) z := by
  have h₀ := hz.1
  have h₁ : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  rw [profile,sigma,ksSpecRho,ksRhoDm]
  field_simp
  ring

theorem profile_meas (s : ℝ) : Measurable (profile s) := by
  have := rho_meas
  unfold profile;fun_prop

theorem joint_measurable (s : ℝ) : Measurable (jointAt s) := by
  have := lambda_meas
  have := profile_meas s
  have := mass_meas
  unfold jointAt setCKQ;fun_prop

theorem one : part 1 = ∫ d, spectral d ∂μ := by
  simp [part,pair,profile,spectral]

theorem fixed_line (hs : 1 ≤ s) (hx : x ∈ J) :
    lineAt s x = ∫ z, jointAt s (x,z) ∂μ := by
  have hp := zero_lt_one.trans_le hs
  have hq : 0 ≤ setCKQ x := Same.qnn hx
  have hr : -4 < setCKQ x/s := by linarith [div_nonneg hq hp.le]
  rw [lineAt,amplitude,ksS_piHat4_sub_ksDm_eq hr,interval_eq_Ioo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  simp only [jointAt,profile_spec s hz,ksSpecKer,mass]
  have h : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  field_simp

theorem fixed_pair (hs : 1 ≤ s) (hz : z ∈ J) :
    pair s z = ∫ x, jointAt s (x,z) ∂μ := by
  have ht : 0 < mass z := lt_of_lt_of_le (by norm_num) (mass_lower hz)
  have hp := zero_lt_one.trans_le hs
  rw [pair,isSetCKStieltjes_proved _ (mul_pos hp ht),setCKStieltjes,
    interval_eq_Ioo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only [jointAt]
  ring

theorem model_F {e m q : ℝ} (he : e ≠ 0) (hm : 0 < m) (hs : 1 ≤ s) (hq : 0 ≤ q) :
    ksUGf e m (√(s*m^2)) (m^2*q) / e^4 = amplitude s q / (16 * π^4) := by
  have hp := zero_lt_one.trans_le hs
  have h₁ : m^2 ≤ s*m^2 := le_mul_of_one_le_left (sq_nonneg _) hs
  have h₂ : -(4*m^2) < m^2*q := by nlinarith [mul_nonneg (sq_nonneg m) hq]
  rw [ksV_ksUGf_eq ksWY_ksCore he hm h₁ h₂,mul_div_cancel_right₀ _ (pow_ne_zero 2 hm.ne'),
    show m^2*q/(s*m^2)=q/s by field_simp]
  rfl

end
end QED.ChainPilot.Insert
end
