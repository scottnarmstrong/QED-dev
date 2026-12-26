/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# On nonnegative momenta the lifted spectrum equals the subtracted two-loop amplitude
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}
open QED.ChainPilot.Insert (amplitude profile profile_spec spectral_size damped_profile supported)
open QFT.Corner (μ J inside mass_meas mass_lower)
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS

theorem real_integral (hs : 1 ≤ s) (hq : 0 ≤ q) :
    amplitude s q = ∫ z, profile s z * (q/(q + site s z)) ∂μ := by
  have hp := zero_lt_one.trans_le hs
  have hr : -4 < q/s := by linarith [div_nonneg hq hp.le]
  rw [amplitude,ksS_piHat4_sub_ksDm_eq hr,interval_eq_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  simp only [profile_spec s hz,ksSpecKer,site,QFT.Corner.mass]
  have h : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  field_simp

theorem axis (hp : Regulated P) (hs : 1 ≤ s) (hq : 0 ≤ q) :
    lift P s ↑(P.m^2*q : ℝ) = ↑(strength P * amplitude s q : ℝ) := by
  rw [real_integral hs hq,← integral_const_mul]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ)
    (f := fun z => strength P * (profile s z * (q/(q + site s z)))))
  unfold lift integral
  apply integral_congr_ae
  filter_upwards [inside] with z hz
  have h : 4 ≤ site s z := Insert.supported hs hz
  have hu : (site s z:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  simp only [weight,poles,max_eq_right h,signal_eq hp,Complex.real_smul]
  change _ = Complex.ofReal (strength P * (profile s z * (q/(q + site s z))))
  push_cast
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
