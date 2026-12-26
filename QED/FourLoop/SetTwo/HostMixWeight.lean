/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixCommute
public import QED.FourLoop.SetTwo.HostMixPoles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The subtracted spectral density gives a finite measure after dividing by the pole mass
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

def site (s z : ℝ) := s*QFT.Corner.mass z
def weight (s z : ℝ) := profile s z/site s z
def lift (P : Params) (s : ℝ) := integral μ (weight s) (site s) (poles P)

theorem site_meas (s : ℝ) : Measurable (site s) := measurable_const.mul mass_meas

theorem integrable_weight (hs : 1 ≤ s) : Integrable (weight s) μ := by
  have hm : Measurable (weight s) := (Insert.profile_meas s).div (site_meas s)
  refine (damped_profile spectral_size hs).2.mono' hm.aestronglyMeasurable ?_
  filter_upwards [inside] with z hz
  have hu : 4 ≤ site s z := Insert.supported hs hz
  have hl := mass_lower hz
  have h : Real.sqrt (QFT.Corner.mass z) ≤ site s z := by
    refine le_trans (b := QFT.Corner.mass z) (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩) ?_
    · nlinarith
    · exact le_mul_of_one_le_left (by linarith) hs
  rw [weight,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < site s z by linarith),Insert.damp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (by linarith)) h

theorem fits (hp : Regulated P) (hs : 1 ≤ s) : Resolvent.Fits P (lift P s) :=
  ⟨⟨_,(family hp).test (integrable_weight hs) (site_meas _)⟩,
    (family hp).holomorphic (integrable_weight hs) (site_meas _)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
