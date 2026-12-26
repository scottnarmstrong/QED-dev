/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixAvoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The twelve placements applied to a lifted spectrum give the regulated one-insertion integral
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

theorem reading (hp : Physical P) (hs : 1 ≤ s) :
    Frame.formula P (lift P s) = Insert.kernelAt P s (P.mγ,P.Λ) := by
  rw [lift,(family hp.toRegulated).commute (Frame.closed hp) (integrable_weight hs) (site_meas _)]
  unfold Insert.kernelAt Insert.reg
  apply integral_congr_ae
  filter_upwards [inside,avoid_site hs ((P.mγ/P.m)^2),avoid_site hs ((P.Λ/P.m)^2)]
    with z hz ha hb
  have h : 4 ≤ site s z := Insert.supported hs hz
  have ht := admitted hp.toRegulated h
  have h0 : site s z ≠ 0 := by linarith
  unfold poles
  rw [weight,max_eq_right h,(Frame.closed hp).real (eligible hp.toRegulated ht) _,
    Frame.all_masses hp ht,Cubic.host_original hp.he hp.hm hp.hγ hp.hL h ha hb,
    ← mul_assoc,div_mul_cancel₀ _ h0]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
