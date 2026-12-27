/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightFlat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import all QED.FourLoop.SetTwo.RayErrorCurve

/-!
# The signed response bound applies to the exact first spectral line
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Height
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

open Ward Ward.Host
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.OrderNine (Regulated)
open SpectralLift (restore)

open Share
open SpectralLift.Damped

theorem ready (hp : Regulated P) (ht : 4 ≤ T) : Ready T (weight P T) := by
  have ht' : 0 < T := by linarith
  have h := estimate ht'
  refine ⟨ht',?_,?_,?_,?_,?_⟩
  · rw [weight_eq hp _ le_rfl]
    simp [vpPhotonT]
  · rw [weight_as_insert hp]
    exact h.measurable _ _
  · obtain ⟨K,hK⟩ := curve hp (eligible hp (eligible_mass hp ht))
    exact ⟨K,SpectralLift.Damped.Ray.move_curve hK (Frame.scale_line hp _)⟩
  · rw [weight_as_insert hp]
    exact fun s hs => flat ht' _ _ hs
  rw [weight_as_insert hp]
  exact h.mild _ _

def allowance := (2389 + crossCost)/2

theorem sample_ge_one (hp : Regulated P) (ht : 4 ≤ T) (ha : lo P ≤ 1) (hx : 1 ≤ X) :
    |sample P T X| ≤ allowance / √T := by
  have hl : 0 < lo P := div_pos hp.hγ hp.hm
  have h0 : Photon.small P ≤ X := le_trans (by change lo P^2 ≤ 1; nlinarith) hx
  have hh : 1 ≤ hi (high P (Probe.energy P X)) := by
    change 1 ≤ P.m * √X / P.m
    rw [mul_div_cancel_left₀ _ hp.hm.ne']
    simpa using sqrt_le_sqrt hx
  rw [sample_host hp T h0]
  exact Centered.host_bound (ready hp ht) ht hp.hm hl ha hh
end
end QED.ChainPilot.Twin.Height
end
