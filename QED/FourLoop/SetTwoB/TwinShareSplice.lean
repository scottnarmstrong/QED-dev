/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareHost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All six placements and both local orders in one centered spectator difference
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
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

theorem line_eq (hp : Physical P) (hu : 0 < U) (hs : 0 ≤ s) :
    combination (Photon.small P) (Probe.big P) U s = weight P U s := by
  rw [combine (Probe.positive hp.toRegulated) (Probe.rising hp) hu hs,
    weight_eq hp.toRegulated U hs,vpPhotonT,photonD,one_div,one_div,one_pow,mul_one]
  rfl

theorem contract_eq (h : Probe.Setup P T) (hu : 4 ≤ U) :
    contract (Photon.small P) (Probe.big P) U (sample P T) / 2 = Probe.result P T U := by
  have ht' : 0 < T := by linarith [h.mass]
  have hu' : 0 < U := by linarith
  have hi := Probe.positive h.toRegulated
  have hj := Probe.rising h.toPhysical
  have he := distribute (weight P T) hi hj hu' (Probe.real_derivative h le_rfl)
    (Probe.real_derivative h hj.le) (Probe.slope_derivative h le_rfl)
    (Probe.slope_derivative h hj.le)
  rw [sample,he,same (fun _ hs => line_eq h.toPhysical hu' hs),both h.toRegulated ht' hu',
    Probe.result,Probe.metricValue,add_assoc]

/-- No separate charge or mass term survives outside the spectator difference.
The right and repeated derivatives on its diagonal are part of the identity. -/
theorem six (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Solitary.symmetric P T U = contract (Photon.small P) (Probe.big P) U (sample P T) / 2 :=
  (Probe.six hp hb ht hu).trans (contract_eq ⟨hp,hb,ht⟩ hu).symm

theorem swap (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    contract (Photon.small P) (Probe.big P) U (sample P T) =
    contract (Photon.small P) (Probe.big P) T (sample P U) := by
  have h := Solitary.symmetric_swap P T U
  rw [six hp hb ht hu,six hp hb hu ht] at h
  linarith
end
end QED.ChainPilot.Twin.Share
end
