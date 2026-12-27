/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareRational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Both orders of the local terms in electron units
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

def weight (P : Params) (T : ℝ) := Frame.normalize P (Host.line P T)

theorem weight_eq (hp : Regulated P) (T : ℝ) (hs : 0 ≤ s) :
    weight P T s = vpPhotonT 1 (lo P) (hi P) T s := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [weight,Frame.normalize,Host.line,Single.radial,vpPhotonT]
  exact ((Frame.scale_line hp _ hs).symm.trans (shape_signal hp T hs))

theorem charge_weight (hp : Regulated P) (T : ℝ) :
    val (weight P T) = Solitary.chargeKernel P T := by
  have h := charge_pole hp T
  rw [charge,SpectralLift.apply_line hp _ value_chart,Centered.value_as_val] at h
  exact h

theorem mass_weight (hp : Regulated P) (ht : 0 < T) :
    massVal (weight P T) = Solitary.massKernel P T := by
  have h := mass_pole hp ht
  rw [mass,SpectralLift.apply_line hp _ mass_chart,Centered.mass_as_val] at h
  exact h

theorem credit_eq (hp : Regulated P) (ht : 0 < T) (U : ℝ) :
    credit (weight P T) (weight P U) = Link.core P T U := by
  have he : ∀ x, 0 ≤ x → restore P (weight P U) x = Balance.single P U x := by
    rw [weight,SpectralLift.restore_normalize hp]
    exact fun _ hx => Single.radial_signal hp U hx
  obtain ⟨hv,hs⟩ := shells he P.m
  rw [Centered.restored_val hp.hm] at hv
  rw [Centered.restored_slope hp.hm] at hs
  rw [credit,charge_weight hp,mass_weight hp ht,hs,hv,Link.core,Solitary.valueShift]
  ring

theorem both (hp : Regulated P) (ht : 0 < T) (hu : 0 < U) :
    correction (weight P T) (weight P U) = Link.core P T U + Link.core P U T :=
  congrArg₂ (·+·) (credit_eq hp ht _) (credit_eq hp hu _)
end
end QED.ChainPilot.Twin.Share
end
