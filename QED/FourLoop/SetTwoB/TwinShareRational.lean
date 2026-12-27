/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareCenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contracting the two local differences restores a full spectral line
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

open Ward.Host

def combination (A B U : ℝ) :=
  A^2 • three A U + B^2 • three B U - (2*A*B/(B-A)) • (two A U - two B U)

theorem combine (h : 0 < A) (hk : A < B) (hu : 0 < U) (hs : 0 ≤ s) :
    combination A B U s = s^2/(s+U) * (one A s - one B s)^2 := by
  have h₀ := sub_pos.mpr hk
  have h₁ : 0 < s+A := by linarith
  have h₂ : 0 < s+B := by linarith
  have h₃ : 0 < s+U := by linarith
  simp only [combination,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,three,two,one]
  field_simp
  ring

theorem combined (R : ℝ → ℝ) (h : 0 < A) (hk : A < B) (hu : 0 < U) :
    correction R (combination A B U) =
    A^2 * correction R (three A U) + B^2 * correction R (three B U) -
    2*A*B/(B-A) * (correction R (two A U) - correction R (two B U)) := by
  have hp := three_good h hu
  have hq := three_good (h.trans hk) hu
  have hi := two_good h hu
  have hj := two_good (h.trans hk) hu
  rw [combination,sub ((hp.smul _).add (hq.smul _)) ((hi.sub hj).smul _),
    add (hp.smul _) (hq.smul _),scale hp,scale hq,scale (hi.sub hj),sub hi hj]

theorem distribute (R : ℝ → ℝ) (h : 0 < A) (hk : A < B) (hu : 0 < U)
    (da : HasDerivWithinAt S p (Ioi A) A) (db : HasDerivWithinAt S q (Ioi B) B)
    (ea : HasDerivWithinAt (Probe.slope S A) c (Ioi A) A)
    (eb : HasDerivWithinAt (Probe.slope S B) K (Ioi B) B) :
    contract A B U (center A R S) = contract A B U S + correction R (combination A B U) := by
  rw [combined R h hk hu,Probe.contract,Probe.contract,centered_bend R h h hu da ea,
    centered_bend R h (h.trans hk) hu db eb,centered_slope R h h hu da,
    centered_slope R h (h.trans hk) hu db]
  ring
end
end QED.ChainPilot.Twin.Share
end
