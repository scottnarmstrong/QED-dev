/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareDivide
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Passing the first and second spectator differences through the local terms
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

def center (A : ℝ) (R S : ℝ → ℝ) (X : ℝ) := S X + correction R (site A X)

theorem centered_slope (R : ℝ → ℝ) (h : 0 < A) (ha : 0 < a) (hb : 0 < b)
    (hd : HasDerivWithinAt S c (Ioi a) a) :
    Probe.slope (center A R S) a b = Probe.slope S a b + correction R (two a b) := by
  by_cases he : b = a
  · subst b
    have hh : HasDerivWithinAt (center A R S) (c + correction R (two a a)) (Ioi a) a :=
      hd.add (dsite R h ha)
    simp only [Probe.slope,ite_true,right,hh.derivWithin (uniqueDiffWithinAt_Ioi a),
      hd.derivWithin (uniqueDiffWithinAt_Ioi a)]
  simp only [Probe.slope,ite_eq_right he,center,← quotient R h ha hb he]
  ring

theorem centered_bend (R : ℝ → ℝ) (h : 0 < A) (ha : 0 < a) (hb : 0 < b)
    (hd : HasDerivWithinAt S c (Ioi a) a) (he : HasDerivWithinAt (Probe.slope S a) K (Ioi a) a) :
    bend (center A R S) a b = bend S a b + correction R (three a b) := by
  by_cases hn : b = a
  · subst b
    have hh : HasDerivWithinAt (Probe.slope (center A R S) a)
        (K + -correction R (three a a)) (Ioi a) a := by
      exact (he.add (dtwo R ha)).congr
        (fun _ hx => centered_slope R h ha (ha.trans hx) hd) (centered_slope R h ha ha hd)
    conv_lhs => rw [bend,Probe.slope,ite_eq_left rfl,right]
    rw [bend,Probe.slope,ite_eq_left rfl,right,
      hh.derivWithin (uniqueDiffWithinAt_Ioi a),he.derivWithin (uniqueDiffWithinAt_Ioi a)]
    ring
  conv_lhs => rw [bend,Probe.slope,ite_eq_right hn]
  conv_rhs => rw [bend,Probe.slope,ite_eq_right hn]
  rw [
    centered_slope R h ha hb hd,centered_slope R h ha ha hd]
  have heq := quotient_two R ha hb hn
  rw [neg_eq_iff_eq_neg.mp heq.symm]
  ring
end
end QED.ChainPilot.Twin.Share
end
