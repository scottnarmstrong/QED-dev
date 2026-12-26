/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineShell
public import QED.FourLoop.SetTwo.JetLineCrossResult
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All local terms and the crossed pair in the regulated formula
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit
variable {T : ℝ}

def remainder (P : Params) (f : ℂ → ℂ) :=
  (crossed P f + crossed P f) +
    ladderDeltaOne 1 (lo P) (hi P) * charge P f -
    scMassCt (lo P) (hi P) * mass P f + share P f

theorem sub {F G : Reader} (hf : Resolvent.Rule P F) (hg : Resolvent.Rule P G) :
    Resolvent.Rule P fun f => F f - G f := by
  simpa only [neg_one_mul,sub_eq_add_neg] using sum hf (times hg (-1))

theorem remainder_rule (hp : Regulated P) : Resolvent.Rule P (remainder P) :=
  sum (sub (sum (sum (cross_rule hp) (cross_rule hp)) (times (value_chart.rule hp) _))
    (times (mass_chart.rule hp) _)) (share_rule hp)

theorem remainder_pole (hp : Physical P) (ht : admits P T) :
    remainder P (Single.signal P T) =
      xKer P P.mγ P.Λ T +
      ladderDeltaOne 1 (lo P) (hi P) * Cubic.charge (lo P) (hi P) T -
      scMassCt (lo P) (hi P) * vpInsertW T (lo P^2) (hi P^2) +
      kerRe P (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P) P.mγ P.Λ T := by
  rw [remainder,cross_match hp ht,charge_pole hp.toRegulated,
    mass_pole hp.toRegulated (positive hp.toRegulated ht),share_pole hp.toRegulated]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
