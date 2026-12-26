/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCoincident
public import QED.FourLoop.SetTwo.JetLineCrossPole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Both crossed placements at every allowed mass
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

open QED.ChainPilot.Cubic
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit
open QED.TwoLoop.UnitsRegulated
open QED.ChainProof.SetCRegBubble

theorem x_continuous (hp : Physical P) {T : ℝ} (ht : 0 < T) :
    ContinuousAt (xKer P P.mγ P.Λ) T := by
  have h (i : Fin 12) := continuousAt_uBDT P i hp.hm hp.hγ hp.hΛ ht
  exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    (continuousAt_const.mul ((h 2).add (h 3))))

theorem cross_match (hp : Physical P) {T : ℝ} (ht : admits P T) :
    crossed P (Single.signal P T) + crossed P (Single.signal P T) =
      xKer P P.mγ P.Λ T :=
  remove hp.toRegulated ht (sum (cross_rule hp.toRegulated) (cross_rule hp.toRegulated))
    (x_continuous hp (positive hp.toRegulated ht)) (fun _ => cross_pole hp)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
