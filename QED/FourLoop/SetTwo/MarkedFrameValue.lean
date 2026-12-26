/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameAssemble
public import QED.FourLoop.SetTwo.ResolventDetermine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The regulated one-mark response is a sum of real Feynman integrals
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

open Cubic.Sample (single)
variable {T : ℝ}

theorem formula_pole (hp : Physical P) (ht : 0 < T) (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    formula P (Single.signal P T) = Cubic.host P P.mγ P.Λ T := by
  simp only [formula,remainder,Cubic.host,main_pole hp ht ha hb,
    cross_pole hp ht ha hb,charge_pole hp.toRegulated,mass_pole hp.toRegulated ht,
    share_pole hp.toRegulated,lo,hi]
  ring

theorem all_masses (hp : Physical P) (ht : admits P T) :
    formula P (Single.signal P T) = Cubic.host P P.mγ P.Λ T :=
  remove hp.toRegulated ht (closed hp)
    (Cubic.host_continuous hp.hm hp.hγ hp.hL (positive hp.toRegulated ht))
    (fun _ => formula_pole hp)

theorem fixed (hp : Physical P) (hf : Valid P f) : full P = formula P f :=
  Resolvent.evaluate hp (closed hp) (fun _ => all_masses hp) hf
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
