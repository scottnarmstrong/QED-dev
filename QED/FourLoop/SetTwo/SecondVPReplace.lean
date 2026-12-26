/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPUnique
public import QED.FourLoop.SetTwo.SpectraRoutes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Replace all seventeen insertions by any verified analytic continuation
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}
open QED.PowerCounting (CLoops Times Spaces move bent deform)
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}
open QED.PowerCounting (pole_eq inner_nz linear_inner time_bound inverse_rule innerCost innerCost_pos)
open QED.ChainPilot QED.ChainProof.SetANestedAt QED.TwoLoop.VPHalfAtAssembly
open QED.ChainProof QED.GradedProof QED.GradedProof.RPi4
open QED.Graded
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {p' p : Vec}

theorem entrances : ∀ i, Panel.Photon.Fed (Panel.shapesIIa i) := by decide +kernel

theorem Boundary.plug {W : Panel.Link} (h : Boundary P W)
    (hp : KS.Physical P) (hd : OrderNine.lower P D) (p' p : Vec) (t : Ends) (i : Fin 17) :
    Panel.body P D p' p t (Panel.shapesIIa i) (second P D 0) =
      Panel.body P D p' p t (Panel.shapesIIa i) W := by
  funext x
  refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun r _ => ?_)
  obtain ⟨j,hj⟩ := entrances i r
  obtain ⟨z,u,hz,hu⟩ := photon_strip hp.toRegulated (x j)
  rw [Panel.Photon.feed_eq P p' p x r hj,hu]
  exact (boundary hp hd).unique h hp.toRegulated hz u _

theorem Boundary.replace {W : Panel.Link} (h : Boundary P W)
    (hp : KS.Physical P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Panel.Result .IIa Panel.shapesIIa P D p' p W := by
  obtain ⟨hi,hv⟩ := assembled hp.toRegulated hd hb
  constructor
  · intro t i
    rw [← h.plug hp hd]
    exact hi t i
  unfold Panel.assembledBody
  simp only [← h.plug hp hd]
  exact hv
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
