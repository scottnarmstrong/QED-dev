/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPFeed
public import QED.FourLoop.SetTwo.SecondVPIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The 153 signed II(a) terms at the boundary of the Feynman prescription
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
open QED.PowerCounting.Detour
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {H : Host} {p' p : Vec}

theorem covers (hp : Regulated P) (hd : OrderNine.lower P D) (p' p : Vec) (h : Fed H) :
    Many P D H p' p (value P D 0) := by
  intro x i
  obtain ⟨j,hj⟩ := at_mark P p' p x h i
  obtain ⟨z,u,hz,hu⟩ := photon_strip hp (x j)
  rw [hj,hu]
  exact good hp hd _ hz u

def second (P : Params) (D : Ct) (e : ℝ) := Panel.high (value P D e)

theorem assembled (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Panel.Result .IIa Panel.shapesIIa P D p' p (second P D 0) :=
  Panel.second hp hd hb (fun n _ hh =>
    covers hp hd _ _ (of_decide_eq_true (List.all_eq_true.mp (checkIIa n) _ hh)))

theorem prescription (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Approaches (Campaign.raw (lookup roster) .IIa P D p' p)
      (Panel.assembledBody Panel.shapesIIa P D p' p (second P D 0)) :=
  (assembled hp hd hb).2
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
