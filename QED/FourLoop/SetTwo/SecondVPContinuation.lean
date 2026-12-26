/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPLoops
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continue the matrix trace from real momenta to zero prescription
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

def Lifts (f : ℝ → Mat) (v : Mat) := ∀ i j, Continues (fun z => f z i j) (v i j)

theorem Lifts.mul {f g : ℝ → Mat} {v w : Mat} (h : Lifts f v) (k : Lifts g w) :
    Lifts (fun z => f z * g z) (v*w) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Continues.sum _ fun a _ => (h i a).mul (k a j)

theorem Lifts.trace {f : ℝ → Mat} {v : Mat} (h : Lifts f v) :
    Continues (fun z => (f z).trace) v.trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact Continues.sum _ fun a _ => h a a

def path (P : Params) (z : ℝ) := {P with ε := 1 * prescriptionAt z}
def project (z : ℝ) (w : Mom) := cv (ax z w)

theorem pair_up (P : Params) (h : denC m 0 k' ≠ 0) (i : Id) :
    Lifts (fun z => pairC (path P z) m i (project z k')) (pairC {P with ε:=0} m i k') :=
  Lifts.mul (f:=fun _ => gamma i) (g:=fun z => epC m (1*prescriptionAt z) (project z k'))
    (fun _ _ => Continues.const _) (Tube.ep h)

theorem extra_up (P : Params) (h : denC m 0 k' ≠ 0) (c : Extra) :
    Lifts (fun z => extraC (path P z) m (project z k') c) (extraC {P with ε:=0} m k' c) := by
  rcases c with _|⟨a,b⟩
  · exact fun _ _ => Continues.const _
  apply Lifts.mul (f:=fun z => kinC a b m (project z k'))
    (g:=fun z => epC m (1*prescriptionAt z) (project z k')) _
    (Tube.ep h)
  intro i j
  refine axis_entire k' (f:=fun p => kinC a b m p i j) ?_
  simp only [kinC,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((differentiable_const _).mul (QED.PowerCounting.Polarization.slash_diff i j)).add_const _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
