/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPContinuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two continued spin traces and the virtual-photon tensor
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

theorem two_up (hx : Safe P 0 k') (hy : Safe P 0 l) (a : Duo) (c : Extra) :
    Continues (fun z => twoC (path P z) a c (project z k') (project z l))
      (twoC {P with ε:=0} a c k' l) := by
  unfold twoC pv
  refine Continues.sum _ fun i _ => (Continues.const (P.loopCoeff i:ℂ)).mul ?_
  exact (((pair_up P (hx i) a.1).mul (pair_up P (hy i) a.2)).mul (extra_up P (hy i) c)).trace

theorem light_up (h : Free P k') (i j : Id) :
    Continues (fun z => phC P.mγ P.Λ (1*prescriptionAt z) (project z k') i j)
      (phC P.mγ P.Λ 0 k' i j) :=
  (Continues.const _).mul
    (QED.PowerCounting.Polarization.continue_sub (axis_inv one_ne_zero _ h.1)
      (axis_inv one_ne_zero _ h.2))

theorem four_up {q : Id → Mom} (hx : ∀ i, Safe P 0 (q i)) (hy : Free P k')
    (a : Id → Id → Id → Id) :
    Continues (fun z => fourC (path P z) a (project z ∘ q) (project z k'))
      (fourC {P with ε:=0} a q k') := by
  unfold fourC pv
  refine Continues.sum _ fun i _ => Continues.sum _ fun j _ => (light_up hy i j).mul ?_
  refine Continues.sum _ fun f _ => (Continues.const (P.loopCoeff f:ℂ)).mul ?_
  have h (r : Id) := pair_up P (hx r f) (a i j r)
  exact ((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).trace

theorem project_add (s : ℝ) (k l : Mom) :
    project s (k+l) = project s k + project s l := by rw [project,map_add,cv_add];rfl
theorem project_neg (s : ℝ) (k : Mom) :
    project s (-k) = -project s k := by rw [project,map_neg,cv_neg];rfl
theorem project_sub (s : ℝ) (k l : Mom) :
    project s (k-l) = project s k - project s l := by rw [project,map_sub,cv_sub];rfl
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
