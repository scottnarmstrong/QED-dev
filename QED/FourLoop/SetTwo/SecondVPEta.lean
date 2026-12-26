/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPAnalytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuity of the trace and loop sum as the real prescription varies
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

theorem ca_inv (hn : denC m e l ≠ 0) :
    ContinuousAt (fun s => (denC m s l)⁻¹) e := by
  refine ContinuousAt.inv₀ (f:=fun s => denC m s l) ?_ hn
  unfold denC
  fun_prop

theorem ca_e (hn : denC m e l ≠ 0) :
    ContinuousAt (fun s => epC m s l) e :=
  (ca_inv hn).smul continuousAt_const

theorem ca_pair (hn : denC m e l ≠ 0) (a : Id) :
    ContinuousAt (fun s => pairC {P with ε:=s} m a l) e :=
  (continuousAt_const (y:=gamma a)).mul (ca_e hn)

theorem ca_trace {f : ℝ → Mat} (h : ContinuousAt f e) :
    ContinuousAt (fun s => Matrix.trace (f s)) e :=
  (differentiableAt_trace (x:=f e) (A:=id) differentiableAt_id).continuousAt.comp h

theorem ca_extra (hn : denC m e l ≠ 0) (c : Extra) :
    ContinuousAt (fun s => extraC {P with ε:=s} m l c) e := by
  rcases c with _|⟨a,b⟩
  · exact continuousAt_const
  exact continuousAt_const.mul (ca_e hn)

theorem ca_two (h : Safe P e k') (g : Safe P e l) (a : Duo) (c : Extra) :
    ContinuousAt (fun s => twoC {P with ε:=s} a c k' l) e := by
  unfold ContinuousAt twoC pv
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  exact (ca_trace (((ca_pair (P:=P) (h i) _).mul (ca_pair (P:=P) (g i) _)).mul
    (ca_extra (P:=P) (g i) _))).tendsto

theorem ca_light (hn : Clear P e l) (a b : Id) :
    ContinuousAt (fun s => phC P.mγ P.Λ s l a b) e := by
  unfold phC
  exact continuousAt_const.mul
    ((ca_inv (hn P.mγ ((min_le_right _ _).trans (min_le_left _ _)))).sub
      (ca_inv (hn P.Λ ((min_le_right _ _).trans (min_le_right _ _)))))

theorem ca_four {v : Id → Mom} (h : Clear P e l)
    (g : ∀ i, Safe P e (v i)) (a : Id → Id → Id → Id) :
    ContinuousAt (fun s => fourC {P with ε:=s} a v l) e := by
  unfold ContinuousAt fourC pv
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (ca_light h i j).tendsto.mul (tendsto_finsetSum _ fun f _ => ?_)
  have hp (r : Id) := ca_pair (P:=P) (g r f) (a i j r)
  exact (ca_trace ((((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3))).tendsto.const_mul _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
