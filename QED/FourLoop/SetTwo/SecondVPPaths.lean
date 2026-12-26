/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPFormula
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport the virtual photon and electron momenta through the trace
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

theorem one_up (h : SafeAt P 0 k') (w : E 1) (a : Duo) (c : Extra) (s : Bool) :
    Continues (fun t => oneC (path P t) a c s (project t k') (project t ∘ zero 1 w))
      (oneC {P with ε:=0} a c s k' (zero 1 w)) := by
  have hv := (h.plain (w 0)).safe h.hp
  cases s
  · have hu := (h.sub (w 0)).safe h.hp
    rw [sub_eq_add_neg] at hu
    simp only [oneC,Bool.false_eq_true,↓reduceIte,Function.comp_apply,←project_neg,←project_add]
    exact two_up hu hv _ _
  · simp only [oneC,↓reduceIte,Function.comp_apply,←project_add]
    exact two_up ((h.plus (w 0)).safe h.hp) hv _ _

theorem routed (T : Diagram) (k : Mom) (x : Fin 2 → Mom) (t : ℝ) :
    T.points (project t k) (project t ∘ x) = project t ∘ T.points k x ∧
    T.photon (project t k) (project t ∘ x) = project t (T.photon k x) := by
  constructor
  · funext i
    cases T <;> fin_cases i <;>
      simp only [Diagram.points,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Function.comp_apply,
        project_sub,project_add] <;> first | rfl | exact (project_sub t (x 0) k).symm
  · cases T <;> simp only [Diagram.photon,Diagram.shift,Function.comp_apply,sub_zero,project_sub]

theorem double_up (h : SafeAt P 0 k') (w : E 2) (a : Duo) (T : Diagram) :
    Continues (fun t => T.doubleC (path P t) a (project t k') (project t ∘ zero 2 w))
      (T.doubleC {P with ε:=0} a k' (zero 2 w)) := by
  simp only [Diagram.doubleC,fun t => (routed T k' (zero 2 w) t).1,
    fun t => (routed T k' (zero 2 w) t).2]
  exact four_up (fun i => (h.points T w i).safe h.hp) (h.light T w).free _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
