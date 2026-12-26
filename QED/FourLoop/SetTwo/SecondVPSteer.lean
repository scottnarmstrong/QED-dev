/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Differentiate with simultaneous deformation of both internal energies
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
variable {v : Spaces d} {t : Y → Times d}

theorem cap_time (h : Flight P e b z) (D : Ct) (a : Duo) (A : Piece)
    (t : Y → Times A.d) (v : Spaces A.d) (u : Space) :
    Cap (fun j => majorTime A (t j))
      (fun j => leg {P with ε:=e} D a A (mk b u) (move 0 (z j) (t j) v)) := by
  cases A with
  | bubble => exact (single_time h t v u a.swap none false).mul (gaugeC P P.e)
  | G0 | G1 => exact (single_time h t v u a.swap none false).mul (currentC P D)
  | F0 => exact (single_time h t v u a.swap (kineticC P D) false).mul (fermionC P)
  | F1 => exact (single_time h t v u a (kineticC P D) true).mul (fermionC P)
  | VA => exact (double_time h t v u .a a).mul (exchangeC P)
  | VB => exact (double_time h t v u .b a).mul (exchangeC P)
  | VC => exact (double_time h t v u .c a).mul (exchangeC P)
  | tree g i =>
    refine ⟨‖contactC P D g a (mk b u) Fin.elim0‖,norm_nonneg _,fun j => ?_⟩
    exact (mul_one _).symm.le

variable {ζ : ℂ}

theorem moving_one (h : Flight P e b (fun _ : Unit => ζ))
    (u : Space) (τ : Times 1) (v : Spaces 1) (a : Duo) (c : Extra) (s : Bool) :
    DifferentiableAt ℂ (oneC {P with ε:=e} a c s (mk b u)) (move 0 ζ τ v) := by
  unfold oneC
  apply d_two
  · fun_prop
  · fun_prop
  · exact fun f => (h.before (fun _ => τ) v u s).nz _ (below h.hp f) ()
  exact fun f => (h.plain (fun _ => τ 0) (v 0)).nz _ (below h.hp f) ()

theorem moving_double (h : Flight P e b (fun _ : Unit => ζ))
    (u : Space) (τ : Times 2) (v : Spaces 2) (a : Duo) (T : Diagram) :
    DifferentiableAt ℂ (T.doubleC {P with ε:=e} a (mk b u)) (move 0 ζ τ v) := by
  unfold Diagram.doubleC
  apply d_four
  · cases T <;> unfold Diagram.photon Diagram.shift <;> fun_prop
  · intro i
    cases T <;> fin_cases i <;> simp [Diagram.points] <;> fun_prop
  · exact fun M hM => (h.light (fun _ => τ) v u T).nz M hM ()
  exact fun i f => (h.electron (fun _ => τ) v u T i).nz _ (below h.hp f) ()

theorem moving (h : Flight P e b (fun _ : Unit => ζ)) (D : Ct) (a : Duo) (A : Piece)
    (u : Space) (τ : Times A.d) (v : Spaces A.d) :
    DifferentiableAt ℂ (leg {P with ε:=e} D a A (mk b u)) (move 0 ζ τ v) := by
  cases A with
  | bubble | G0 | G1 => exact (moving_one h u τ v a.swap none false).const_mul _
  | F0 => exact (moving_one h u τ v a.swap (kineticC P D) false).const_mul _
  | F1 => exact (moving_one h u τ v a (kineticC P D) true).const_mul _
  | VA => exact (moving_double h u τ v a .a).const_mul _
  | VB => exact (moving_double h u τ v a .b).const_mul _
  | VC => exact (moving_double h u τ v a .c).const_mul _
  | tree g i => exact differentiableAt_const _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
