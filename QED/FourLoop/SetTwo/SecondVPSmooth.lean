/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPDifferential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Joint local differentiability in the outer momentum and the insertion variables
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
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {p : W}

variable {r : W → Mom} {Q : W → Fin d → Mom}

theorem diff_one (hr : DifferentiableAt ℂ r p) {Q : W → Fin 1 → Mom}
    (hq : DifferentiableAt ℂ Q p) (h : SafeAt P e (r p)) {w : E 1} (hw : Q p = zero 1 w)
    (a : Duo) (c : Extra) (s : Bool) :
    DifferentiableAt ℂ (fun y => oneC {P with ε:=e} a c s (r y) (Q y)) p := by
  unfold oneC
  apply d_two
  · cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · fun_prop
  · rw [hw]
    cases s
    · have hx := (h.sub (w 0)).safe h.hp
      rw [sub_eq_add_neg] at hx
      exact hx
    exact (h.plus (w 0)).safe h.hp
  · rw [hw]
    exact (h.plain (w 0)).safe h.hp

theorem diff_double (hr : DifferentiableAt ℂ r p) {Q : W → Fin 2 → Mom}
    (hq : DifferentiableAt ℂ Q p) (h : SafeAt P e (r p)) {w : E 2} (hw : Q p = zero 2 w)
    (a : Duo) (T : Diagram) :
    DifferentiableAt ℂ (fun y => T.doubleC {P with ε:=e} a (r y) (Q y)) p := by
  unfold Diagram.doubleC
  apply d_four
  · cases T <;> unfold Diagram.photon Diagram.shift <;> fun_prop
  · intro i
    cases T <;> fin_cases i <;> simp [Diagram.points] <;> fun_prop
  · rw [hw]
    exact h.light T w
  · intro i
    rw [hw]
    exact (h.points T w i).safe h.hp

theorem diff_leg (hr : DifferentiableAt ℂ r p) (h : SafeAt P e (r p))
    (D : Ct) (a : Duo) (A : Piece) {Q : W → Fin A.d → Mom}
    (hq : DifferentiableAt ℂ Q p) {w : E A.d} (hw : Q p = zero A.d w) :
    DifferentiableAt ℂ (fun y => leg {P with ε:=e} D a A (r y) (Q y)) p := by
  cases A with
  | bubble => exact (diff_one hr hq h hw a.swap none false).const_mul _
  | G0 | G1 => exact (diff_one hr hq h hw a.swap none false).const_mul _
  | F0 => exact (diff_one hr hq h hw a.swap (kineticC P D) false).const_mul _
  | F1 => exact (diff_one hr hq h hw a (kineticC P D) true).const_mul _
  | VA => exact (diff_double hr hq h hw a .a).const_mul _
  | VB => exact (diff_double hr hq h hw a .b).const_mul _
  | VC => exact (diff_double hr hq h hw a .c).const_mul _
  | tree g i =>
    simp only [leg,contactC,dotC]
    fun_prop
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
