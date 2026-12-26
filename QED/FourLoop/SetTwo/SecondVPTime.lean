/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPFlight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Time profiles for the separated and coupled contours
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

def majorTime : (A : Piece) → Times A.d → ℝ
  | .tree _ _ => fun _ => 1
  | .bubble | .G0 | .G1 | .F0 | .F1 => fun t => either 0 (t 0)
  | .VA => Diagram.a.control 0
  | .VB => Diagram.b.control 0
  | .VC => Diagram.c.control 0

theorem tdim : Module.finrank ℝ ℝ < 5 := by simp

theorem integrable_time (A : Piece) : Integrable (majorTime A) := by
  obtain ⟨_,_,hs⟩ := either_profile tdim id
  have h2 (T : Diagram) : Integrable (T.control (0:ℝ)) := by
    obtain ⟨_,_,hi⟩ := T.control_profile tdim
    exact (hi 0).1
  cases A with
  | tree g i =>
    change Integrable (fun _ : Times 0 => (1:ℝ))
    rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0)]
    exact integrable_const _
  | bubble | G0 | G1 | F0 | F1 => exact (hs 0).1
  | VA => exact h2 .a
  | VB => exact h2 .b
  | VC => exact h2 .c

def Cap (w : Y → ℝ) (f : Y → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖f j‖ ≤ C * w j

theorem Cap.mul {w : Y → ℝ} {f : Y → ℂ} (h : Cap w f) (c : ℂ) :
    Cap w (fun j => c * f j) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨‖c‖*C,by positivity,fun j => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)

theorem single_time (h : Flight P e b z) (t : Y → Times 1) (v : Spaces 1) (u : Space)
    (a : Duo) (c : Extra) (s : Bool) :
    Cap (fun j => either 0 (t j 0))
      (fun j => oneC {P with ε:=e} a c s (mk b u) (move 0 (z j) (t j) v)) := by
  let R := asRadius (fun j => t j 0)
  have ht := two (R:=R) h.hp (h.before t v u s) (h.plain (fun j => t j 0) (v 0))
    (fun j => le_rfl) (fun j => le_rfl) a c
  apply dominate ht (fun j => either_pos ..)
  intro j
  simpa only [norm_mul,norm_pow,Radius.norm,R,asRadius,floor2,add_zero,min_self] using
    cover_two (0:ℝ) (t j 0)

theorem double_time (h : Flight P e b z) (t : Y → Times 2) (v : Spaces 2) (u : Space)
    (T : Diagram) (a : Duo) :
    Cap (fun j => T.control 0 (t j))
      (fun j => T.doubleC {P with ε:=e} a (mk b u) (move 0 (z j) (t j) v)) := by
  let R : Radius Y := ⟨fun j => Diagram.low 0 (t j), fun _ => Diagram.low_one ..⟩
  let S : Id → Radius Y := fun i => asRadius (fun j => T.points 0 (t j) i)
  have ht := four (S:=S) (R:=R) (x:=fun j => T.points (mk b u) (move 0 (z j) (t j) v)) h.hp
    (h.electron t v u T) (h.light t v u T)
    (fun i j => T.low_le 0 (t j) i) (T.labels a)
  apply dominate ht (fun j => sepWeight_pos ..)
  intro j
  simp only [scale4,norm_mul,norm_pow,Radius.norm]
  exact T.cover 0 (t j)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
