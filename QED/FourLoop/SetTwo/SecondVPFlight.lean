/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPRectangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Common bounds when the two time variables move together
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

structure Flight (P : Params) (e b : ℝ) (z : Y → ℂ) : Prop where
  hp : Regulated P
  he : 0 < e
  hb : |b| < threshold P / 2
  inR : ∀ j, z j ∈ rotRect 1

def slot (z : ℂ) (t : ℝ) (y : Space) := mk (z*t+(0 : ℝ)) y

theorem Flight.plain (h : Flight P e b z) (t : Y → ℝ) (y : Space) :
    Bounds (threshold P) (fun _ => e) (asRadius t) (fun j => slot (z j) (t j) y) :=
  rectangle h.hp h.he (by simpa using half_pos (threshold_pos h.hp)) h.inR t y

theorem Flight.plus (h : Flight P e b z) (t : Y → ℝ) (y u : Space) :
    Bounds (threshold P) (fun _ => e) (asRadius t)
      (fun j => slot (z j) (t j) y + QED.ChainProof.RepsIntBB.mk b u) := by
  simp only [slot,mk_add,ofReal_zero,add_zero]
  exact rectangle h.hp h.he h.hb h.inR t _

theorem Flight.minus (h : Flight P e b z) (t : Y → ℝ) (y u : Space) :
    Bounds (threshold P) (fun _ => e) (asRadius t)
      (fun j => slot (z j) (t j) y - QED.ChainProof.RepsIntBB.mk b u) := by
  have hn : |-b| < threshold P / 2 := by simpa using h.hb
  simp only [slot,mk_sub,ofReal_zero,add_zero]
  simpa only [ofReal_neg,← sub_eq_add_neg] using rectangle h.hp h.he hn h.inR t (y+ -u)

theorem slot_sub (a : ℂ) (s t : ℝ) (x y : Space) :
    slot a s x - slot a t y = slot a (s-t) (x-y) := by
  simp [slot,mk_sub,mul_sub]

theorem slot_move (z : ℂ) (τ : Times d) (v : Spaces d) (i : Fin d) :
    move 0 z τ v i = slot z (τ i) (v i) := rfl

theorem Flight.electron (h : Flight P e b z) (t : Y → Times 2) (v : Spaces 2) (u : Space)
    (T : Diagram) (i : Id) :
    Bounds (threshold P) (fun _ => e) (asRadius (fun j => T.points 0 (t j) i))
      (fun j => T.points (QED.ChainProof.RepsIntBB.mk b u) (move 0 (z j) (t j) v) i) := by
  cases T <;> fin_cases i <;>
    simp only [Diagram.points,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,slot_move,add_zero,sub_zero] <;>
    first | exact h.plain (fun j => t j 0) (v 0) | exact h.plain (fun j => t j 1) (v 1) |
      exact h.minus (fun j => t j 0) (v 0) u | exact h.plus (fun j => t j 1) (v 1) u

theorem Flight.light (h : Flight P e b z) (t : Y → Times 2) (v : Spaces 2) (u : Space)
    (T : Diagram) :
    Bounds (threshold P) (fun _ => e) (asRadius (fun j => T.photon 0 (t j)))
      (fun j => T.photon (QED.ChainProof.RepsIntBB.mk b u) (move 0 (z j) (t j) v)) := by
  cases T <;>
    simp only [Diagram.photon,Diagram.shift,slot_move,sub_zero,slot_sub] <;>
    first | exact h.plain (fun j => t j 0 - t j 1) (v 0-v 1) |
      exact h.minus (fun j => t j 0 - t j 1) (v 0-v 1) u

theorem Flight.before (h : Flight P e b z) (t : Y → Times 1) (v : Spaces 1) (u : Space)
    (s : Bool) :
    Bounds (threshold P) (fun _ => e) (asRadius (fun j => t j 0))
      (fun j => move 0 (z j) (t j) v 0 + if s then QED.ChainProof.RepsIntBB.mk b u else -QED.ChainProof.RepsIntBB.mk b u) := by
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg]
    exact h.minus (fun j => t j 0) (v 0) u
  exact h.plus (fun j => t j 0) (v 0) u
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
