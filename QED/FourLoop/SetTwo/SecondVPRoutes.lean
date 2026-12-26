/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPStrip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Electron and photon denominators on the three virtual-photon routings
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

theorem electron (h : Range P ε k) (w : Y → E 2) (T : Diagram) (i : Id) :
    Bounds (threshold P) ε
      (asRadius (fun j => T.points 0 (w j) i)) (fun j => T.points (k j) (zero 2 (w j)) i) := by
  have he (x : E 2) : zero 2 x = turn 0 ∘ x := rfl
  cases T <;> fin_cases i <;>
    simp only [Diagram.points,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,he,Function.comp_apply,
      add_zero,sub_zero] <;>
    first | exact h.plain (fun j => w j 0) | exact h.plain (fun j => w j 1) |
      exact h.sub (fun j => w j 0) | exact h.shift (fun j => w j 1)

theorem light (h : Range P ε k) (w : Y → E 2) (T : Diagram) :
    Bounds (threshold P) ε (asRadius (fun j => T.photon 0 (w j)))
      (fun j => T.photon (k j) (zero 2 (w j))) := by
  have he (x : E 2) : zero 2 x = turn 0 ∘ x := rfl
  cases T <;>
    simp only [Diagram.photon,Diagram.shift,he,Function.comp_apply,sub_zero,turn_sub] <;>
    first | exact h.plain (fun j => w j 0 - w j 1) | exact h.sub (fun j => w j 0 - w j 1)

theorem before (h : Range P ε k) (w : Y → E 1) (s : Bool) :
    Bounds (threshold P) ε (asRadius (fun j => w j 0))
      (fun j => zero 1 (w j) 0 + if s then k j else -k j) := by
  cases s
  · exact h.neg.shift (fun j => w j 0)
  · exact h.shift (fun j => w j 0)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
