/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPSafety
public import QED.FourLoop.SetTwo.SecondVPTensor
public import QED.FourLoop.SetTwo.SecondVPLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All real and virtual electron momenta in the marked families avoid the poles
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

theorem SafeAt.electrons (h : SafeAt P e k') (A : Piece) (w : E A.d) (i : Fin A.r) :
    Clear P e (A.electron k' (zero A.d w) i) := by
  cases A with
  | tree _ _ => exact i.elim0
  | VA => exact h.points .a w i
  | VB => exact h.points .b w i
  | VC => exact h.points .c w i
  | bubble | G0 | G1 =>
    change Fin 2 at i
    fin_cases i
    · exact h.plain (w 0)
    · exact h.sub (w 0)
  | F0 =>
    change Fin 3 at i
    fin_cases i
    · exact h.plain (w 0)
    · exact h.plain (w 0)
    · exact h.sub (w 0)
  | F1 =>
    change Fin 3 at i
    fin_cases i
    · exact h.plus (w 0)
    · exact h.plain (w 0)
    · exact h.plain (w 0)

theorem SafeAt.photons (h : SafeAt P e k') (A : Piece) (w : E A.d) (i : Fin A.h) :
    Clear P e (A.photon k' (zero A.d w) i) := by
  cases A with
  | tree _ _ | bubble | G0 | G1 | F0 | F1 => exact i.elim0
  | VA =>
    change Fin 1 at i
    fin_cases i
    have hh := h.light .a w
    simp only [Diagram.photon,Diagram.shift,sub_zero] at hh
    exact hh
  | VB =>
    change Fin 1 at i
    fin_cases i
    exact h.light .b w
  | VC =>
    change Fin 1 at i
    fin_cases i
    exact h.light .c w

theorem SafeAt.allowed (h : SafeAt P 0 k') (A : Piece) (w : E A.d) :
    Allowed P A k' (zero A.d w) :=
  ⟨fun i f => (h.electrons A w i).mass h.hp f,fun i => (h.photons A w i).free⟩
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
