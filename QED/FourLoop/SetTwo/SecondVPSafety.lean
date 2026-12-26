/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPRoutes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One pole-free strip for every endpoint of a second-order diagram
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

def Clear (P : Params) (e : ℝ) (a : Mom) := ∀ M ≥ threshold P, denC M e a ≠ 0

structure SafeAt (P : Params) (e : ℝ) (a : Mom) : Prop where
  hp : Regulated P
  plain : ∀ x, Clear P e (turn 0 x)
  plus : ∀ x, Clear P e (turn 0 x + a)
  sub : ∀ x, Clear P e (turn 0 x - a)

theorem Range.safety (h : Range P ε k) (j : Y) : SafeAt P (ε j) (k j) :=
  ⟨h.hp,fun x _ hM => (h.plain (fun _ => x)).nz _ hM j,
    fun x _ hM => (h.shift (fun _ => x)).nz _ hM j,
    fun x _ hM => (h.sub (fun _ => x)).nz _ hM j⟩

theorem safe_at {z : ℂ} (hp : Regulated P) (he : 0 ≤ e)
    (hz : z ∈ strip (threshold P)) (u : Space) : SafeAt P e (mk z u) := by
  have h : Range P (fun _ : Unit => e) (fun _ => mk z u) :=
    ⟨hp,fun _ => he,fun _ => z,u,‖z‖,norm_nonneg _,fun _ => hz,fun _ => le_rfl,fun _ => rfl⟩
  exact h.safety ()

theorem Clear.safe (hc : Clear P e k') (hp : Regulated P) : Safe P e k' :=
  fun f => hc _ (below hp f)

theorem Clear.mass (hc : Clear P e k') (hp : Regulated P) (f : Fields) :
    denC ((flavors P).mass f) e k' ≠ 0 := by
  rcases f with r|⟨r,_⟩
  · exact hc.safe hp r
  exact r.elim0

theorem Clear.free (hc : Clear P 0 k') : Free P k' :=
  ⟨hc _ ((min_le_right _ _).trans (min_le_left _ _)),
    hc _ ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem SafeAt.points (h : SafeAt P e k') (T : Diagram) (w : E 2) (i : Id) :
    Clear P e (T.points k' (zero 2 w) i) := by
  cases T <;> fin_cases i <;>
    first | exact h.plain (w 0) | exact h.plain (w 1) |
      exact h.sub (w 0) | exact h.plus (w 1)

theorem SafeAt.light (h : SafeAt P e k') (T : Diagram) (w : E 2) :
    Clear P e (T.photon k' (zero 2 w)) := by
  have he (x : E 2) : zero 2 x = turn 0 ∘ x := rfl
  cases T <;> simp only [Diagram.photon,Diagram.shift,he,Function.comp_apply,sub_zero,turn_sub]
  · exact h.plain (w 0-w 1)
  · exact h.sub (w 0-w 1)
  · exact h.sub (w 0-w 1)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
