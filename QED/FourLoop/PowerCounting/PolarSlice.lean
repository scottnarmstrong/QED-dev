/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarRules
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loop routing on each real slice of the complex plane
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

theorem polar_axis_neg (v : Vec) (z : ℝ) : Frame.axis (rotate (-v)) z = -Frame.axis (rotate v) z := by
  simp only [rotate,cv_neg,mulVec_neg]
  funext j
  simp [Frame.axis,add_comm]

theorem sense_apply (r : Bool) (u : Row t) (j : Fin t) :
    sense r u j = sense r (u j) := by cases r <;> rfl


namespace Valid
variable (h : Valid B w X g)
include h

def route (x : Loops (t+1)) := paths h.arcs (flow B w X.rev) x
def cutPlane (x : Loops (t+1)) (z : ℝ) := sliced (h.route x) z

theorem eval_spin (x : Loops (t+1)) (i : Slot w.length s) :
    h.route x (.inl (X.e i)) = rotate (atSpin B w x i) := by
  change paths h.arcs _ x (h.arcs (.inl i)) = _
  rw [paths,Equiv.symm_apply_apply,flow,Sum.elim_inl,spin_read]

theorem eval_light (x : Loops (t+1)) (j : Fin G) :
    h.route x (.inr (X.p j)) =
      rotate (sense (X.rev j) (atWire x (B.wire j))) := by
  change paths h.arcs _ x (h.arcs (.inr j)) = _
  rw [paths,Equiv.symm_apply_apply,flow,Sum.elim_inr,light_read]

theorem kinetic_input (x : Loops (t+1)) (z : ℝ) (i : Slot w.length s) :
    psiMomentum₂ C 0 (h.cutPlane x z) (X.v i) = Frame.axis (rotate (atSpin B w x i)) z := by
  rw [← h.heads i,internal_psi]
  exact congrArg (fun p => Frame.axis p z) (h.eval_spin x i)

theorem current_input (x : Loops (t+1)) (z : ℝ) (j : Fin G) :
    h.cutPlane x z (.inr (X.p j)) =
      sense (X.rev j) (Frame.axis (rotate (atWire x (B.wire j))) z) := by
  unfold cutPlane sliced
  rw [h.eval_light]
  cases X.rev j
  · rfl
  · exact polar_axis_neg _ _

theorem transfer_input (x : Loops (t+1)) (z : ℝ) (i : Fin d) :
    photonMomentum₂ C 0 (h.cutPlane x z) (X.a (B.tree i 0)) =
      Frame.axis (rotate (atWire x (B.transfer i))) z := by
  obtain ⟨j,hj|hj⟩ := h.input i
  · have hh : sense (X.rev j) (B.wire j) = B.transfer i :=
      funext fun k => (sense_apply _ _ _).trans (hj.2 k)
    rw [← hj.1,internal_light _ _ _ _ (photon _),head,h.current_input,← hh]
    cases X.rev j
    · rfl
    · simp only [sense,↓reduceIte,atWire,map_neg,polar_axis_neg]
  · have hh : -sense (X.rev j) (B.wire j) = B.transfer i :=
      funext fun k => (congrArg Neg.neg (sense_apply _ _ _)).trans (hj.2 k)
    rw [← hj.1,internal_light _ _ _ _ (back _),foot,h.current_input,← hh]
    cases X.rev j <;> simp [sense,atWire,polar_axis_neg]

end Valid

end
end QED.PowerCounting.Polarization
end
