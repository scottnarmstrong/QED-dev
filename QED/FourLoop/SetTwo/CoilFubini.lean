/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of the combined inner integral without expanding any flavor sums
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

def collapsed (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (x : E H.s) :=
  ∫ y, separate P D H p' p t (x,y)

def nested (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) :=
  zeta^H.l * ∫ x, collapsed P D H p' p t x

structure Decomposed (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) : Prop where
  absolute : Integrable (separate P D H p' p t)
  fibers : ∀ᵐ x, Integrable fun y => separate P D H p' p t (x,y)
  outer : Integrable (collapsed P D H p' p t)
  value : atZero P D H p' p t (shift P H) = nested P D H p' p t
  limit : Tendsto (fun ε => term {P with ε} D p' p t H) (𝓝[>] 0) (𝓝 (nested P D H p' p t))

theorem decompose (s : Function.Bijective (branches H)) (h : Tidy H)
    (hw : Works P D p' p H) (t : Ends) : Decomposed P D H p' p t := by
  let f := full P D H p' p t ∘ point (shift P H)
  have hi : Integrable f := (hw t).1
  have he : f ∘ scatter s = separate P D H p' p t :=
    funext (split s h P D p' p t)
  have hv := scatter_volume s
  have hj : Integrable (separate P D H p' p t) := by
    rw [← he]
    exact (hv.integrable_comp hi.aestronglyMeasurable).mpr hi
  have ha : atZero P D H p' p t (shift P H) = nested P D H p' p t := by
    change zeta^H.l * (∫ x, f x) = _
    rw [← hv.integral_comp' f]
    change zeta^H.l * (∫ y, (f ∘ scatter s) y) = _
    rw [he]
    exact congrArg (zeta^H.l * ·) (integral_prod _ hj)
  refine ⟨hj,hj.prod_right_ae,hj.integral_prod_left,ha,?_⟩
  rw [← ha]
  exact (hw t).2

theorem universal {N : ℕ} {e : OrderNine.Campaign.Entry N} (hr : Routed e H)
    (h : Tidy H) (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) (t : Ends) :
    Decomposed P D H p' p t := by
  have hw := h.works hr hp hd hb
  obtain ⟨X,hx,_⟩ := hr
  exact decompose hx.split h hw t
end
end QED.ChainPilot.Marked.Coil
end
