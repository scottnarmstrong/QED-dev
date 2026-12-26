/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index sums with boundary conditions built into the gauge labels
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

def sectionAt (z : ℝ) (p : Vec) := cv (Frame.axis (rotate p) z)
section
variable (P : Params) (D : Ct) (ε : ℝ) (B : Env t G d s) (w : Word t G)
    (F : Vec → CVec) (x : Loops (t+1)) (u : Paint s) (y : Gauge G)

def V (i : Slot w.length s) := insertion P D (tint u i) y (F (atSpin B w x i)) (rule B w i)
def S (i : Slot w.length s) := prop P ε (tint u i) (F (atSpin B w x i))

def trees := ∏ i, photonV P D (F (atWire x (B.transfer i))) (y (B.tree i 0)) (y (B.tree i 1))
def wires := ∏ j, bridge P ε (F (atWire x (B.wire j))) (y (send j)) (y (take j))

def component (a b : Indices w.length s) :=
  (trees P D B F x y * wires P ε B F x y) *
    ∏ i, V P D B w F x u y i (a i) (b i) * S P ε B w F x u i (b i) (a (nextSlot i))

def expanded := ∑ u : Paint s, coefficient P u *
  ∑ y : Lor G, ∑ a, ∑ b, component P D ε B w F x u y.1 a b

end

namespace Valid
variable (h : Valid B w X g) (y : Gauge G)
include h

def labels : Gauge G × Indices w.length s × Indices w.length s ≃ Index κ where
  toFun p := (p.2.1 ∘ h.fv.symm,p.2.2 ∘ h.fv.symm,p.1 ∘ h.photonsAt.symm)
  invFun a := (a.2.2 ∘ X.a,a.1 ∘ X.v,a.2.1 ∘ X.v)
  left_inv p := by
    have he (i) : h.fv.symm (X.v i) = i := h.fv.symm_apply_apply i
    have ha (i) : h.photonsAt.symm (X.a i) = i := h.photonsAt.symm_apply_apply i
    simp only [Function.comp_def,he,ha]
  right_inv a := by
    have he (i) : X.v (h.fv.symm i) = i := h.fv.apply_symm_apply i
    have ha (i) : X.a (h.photonsAt.symm i) = i := h.photonsAt.apply_symm_apply i
    simp only [Function.comp_def,he,ha]

variable (a b : Indices w.length s)

theorem alpha (i) : (h.labels (y,a,b)).1 (X.v i) = a i :=
  congrArg a (h.fv.symm_apply_apply _)

theorem beta (i) : (h.labels (y,a,b)).2.1 (X.v i) = b i :=
  congrArg b (h.fv.symm_apply_apply _)

theorem vector (j) : (h.labels (y,a,b)).2.2 (X.a j) = y j :=
  congrArg y (h.photonsAt.symm_apply_apply _)

def legs : Legs C where
  a := Fin.elim0
  b := Fin.elim0
  c i := X.a (.inl i)
  out_eq i := i.elim0
  in_eq i := i.elim0
  vec_eq := h.probe

theorem constraint : pins h.legs (h.labels (y,a,b)) = active ↔ Pinned y := by
  simp only [pins,active,Prod.mk.injEq,Subsingleton.elim (α:=Fin 0 → Idx) _ 0,
    true_and]
  change (fun i => (h.labels (y,a,b)).2.2 (X.a (.inl i))) = _ ↔ _
  simp only [funext_iff,h.vector,Pinned]

theorem index_sum (A : Index κ → ℂ) :
    (∑ l, if pins h.legs l = active then A l else 0) =
      ∑ y : Lor G, ∑ a, ∑ b, A (h.labels (y.1,a,b)) := by
  rw [← h.labels.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,h.constraint,← Finset.ite_sum_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

end Valid

end
end QED.PowerCounting.Polarization
end
