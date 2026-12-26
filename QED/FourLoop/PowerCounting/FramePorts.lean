/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameSplit
public import QED.FourLoop.PowerCounting.FrameKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization at the ends of internal and external lines
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

variable (M S T) (H : Legs C)

def outer (p q : Pins nf na) :=
  (∏ i, T (p.1 i) (q.1 i)) * (∏ i, S (q.2.1 i) (p.2.1 i)) *
    ∏ j, (M (p.2.2 j) (q.2.2 j) : ℂ)
def onSpin (p q : Pair) := S q.1 p.1 * T p.2 q.2
def onLight (p q : Pair) := (M p.1 q.1 : ℂ) * (M p.2 q.2 : ℂ)

theorem over_lines (x y : Index κ) :
    kernel M S T x y =
      outer M S T (pins H x) (pins H y) *
        (∏ f : FermionLine C, onSpin S T (spinPorts x f) (spinPorts y f)) *
        (∏ g : PhotonLine C, onLight M (lightPorts x g) (lightPorts y g)) := by
  rw [kernel,(left_split H).prod,(right_split H).prod,(light_split H).prod,Fintype.prod_sum_type]
  simp only [outer,pins,onSpin,spinPorts,onLight,lightPorts,Finset.prod_mul_distrib,side,
    Sum.elim_inl,Sum.elim_inr]
  ring

def lines (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) (x : Index κ) :=
  (∏ f : FermionLine C, X f (x.2.1 f.1) (x.1 f.tail)) *
  (∏ g : PhotonLine C, Y g (x.2.2 g.1) (x.2.2 g.head))

theorem collect (e : Pins nf na) (c : ℂ) (U : FermionLine C → Pair → ℂ)
    (V : PhotonLine C → Pair → ℂ) :
    (∑ x, if pins H x = e then c * (∏ f, U f (spinPorts x f)) * (∏ g, V g (lightPorts x g))
      else 0) = c * (∏ f, ∑ s, U f s) * (∏ g, ∑ s, V g s) := by
  let F (z : LabelsAt C) := if z.1 = e then c * (∏ f, U f (z.2.1 f)) *
    (∏ g, V g (z.2.2 g)) else 0
  change (∑ x, F (byEndpoints H x)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type,Fintype.prod_sum,Fintype.prod_sum]
  rw [Finset.sum_eq_single e]
  · simp only [F,Fintype.sum_prod_type,↓reduceIte,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  · intro p _ hp
    simp [F,hp]
  · simp

theorem column (e : Pins nf na) (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) (y : Index κ) :
    (∑ x, if pins H x = e then kernel M S T x y * lines X Y x else 0) =
      outer M S T e (pins H y) *
      ((∏ f, ∑ z : Pair, onSpin S T z (spinPorts y f) * X f z.1 z.2) *
       (∏ g, ∑ z : Pair, onLight M z (lightPorts y g) * Y g z.1 z.2)) := by
  rw [← mul_assoc,← collect H e]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : pins H x = e
  · rw [ite_eq_left hx,ite_eq_left hx,over_lines M S T H,hx]
    simp only [lines,spinPorts,lightPorts,Finset.prod_mul_distrib]
    ring
  · rw [ite_eq_right hx,ite_eq_right hx]

end
end QED.PowerCounting.Frame
end
