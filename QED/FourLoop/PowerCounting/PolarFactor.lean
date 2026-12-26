/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binding the local Feynman factors to wire labels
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

namespace Valid
variable (h : Valid B w X g)
include h
variable (hl : 0 < w.length) (P : Params) (D : Ct) (x : Loops (t+1)) (z : ℝ)
    (u : Paint s) (y : Gauge G) (a b : Indices w.length s)

theorem vertex_product :
    sites P (flavors P) D (h.fill hl P u) g 0 0 (h.cutPlane x z) (h.labels (y,a,b)) =
      (∏ i, V P D B w (sectionAt z) x u y i (a i) (b i)) * trees P D B (sectionAt z) x y := by
  rw [sites_eq,← h.allSites.prod_comp,Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change site _ _ _ _ _ _ _ _ (X.v i).1 (atVertex _ (X.v i).1) = _
    rw [spin_site _ _ _ _ _ _ _ _ (h.on_loop i) (h.level_zero _),h.filled,h.kinetic_input,
      h.alpha,h.beta,show (h.labels (y,a,b)).2.2 ∘ X.a = y from funext (h.vector y a b)]
    rfl
  · exact Finset.prod_congr rfl fun i _ => by
      change site _ _ _ _ _ _ _ _ (X.z i) (atVertex _ (X.z i)) = _
      rw [h.tree_site,h.vector,h.vector]
      rfl

theorem electron_product :
    (∏ f, spinLines P (flavors P) (h.fill hl P u) (h.cutPlane x z) f
      ((h.labels (y,a,b)).2.1 f.1) ((h.labels (y,a,b)).1 f.tail)) =
      ∏ i, S P P.ε B w (sectionAt z) x u i (b i) (a (nextSlot i)) := by
  rw [← h.spin.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  change spinLines _ _ _ _ (X.e i) ((h.labels (y,a,b)).2.1 (X.e i).1) ((h.labels (y,a,b)).1 (X.e i).tail) = _
  simp only [spinLines,h.heads,h.filled,h.tails,h.alpha,h.beta,cutPlane,sliced,h.eval_spin,
    S,prop,sectionAt,epC_cv]

theorem photon_product :
    (∏ j, lightLines P (h.cutPlane x z) j
      ((h.labels (y,a,b)).2.2 j.1) ((h.labels (y,a,b)).2.2 j.head)) =
      wires P P.ε B (sectionAt z) x y := by
  rw [← h.light.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  change lightLines _ _ (X.p i) ((h.labels (y,a,b)).2.2 (X.p i).1) ((h.labels (y,a,b)).2.2 (X.p i).head) = _
  rw [lightLines,Matrix.of_apply,h.current_input,h.src,h.dst,h.vector,h.vector,
    bridge,sectionAt,phC_cv]
  cases X.rev i
  · rfl
  · exact congrArg ((1/I:ℂ) * ·) (photonPropagator_neg_swap _ _ _ _ _ _)

theorem pointwise :
    sites P (flavors P) D (h.fill hl P u) g 0 0 (h.cutPlane x z) (h.labels (y,a,b)) *
    Frame.lines (spinLines P (flavors P) (h.fill hl P u) (h.cutPlane x z))
      (lightLines P (h.cutPlane x z)) (h.labels (y,a,b)) =
    component P D P.ε B w (sectionAt z) x u y a b := by
  rw [h.vertex_product,Frame.lines,h.electron_product,h.photon_product,component,
    Finset.prod_mul_distrib]
  ring

theorem spin_sum :
    Frame.indexed P (flavors P) D (h.fill hl P u) g 0 0 (h.cutPlane x z) active =
    ∑ y : Lor G, ∑ a, ∑ b, component P D P.ε B w (sectionAt z) x u y.1 a b := by
  rw [Frame.indexed,identify P _ D _ g _ _ _ h.legs,diagram,network]
  rw [h.index_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => h.pointwise hl P D x z _ _ _ _

include hl in
theorem on_slice :
    Frame.weighted P (flavors P) D g 0 0 (h.cutPlane x z) active =
      expanded P D P.ε B w (sectionAt z) x := by
  rw [Frame.weighted,Graded.regulatedAmplitude,h.flavor_sum hl]
  exact Finset.sum_congr rfl fun u _ => congrArg (coefficient P u * ·) (h.spin_sum hl P D x z u)

end Valid

end
end QED.PowerCounting.Polarization
end
