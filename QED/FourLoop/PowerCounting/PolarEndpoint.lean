/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the continued amplitude in the certified cyclic layout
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

theorem expanded_lift (hp : Regulated P) (D : Ct) (B : Env t G d s) (w : Word t G)
    (x : Loops (t+1)) :
    Continues (fun z => expanded P D (1 * prescriptionAt z) B w (sectionAt z) x)
      (expanded P D 0 B w rotate x) := by
  unfold expanded
  refine Continues.sum _ fun u _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun y _ => Continues.sum _ fun a _ => Continues.sum _ fun b _ => ?_
  unfold component trees wires
  refine Continues.mul (Continues.mul (Continues.prod _ fun i _ => ?_)
    (Continues.prod _ fun j _ => ?_)) (Continues.prod _ fun i _ => ?_)
  · exact photon_lift ..
  · exact bridge_lift _ _ _ hp
  · exact (insertion_lift ..).mul (prop_lift _ _ _ _ hp)

namespace Valid
variable (h : Valid B w X g)
include h

theorem endpoint (hl : 0 < w.length) (hp : Regulated P)
    (hd : Shared (flavors P) D g C) (x : Loops (t+1)) :
    raw P D C g (h.route x) = expanded P D 0 B w rotate x := by
  refine (axis_amplitude P (flavors P) D g 0 0 (h.route x) one_ne_zero hd
    (route_safe h hp x) active).unique (expanded_lift hp D B w x) (fun z => ?_)
  exact h.on_slice hl {P with ε := 1 * prescriptionAt z} D x z

theorem evaluation (hl : 0 < w.length) (hp : Regulated P)
    (hc : External C) (hd : Shared (flavors P) D g C) (hn : n C = t+1) :
    Integrable (expanded P D 0 B w rotate) ∧
    Plane.entry P D C g 0 0 0 active =
      RealForm.wick (t+1) * ∫ x, expanded P D 0 B w rotate x :=
  routed_entry (X:=h.arcs) hp hc hd hn h.balanced h.pivots _ (h.endpoint hl hp hd)

end Valid

end
end QED.PowerCounting.Polarization
end
