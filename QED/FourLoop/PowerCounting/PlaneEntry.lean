/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer from the arbitrary chosen contour to a linear plane at small momenta
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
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
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Network

def entry (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (e : Pins nf na) :=
  value0 P D C g po pi q e.1 e.2.1 e.2.2

def scale (L : ℕ) := zeta^L * (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹

theorem straight_entry (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (ht : Clear P (flavors P) po pi q C 0) (e : Pins nf na) :
    entry P D C g po pi q e =
      scale (n C) * value P (flavors P) D g pi q (extPart C po pi q) e diag := by
  have hh := independent P _ D g po pi q e.1 e.2.1 e.2.2
    hc hd (moments hp.ha hp.hb) (chosen ⟨_,ht⟩) ht
  apply hh.trans
  simp only [response,integralAtZero,deformed,scale,value,evalOn,base_lines,amplitude,
    integral_const_mul,mul_assoc]

theorem moved (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (ht : Clear P (flavors P) po pi q C 0)
    (h : IsSpinLift M S T) (e : Pins nf na) :
    value P (flavors P) D g (act M pi) (act M q)
        (extPart C (act M po) (act M pi) (act M q)) e (cm M * diag) =
      ∑ b, outer M S T e b * value P (flavors P) D g pi q (extPart C po pi q) b diag := by
  unfold value
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [evalOn,base_move,base_lines]
    exact complex_law _ _ _ _ pi q _ hc.attached hd (safe_along _ _ _ _ ht x) h e
  · intro b _
    exact (integrable D g pi q hc (moments hp.ha hp.hb) (good_base ht) b).const_mul _

end
end QED.PowerCounting.Plane
end
