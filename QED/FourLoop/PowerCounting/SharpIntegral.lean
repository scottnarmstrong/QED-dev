/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpReflect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The antilinear symmetry of each absolutely convergent integral
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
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
open Plane
open QED.GradedProof.SE2Real
open scoped ComplexConjugate

def transform (V : Pins nf na → ℂ) (e : Pins nf na) := ∑ b, mirror e b * conj (V b)

theorem transform_mul (z : ℂ) (V : Pins nf na → ℂ) (e : Pins nf na) :
    transform (fun b => z * V b) e = conj z * transform V e := by
  simp only [transform,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem transform_sum {ι : Type*} (s : Finset ι) (V : ι → Pins nf na → ℂ) (e : Pins nf na) :
    transform (fun b => ∑ i ∈ s, V i b) e = ∑ i ∈ s, transform (V i) e := by
  simp only [transform,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem wick_integral {Q : Line C → Vec} (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (ht : Good P (flavors P) Q (plane 0))
    (pi : Fin nf → Vec) (q : Fin na → Vec) (e : Pins nf na) :
    (-1:ℂ)^(n C+1) * value P (flavors P) D g pi q Q e (plane 0) =
      transform (fun b => value P (flavors P) D g pi q Q b (plane 0)) e := by
  have he (b) : value P (flavors P) D g pi q Q b reflectedPlane =
      value P (flavors P) D g pi q Q b (plane 0) :=
    real_invariant (real_change _ _ _ _ _ _ _ _) _ unimodular
  unfold transform
  conv_rhs => simp only [← he]
  unfold value
  simp only [← integral_conj,← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [evalOn,reflected_lines]
    exact complex _ _ _ _ _ _ _ hc hd (ht.safe x) _
  · intro b _
    exact (conjCLE.toContinuousLinearMap.integrable_comp
      (Plane.integrable D g pi q hc (moments hp.ha hp.hb) (good_reflected ht) b)).const_mul _

theorem real_entry (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (ht : Clear P (flavors P) po pi q C 0)
    (hg : ∀ s, Good P (flavors P) (extPart C po pi q) (plane s)) (e : Pins nf na) :
    transform (entry P D C g po pi q) e = - entry P D C g po pi q e := by
  have he := funext (entry_eq hp hc hd ht hg)
  rw [he,transform_mul,← wick_integral hp hc hd (hg 0),← mul_assoc,phases,neg_mul]

end
end QED.PowerCounting.RealForm
end
