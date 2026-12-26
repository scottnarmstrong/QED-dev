/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic families of linear complex contours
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

def Entire (A : ℂ → Mat) := ∀ i j, Differentiable ℂ (fun z => A z i j)

namespace Entire

variable {A : ℂ → Mat}

theorem cont (h : Entire A) : Continuous A :=
  continuous_matrix fun i j => (h i j).continuous

theorem translate (h : Entire A) (z : ℂ) : Entire (fun t => A (t+z)) :=
  fun i j => (h i j).comp (differentiable_id.add_const z)

theorem left (h : Entire A) (U : Mat) : Entire (fun t => U * A t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact fun z => DifferentiableAt.fun_sum fun k _ => (h k j z).const_mul _

theorem point_diff (h : Entire A) (q r : Vec) :
    Differentiable ℂ (fun t => point (A t) q r) := by
  refine differentiable_pi.mpr fun i z => ?_
  simp only [point,Pi.add_apply,Matrix.mulVec,dotProduct]
  exact (DifferentiableAt.fun_sum fun j _ => (h i j z).mul_const _).add_const _

theorem det (h : Entire A) : Differentiable ℂ (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  intro z
  exact DifferentiableAt.fun_sum fun σ _ =>
    (DifferentiableAt.fun_finsetProd fun i _ => h (σ i) i z).const_mul _

end Entire

theorem point_cont (U : Mat) (q : Vec) (a : Row L) :
    Continuous (fun x : Loops L => point U q (reading a x)) := by
  have hr : Continuous (fun x : Loops L => reading a x) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (a i : ℝ)
  have hc : Continuous (fun x : Loops L => cv (reading a x)) :=
    continuous_pi fun i => continuous_ofReal.comp ((continuous_apply i).comp hr)
  exact (continuous_const.matrix_mulVec hc).add continuous_const

end
end QED.PowerCounting.Plane
end
