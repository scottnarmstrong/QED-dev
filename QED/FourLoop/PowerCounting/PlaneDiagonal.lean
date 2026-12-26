/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlanePath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The straight Wick contour as a complex matrix on each independent loop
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

def diag : Mat := Matrix.diagonal (fun i => if i = 0 then zeta else 1)

theorem det_diag : diag.det = zeta := by simp [diag,Matrix.det_diagonal]

theorem nz : diag.det ≠ 0 := by
  rw [det_diag]
  intro h
  have he := congrArg Complex.re h
  simp [zeta] at he

theorem zero_shift (x : Loops L) : bent 0 x = fun i => diag *ᵥ cv (x i) := by
  funext i j
  simp only [diag,Matrix.mulVec_diagonal,cv]
  fin_cases j <;> simp [bent,move,times,spaces,Fin.tail]

theorem cv_reading (a : Row L) (x : Loops L) :
    cv (reading a x) = ∑ s, (a s:ℂ) • cv (x s) := by
  funext i
  simp [cv,reading,Finset.sum_apply]

theorem point_eq (U : Mat) (a : Row L) (q : Vec) (x : Loops L) :
    point U q (reading a x) = lc a q (fun i => U *ᵥ cv (x i)) := by
  unfold point lc
  rw [cv_reading]
  congr 1
  let f := Matrix.mulVecLin U
  change f _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => f.map_smul _ _

theorem base_eq (a : Row L) (q : Vec) (x : Loops L) :
    point diag q (reading a x) = lc a q (bent 0 x) := by
  rw [point_eq,zero_shift]

theorem base_lines (pOut pIn : Fin nf → Vec) (qIn : Fin na → Vec) (x : Loops (n C)) :
    lines (extPart C pOut pIn qIn) diag x = along pOut pIn qIn C 0 x :=
  funext fun i => base_eq (coefficients C i) _ _

theorem base_point (M : RealMat) (q r : Vec) :
    point (cm M * diag) (M *ᵥ q) r = cm M *ᵥ point diag q r := by
  rw [point,point,Matrix.mulVec_add,Matrix.mulVec_mulVec,cm_cv]

theorem base_move (M : RealMat) (pOut pIn : Fin nf → Vec) (qIn : Fin na → Vec) (x : Loops (n C)) :
    lines (extPart C (act M pOut) (act M pIn) (act M qIn)) (cm M * diag) x =
      fun i => cm M *ᵥ along pOut pIn qIn C 0 x i := by
  funext i
  rw [← base_lines]
  simp only [lines,Frame.ext,base_point]

end
end QED.PowerCounting.Plane
end
