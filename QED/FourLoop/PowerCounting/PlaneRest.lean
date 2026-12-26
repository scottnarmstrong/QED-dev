/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneStraight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rest-frame symmetries commute with the common energy tilt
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

def time : Vec := Pi.single (0:Idx) 1

theorem time_zero : time 0 = 1 := by simp [time]
theorem time_other (i : Idx) (h : i ≠ 0) : time i = 0 := by simp [time,h]
theorem time_dot (v : Vec) : dot time v = -v 0 := by
  simp [time,dot_eq]

theorem time_sq : dot time time = -1 := by rw [time_dot,time_zero]

theorem commutes (h : Orth M) (he : M *ᵥ time = time ∨ M *ᵥ time = -time) :
    cm M * diag = diag * cm M := by
  have hc (i : Idx) (hi : i ≠ 0) : M i 0 = 0 := by
    have h₁ := time_other i hi
    have hv : (M *ᵥ time) i = 0 := by rcases he with he|he <;> simp [he,h₁]
    simpa only [time,Matrix.mulVec_single_one,Matrix.col_apply] using hv
  have hr (j : Idx) (hj : j ≠ 0) : M 0 j = 0 := by
    have hv := h time (Pi.single j 1)
    have hu : (Pi.single j 1 : Vec) 0 = 0 := by simp [hj.symm]
    rw [time_dot,hu] at hv
    have hn (v : Vec) : dot (-time) v = v 0 := by simp [time,dot_eq]
    rcases he with he|he
    · simpa only [he,time_dot,Matrix.mulVec_single_one,Matrix.col_apply,neg_inj] using hv
    · simpa only [he,hn,Matrix.mulVec_single_one,Matrix.col_apply,neg_zero] using hv
  ext i j
  rw [diag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · rw [hj,mul_comm]
    · simp [cm,hr _ hj]
  · by_cases hj : j = 0
    · subst j
      simp [cm,hc _ hi]
    · simp [hi,hj]

theorem abs_det (h : IsSpinLift M S T) : |M.det| = 1 := by
  have he := congrArg Matrix.det h.mul_metricM_mul_transpose
  have hn : IsSpinLift.metricM.det ≠ 0 := by
    have h₀ := congrArg Matrix.det IsSpinLift.metricM_mul_self
    rw [Matrix.det_mul,Matrix.det_one] at h₀
    exact left_ne_zero_of_mul_eq_one h₀
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at he
  have hh : M.det^2 = 1 := mul_right_cancel₀ hn (by
    rw [one_mul]
    exact Eq.trans (by ring) he)
  rcases sq_eq_one_iff.mp hh with h|h <;> simp [h]

theorem real_invariant {J : Mat → ℂ} (hj : Reparam L J) (U : Mat) (hm : |M.det| = 1) :
    J (U * cm M) = J U := by
  have hn : M.det ≠ 0 := abs_pos.mp (hm.symm ▸ zero_lt_one)
  rw [hj U M hn,hm,one_pow,inv_one,one_smul]

end
end QED.PowerCounting.Plane
end
