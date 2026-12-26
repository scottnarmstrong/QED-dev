/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameComplex
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity survives a perturbation proportional to the size of the loop momentum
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

variable {w d : CVec} {m : ℝ}

def margin (K B : ℝ) := reach K (B+1)

theorem margin_pos (hK : 0 < K) (hB : 0 < B) : 0 < margin K B :=
  reach_pos hK (by positivity)

theorem relative (hK : 0 < K) (hB : 0 < B) (hR : 1 ≤ R)
    (hd : ‖d‖ ≤ margin K B * R) (hw : 1+‖w‖ ≤ B * R) (hh : R^2 ≤ K * ‖denC m 0 w‖) :
    R^2 ≤ (2*K) * ‖denC m 0 (w+d)‖ := by
  have hr : 0 ≤ R := by linarith
  have hd' : ‖d‖ ≤ R :=
    hd.trans (mul_le_of_le_one_left hr (min_le_left _ _))
  have hi : margin K B * (64*K*(B+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hw' : ‖w+d‖ ≤ (B+1)*R := by
    nlinarith only [hw,norm_add_le w d,hd']
  have he : ‖denC m 0 (w+d) - denC m 0 w‖ ≤ 32*‖d‖*((B+1)*R) := by
    rw [perturb_eq]
    refine (norm_add_le _ _).trans ((add_le_add (dot_bound _ _) (dot_bound _ _)).trans ?_)
    have hw'' : ‖w‖ ≤ (B+1)*R := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hw' (norm_nonneg d),
      mul_le_mul_of_nonneg_left hw'' (norm_nonneg d)]
  have ht : 2*K * ‖denC m 0 (w+d) - denC m 0 w‖ ≤ R^2 := by
    calc
      _ ≤ 2*K * (32*(margin K B * R)*((B+1)*R)) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))) (by positivity)
      _ = margin K B * (64*K*(B+1)) * R^2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hi
  have hj := mul_le_mul_of_nonneg_left (norm_sub_norm_le (denC m 0 w) (denC m 0 (w+d))) hK.le
  rw [norm_sub_rev] at hj
  linarith

def point (U : Mat) (q r : Vec) := U *ᵥ cv r + cv q
def growthAt (U : Mat) (q : Vec) := 1 + ‖U‖ + ‖cv q‖

theorem growth_pos (U : Mat) (q : Vec) : 0 < growthAt U q := by
  unfold growthAt
  positivity

theorem cv_norm (r : Vec) : ‖cv r‖ ≤ ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [cv,Complex.norm_real]
  exact norm_le_pi_norm r i

theorem applied (U : Mat) (r : Vec) : ‖U *ᵥ cv r‖ ≤ ‖U‖ * nu r :=
  (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
    ((cv_norm r).trans (by unfold nu; linarith)) (norm_nonneg _))

theorem point_le (U : Mat) (q r : Vec) : 1 + ‖point U q r‖ ≤ growthAt U q * nu r := by
  have hi := one_le_nu r
  unfold point growthAt
  nlinarith only [hi,applied U r,norm_add_le (U *ᵥ cv r) (cv q),
    mul_le_mul_of_nonneg_left hi (norm_nonneg (cv q))]

end
end QED.PowerCounting.Plane
end
