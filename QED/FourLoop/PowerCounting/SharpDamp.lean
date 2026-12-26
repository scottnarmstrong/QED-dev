/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compact homotopy to the imaginary energy axis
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

def slope (s : unitInterval) : ℂ := ((s:ℝ):ℂ) + ((1/2:ℝ):ℂ) * I
def plane (s : unitInterval) : Mat :=
  Matrix.diagonal (fun i => if i = 0 then slope s else 1)

theorem det (s : unitInterval) : (plane s).det = slope s := by simp [plane,Matrix.det_diagonal]

theorem invertible (s : unitInterval) : (plane s).det ≠ 0 := by
  rw [det]
  intro h
  have he := congrArg Complex.im h
  norm_num [slope] at he

theorem at_one : plane 1 = Plane.diag := by
  have he : slope 1 = zeta := by simp [slope,zeta]
  simp [plane,he,Plane.diag]

theorem path : Continuous plane := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0
    · simp only [plane,Matrix.diagonal_apply_eq,hi,↓reduceIte,slope]
      exact (continuous_ofReal.comp continuous_subtype_val).add continuous_const
    · simp [plane,hi]; exact continuous_const
  · simp [plane,Matrix.diagonal_apply_ne _ h]; exact continuous_const

theorem plane_den (s : unitInterval) (v : Vec) (m : ℝ) :
    denC m 0 (point (plane s) 0 v) =
      pole (sq3 (Fin.tail v) + m^2) 0 0 (slope s) (v 0) := by
  rw [← pole_eq]
  congr 1
  funext j
  simp only [point,plane,Matrix.mulVec_diagonal,cv,Pi.add_apply,Pi.zero_apply]
  fin_cases j <;> simp [QED.ChainProof.RepsIntBB.mk,Fin.tail] <;> rfl

theorem positive (s : unitInterval) (u t : ℝ) :
    u + 1/4*t^2 ≤ 3 * ‖pole u 0 0 (slope s) t‖ := by
  have h := pole_identity u 0 0 (slope s) t
  rw [show (slope s).re = (s:ℝ) by simp [slope],
    show (slope s).im = 1/2 by simp [slope]] at h
  let d := pole u 0 0 (slope s) t
  have hi := (neg_le_abs d.im).trans (Complex.abs_im_le_norm d)
  have h' : (s:ℝ) * -d.im ≤ ‖d‖ :=
    (mul_le_mul_of_nonneg_left hi s.2.1).trans (mul_le_of_le_one_left (norm_nonneg _) s.2.2)
  nlinarith only [h,h',Complex.re_le_norm d,sq_nonneg ((s:ℝ)*t)]

theorem control (s : unitInterval) {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ‖pole u 0 0 zeta t‖ ≤ 24 * ‖pole u 0 0 (slope s) t‖ := by
  simp only [pole,ofReal_zero,zero_mul,sub_zero,add_zero] at *
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg hu,norm_pow,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.sq_norm,normSq_apply,show zeta.re = 1 by simp [zeta],
    show zeta.im = 1/2 by simp [zeta]]
  have hp := positive s u t
  simp only [pole,ofReal_zero,zero_mul,sub_zero,add_zero] at hp
  nlinarith [sq_nonneg t]

theorem allowed (s : unitInterval) (hp : Regulated P) (C : Contraction nf na κ) :
    Good P (flavors P) (0 : Line C → Vec) (plane s) := by
  intro i
  obtain ⟨b,hb,h⟩ := good_origin P hp C i
  refine ⟨b*24,by positivity,fun m hm x => ?_⟩
  have ht := h m hm x
  rw [← at_one,Pi.zero_apply,plane_den,show slope 1 = zeta by simp [slope,zeta]] at ht
  rw [Pi.zero_apply,plane_den,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (control s (add_nonneg (sq3_nonneg _) (sq_nonneg _)) _) hb.le)

end
end QED.PowerCounting.RealForm
end
