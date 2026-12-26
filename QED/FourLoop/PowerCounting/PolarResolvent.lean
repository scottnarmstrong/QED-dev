/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-sided inverse for the continued massive electron line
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

theorem clifford (k : CVec) : slashC k * slashC k = (-dotC k k) • (1:Mat) := by
  ext i j
  have hl : Differentiable ℂ (fun v : CVec => (slashC v * slashC v) i j) := by
    simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun m _ => (slash_diff i m).mul (slash_diff m j)
  have hr : Differentiable ℂ (fun v : CVec => ((-dotC v v) • (1:Mat)) i j) :=
    differentiable_dotC.neg.mul_const _
  refine (axis_entire k hl).unique (axis_entire k hr) fun t => ?_
  simp only [slashC_cv,slash_mul_slash,dotC_cv,Complex.ofReal_neg]

def companion (m : ℝ) (k : CVec) := (m:ℂ) • (1:Mat) + slashC k

theorem companion_prod (m : ℝ) (k : CVec) :
    companion m k * numC m k = denC m 0 k • (1:Mat) := by
  simp only [companion,numC,Matrix.mul_sub,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,clifford,smul_add,smul_smul,denC,ofReal_zero,zero_mul,sub_zero]
  simp only [add_smul,pow_two,neg_smul]
  abel

theorem num_prod (m : ℝ) (k : CVec) :
    numC m k * companion m k = denC m 0 k • (1:Mat) := by
  rw [← companion_prod]
  simp only [companion,numC,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub]
  abel

def inverse (P : Params) (f : Fields) (v : Vec) :=
  I • companion ((flavors P).mass f) (rotate v)

theorem inverse_prop (hp : Regulated P) (f : Fields) (v : Vec) :
    inverse P f v * prop P 0 f (rotate v) = 1 := by
  simp only [inverse,prop,epC,Matrix.smul_mul,Matrix.mul_smul,companion_prod,smul_smul]
  rw [mul_mul_mul_comm,one_div,inv_mul_cancel₀ I_ne_zero,one_mul,
    inv_mul_cancel₀ (rotate_ne (mass_positive hp _) _),one_smul]

theorem prop_inverse (hp : Regulated P) (f : Fields) (v : Vec) :
    prop P 0 f (rotate v) * inverse P f v = 1 :=
  mul_eq_one_comm.mp (inverse_prop hp f v)

end
end QED.PowerCounting.Polarization
end
