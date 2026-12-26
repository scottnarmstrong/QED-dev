/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneLaw
public import QED.GradedProof.SE2RealSharp
public import QED.TwoLoop.LoopBoundTwoExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The antilinear spin symmetry at each real Wick vertex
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

def mirror (e b : Pins nf na) := outer 1 cMat (-cMat) e b

theorem expand_sharp (X : Mat) (i j : Idx) :
    sharp X i j = ∑ a, ∑ b, (-cMat) i a * cMat b j * conj (X a b) := by
  rw [sharp,← Matrix.neg_mul,← Matrix.neg_mul,Frame.expand]
  rfl

theorem imaginary {z : ℂ} (hz : conj z = -z) {X : Mat} (hx : sharp X = X) (i j : Idx) :
    -(z * X i j) = ∑ a, ∑ b, (-cMat) i a * cMat b j * conj (z * X a b) := by
  have h := expand_sharp (z • X) i j
  rw [sharp_smul,hz,hx,Matrix.smul_apply,smul_eq_mul,neg_mul] at h
  exact h

theorem dirac (z : ℂ) (hz : conj z = -z) (i j μ : Idx) :
    -(z * gamma μ i j) = ∑ a, ∑ b, ∑ ν,
      (-cMat) i a * cMat b j * ((1 : RealMat) μ ν : ℂ) * conj (z * gamma ν a b) := by
  rw [imaginary hz (sharp_gamma μ)]
  simp [Matrix.one_apply,apply_ite Complex.ofReal,mul_ite,ite_mul]

theorem spinor (d f : ℝ) (v : Vec) : sharp (twoSpin d f v) = twoSpin d f v := by
  rw [twoSpin,sharp_add,sharp_smul,sharp_smul,sharp_slash,sharp_one,conj_ofReal,conj_ofReal]

theorem light_sum (Y : Idx → Idx → ℂ) (i j : Idx) :
    (∑ a, ∑ b, ((1 : RealMat) i a : ℂ) * ((1 : RealMat) j b : ℂ) * Y a b) = Y i j := by
  simp [Matrix.one_apply,apply_ite Complex.ofReal,mul_ite,ite_mul]

theorem no_spin (d : ℝ) (v : Vec) (i j : Idx) :
    -(-(I / 2) * ((d * twoPhoton v i j:ℝ):ℂ)) = ∑ a, ∑ b,
      ((1 : RealMat) i a : ℂ) * ((1 : RealMat) j b : ℂ) *
        conj (-(I / 2) * ((d * twoPhoton v a b:ℝ):ℂ)) := by
  rw [light_sum (fun i j => conj (-(I / 2) * ((d * twoPhoton v i j:ℝ):ℂ)))]
  norm_num
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  ring

theorem local_reality (e a b c d m : ℝ) (l : VertexKind) (v : l ≠ .photonCt → Vec)
    (u : Fin l.photonSlots → Vec) (x : Local l) :
    -localFactor e a b c d m l v u x = ∑ y,
      unitKernel 1 cMat (-cMat) l x y * conj (localFactor e a b c d m l v u y) := by
  cases l <;> simp only [Local,Fintype.sum_prod_type,unitKernel,
    Frame.row,Frame.col,gauge_prod,gaugeCt_prod,fermionCt_prod,photonCt_prod,one_mul,mul_one,
    localFactor,ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false,dite_true,dite_false]
  · exact dirac _ (by simp) _ _ _
  · exact dirac _ (by simp) _ _ _
  · exact imaginary (by simp) (spinor _ _ _) _ _
  · exact no_spin _ _ _ _

end
end QED.PowerCounting.RealForm
end
