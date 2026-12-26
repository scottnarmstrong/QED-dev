/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugation of the Wick plane is a real reflection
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

def timeFlip : RealMat := Matrix.diagonal (fun i => if i = 0 then -1 else 1)

theorem unimodular : |timeFlip.det| = 1 := by
  simp [timeFlip,Matrix.det_diagonal]

theorem complex_flip : cm timeFlip =
    Matrix.diagonal (fun i => if i = 0 then (-1:ℂ) else 1) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [timeFlip,cm,hi]
  · simp [timeFlip,cm,Matrix.diagonal_apply_ne _ h]

def reflectedPlane := plane 0 * cm timeFlip

theorem slope_conj : conj (slope 0) = -slope 0 := by
  simp [slope]
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

theorem reflected_point (q r : Vec) :
    point reflectedPlane q r = fun j => conj (point (plane 0) q r j) := by
  funext j
  simp only [point,reflectedPlane,← Matrix.mulVec_mulVec,complex_flip,plane,
    Matrix.mulVec_diagonal,cv,Pi.add_apply]
  by_cases h : j = 0 <;> simp [h,slope_conj]

theorem reflected_lines (q : Line C → Vec) (x : Loops (n C)) :
    Plane.lines q reflectedPlane x = bar (Plane.lines q (plane 0) x) :=
  funext fun _ => reflected_point _ _

theorem good_reflected {F : Type} {Φ : Lepton.Flavors F} {Q : Line C → Vec}
    (h : Good P Φ Q (plane 0)) : Good P Φ Q reflectedPlane := by
  intro i
  obtain ⟨b,hb,hx⟩ := h i
  refine ⟨b,hb,fun m hm x => ?_⟩
  rw [reflected_point,den_bar,norm_conj]
  exact hx m hm x

theorem phases (L : ℕ) :
    conj (wick L) * (-1:ℂ)^(L+1) = -wick L := by
  rw [wick,map_mul,map_pow,slope_conj,map_inv₀,conj_ofReal,neg_eq_neg_one_mul,mul_pow,pow_succ]
  have hs : (-1:ℂ)^L * (-1)^L = 1 := by rw [← mul_pow];simp
  linear_combination (-(slope 0)^L * (((2*Real.pi) ^ (4*L) : ℝ) : ℂ)⁻¹) * hs

end
end QED.PowerCounting.RealForm
end
