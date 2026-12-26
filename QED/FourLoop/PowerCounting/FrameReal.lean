/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameWick
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariance of routed momenta and the real, flavor-summed integrand
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (φ : Flavoring F κ) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (k : Line C → Vec)

variable (pOut : Fin nf → Vec)

theorem ext (M) (i : Line C) :
    extPart C (act M pOut) (act M pIn) (act M qIn) i =
      M *ᵥ extPart C pOut pIn qIn i := by
  let f : Vec →+ Vec := { toFun := fun v => M *ᵥ v
                          map_zero' := Matrix.mulVec_zero _
                          map_add' := Matrix.mulVec_add _ }
  change _ = f _
  simp only [extPart,externalMomentum,apply_ite f,map_zero,map_sum,map_add,map_sub]
  rfl

theorem routed (M) (x : Loops L) :
    lineMomentum₂ C (act M pOut) (act M pIn) (act M qIn) (act M x) =
      act M (lineMomentum₂ C pOut pIn qIn x) := by
  funext i
  simp only [lineMomentum₂_eq_loopCoeff,ext]
  unfold act
  rw [lineMomentum₂_eq_loopCoeff,Matrix.mulVec_add]
  congr 1
  let f := Matrix.mulVecLin M
  change _ = f _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (f.map_smul _ _).symm

variable [Fintype F] [DecidableEq F]

def weighted (e : Pins nf na) := Graded.regulatedAmplitude P Φ D C g pIn qIn k
  e.1 e.2.1 e.2.2

theorem real_law (hc : ExternalsAttached C) (h : IsSpinLift M S T) (e : Pins nf na) :
    weighted P Φ D g (act M pIn) (act M qIn) (act M k) e =
      ∑ p, outer M S T e p * weighted P Φ D g pIn qIn k p := by
  unfold weighted Graded.regulatedAmplitude
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  change _ * indexed P Φ D ψ g _ _ _ e = _
  rw [wick P Φ D ψ g pIn qIn k hc h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

end
end QED.PowerCounting.Frame
end
