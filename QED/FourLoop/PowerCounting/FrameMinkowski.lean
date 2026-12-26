/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preservation of every propagator denominator on the complex contour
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
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
abbrev RealMat := Matrix Idx Idx ℝ

def cm (M : RealMat) : Mat := M.map Complex.ofReal

def Orth (M : RealMat) := ∀ v w, dot (M *ᵥ v) (M *ᵥ w) = dot v w

theorem spin_orth (h : IsSpinLift M S T) : Orth M := h.dot_mulVec

theorem axis_mul (M : RealMat) (k : CVec) (t : ℝ) :
    axis (cm M *ᵥ k) t = M *ᵥ axis k t := by
  funext i
  simp only [axis,cm,Matrix.mulVec,dotProduct,Matrix.map_apply,re_sum,im_sum,
    mul_re,mul_im,ofReal_re,ofReal_im,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cm_cv (M : RealMat) (p : Vec) : cm M *ᵥ cv p = cv (M *ᵥ p) := by
  funext i
  simp only [cv,cm,Matrix.mulVec,dotProduct,Matrix.map_apply,ofReal_sum,ofReal_mul]

theorem cm_one : cm 1 = 1 := by
  ext i j
  simp [cm,Matrix.one_apply,apply_ite Complex.ofReal]

theorem cm_mul (M N : RealMat) : cm (M * N) = cm M * cm N := by
  ext i j
  simp [cm,Matrix.mul_apply,ofReal_sum]

theorem den_mul (h : Orth M) (k : CVec) (m : ℝ) :
    denC m 0 (cm M *ᵥ k) = denC m 0 k := by
  apply (axis_den 1 _ _).unique (axis_den 1 _ _)
  intro t
  rw [denC_cv,denC_cv,axis_mul,h]

variable {F : Type} {Φ : Lepton.Flavors F} {w : Line C → CVec}

theorem Safe.mul (hw : Safe P Φ w) (h : Orth M) :
    Safe P Φ (fun i => cm M *ᵥ w i) := by
  intro i m hm
  rw [den_mul h]
  exact hw i m hm

end
end QED.PowerCounting.Frame
end
