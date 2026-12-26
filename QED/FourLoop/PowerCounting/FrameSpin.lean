/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin and Lorentz contractions for the three kinds of local tensor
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

variable {i j : Idx}

theorem expand (X A B : Mat) (i j : Idx) :
    (A * X * B) i j = ∑ a, ∑ b, A i a * B b j * X a b := by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem recover (h : IsSpinLift M S T) {X Y : Mat} (he : S * X * T = Y) :
    X = T * Y * S := by
  rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,h.mul_eq_one',Matrix.one_mul,
    Matrix.mul_assoc,h.mul_eq_one',Matrix.mul_one]

theorem gauge (h : IsSpinLift M S T) (c : ℂ) (i j μ : Idx) :
    c * gamma μ i j = ∑ a, ∑ b, ∑ ν,
      T i a * S b j * (M μ ν : ℂ) * (c * gamma ν a b) := by
  have he := recover h (h.mul_gamma_mul μ)
  rw [he,expand]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

def twoSpin (d f : ℂ) (v : Vec) : Mat := d • slash v + f • (1 : Mat)

theorem fermion (h : IsSpinLift M S T) (c d f : ℂ) (v : Vec) (i j : Idx) :
    c * twoSpin d f (M *ᵥ v) i j = ∑ a, ∑ b, T i a * S b j * (c * twoSpin d f v a b) := by
  have he : S * twoSpin d f (M *ᵥ v) * T = twoSpin d f v := by
    simp only [twoSpin,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      h.mul_slash_mul,Matrix.mul_one,h.mul_eq_one]
  rw [recover h he,expand]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def twoPhoton (v : Vec) (i j : Idx) := dot v v * Minkowski.metric i j - v i * v j

theorem tensor (h : IsSpinLift M S T) (v : Vec) (i j : Idx) :
    twoPhoton (M *ᵥ v) i j = ∑ a, ∑ b, M i a * M j b * twoPhoton v a b := by
  rw [twoPhoton,h.dot_mulVec,← h.lorentz_left]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,twoPhoton]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem photonCt (h : IsSpinLift M S T) (c : ℂ) (d : ℝ) (v : Vec) (i j : Idx) :
    c * ((d * twoPhoton (M *ᵥ v) i j:ℝ):ℂ) = ∑ a, ∑ b,
      (M i a:ℂ) * (M j b:ℂ) * (c * ((d * twoPhoton v a b:ℝ):ℂ)) := by
  rw [tensor h]
  simp only [ofReal_mul,ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end QED.PowerCounting.Frame
end
