/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneChange
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour invariance along a continuous path with fixed squared determinant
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

variable {J : Mat → ℂ} {X : Type} [TopologicalSpace X] [PreconnectedSpace X]

theorem one_of_det_sq (h : U.det^2 = 1) (hn : U.det ≠ -1) : U.det = 1 := by
  rcases sq_eq_one_iff.mp h with h|h
  · exact h
  · exact (hn h).elim

theorem near_one : ∀ᶠ U in 𝓝 (1:Mat), U.det ≠ -1 :=
  (continuous_id.matrix_det.continuousAt (x:=(1:Mat))).eventually_ne (by
    simp only [id,Matrix.det_one]
    norm_num)

theorem local_change {V : Mat} (hu : U.det ≠ 0)
    (hsq : V.det^2 = U.det^2)
    (hV : (U⁻¹*V).det^L * J (U * (U⁻¹*V)) = J U)
    (hne : (U⁻¹*V).det ≠ -1) : J V = J U := by
  have hh : (U⁻¹*V).det^2 = 1 := by
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_pow,hsq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hu)]
  rw [one_of_det_sq hh hne,one_pow,one_mul,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),Matrix.one_mul] at hV
  exact hV

theorem along_path {A : X → Mat} (hA : Continuous A) (hi : ∀ s, (A s).det ≠ 0)
    (hsq : ∀ s t, (A s).det^2 = (A t).det^2)
    (h : ∀ s, ∀ᶠ W in 𝓝 (1:Mat), W.det^L * J (A s * W) = J (A s))
    (x y : X) : J (A x) = J (A y) := by
  suffices hh : IsLocallyConstant (fun s => J (A s)) from hh.apply_eq_of_preconnectedSpace x y
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  have ht : Tendsto (fun t => (A s)⁻¹ * A t) (𝓝 s) (𝓝 (1:Mat)) := by
    simpa only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hi s))] using
      (show Continuous (fun t => (A s)⁻¹ * A t) from continuous_const.mul hA).tendsto s
  filter_upwards [ht.eventually (h s),ht.eventually near_one] with t hv hn
  exact local_change (hi s) (hsq t s) hv hn

end
end QED.PowerCounting.Plane
end
