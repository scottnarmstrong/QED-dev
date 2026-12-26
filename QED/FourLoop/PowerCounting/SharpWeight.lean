/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpDamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The product of determinant and integral is constant along the deformation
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

theorem invariant {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {A : X → Mat} {J : Mat → ℂ} (hA : Continuous A) (hi : ∀ s, (A s).det ≠ 0)
    (h : ∀ s, ∀ᶠ W in 𝓝 (1:Mat), W.det^L * J (A s * W) = J (A s))
    (x y : X) : (A x).det^L * J (A x) = (A y).det^L * J (A y) := by
  suffices hh : IsLocallyConstant (fun s => (A s).det^L * J (A s)) from
    hh.apply_eq_of_preconnectedSpace x y
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  have ht : Tendsto (fun t => (A s)⁻¹ * A t) (𝓝 s) (𝓝 (1:Mat)) := by
    simpa only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hi s))] using
      (show Continuous (fun t => (A s)⁻¹ * A t) from continuous_const.mul hA).tendsto s
  filter_upwards [ht.eventually (h s)] with t hv
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hi s)),
    Matrix.one_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_pow] at hv
  rw [← hv,← mul_assoc,← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (hi s)),one_mul]

def wick (L : ℕ) :=
  (slope 0)^L * (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹

theorem entry_eq (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (ht : Clear P (flavors P) po pi q C 0)
    (hg : ∀ s, Good P (flavors P) (extPart C po pi q) (plane s)) (e : Pins nf na) :
    entry P D C g po pi q e =
      wick (n C) * value P (flavors P) D g pi q (extPart C po pi q) e (plane 0) := by
  have h := invariant path invertible
    (J:=value P (flavors P) D g pi q (extPart C po pi q) e)
    (fun s => Plane.change D g pi q hc (moments hp.ha hp.hb) (hg s) e) 1 0
  rw [at_one,det_diag,det] at h
  rw [straight_entry hp hc hd ht,scale,wick,mul_right_comm,h,mul_right_comm]

end
end QED.PowerCounting.RealForm
end
