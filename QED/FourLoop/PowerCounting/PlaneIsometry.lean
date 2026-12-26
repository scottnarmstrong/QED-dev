/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint frames differ by real symmetries of the energy axis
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
open QED.TwoLoop.PauliZero (reflect_sub_self)
variable {v : Vec}

variable (hv : dot v v = -1) (hn : v 0 ≤ 0)
include hv hn

theorem mirror_orth (s : unitInterval) : Orth (mirror v s) := by
  intro p q
  rw [mirror,reflectMatrix_mulVec,reflectMatrix_mulVec]
  exact dot_reflect (timelike hv hn s) p q

theorem mirror_sq (s : unitInterval) : mirror v s * mirror v s = 1 :=
  reflectMatrix_mul_self (timelike hv hn s)

theorem mirror_det (s : unitInterval) : |(mirror v s).det| = 1 := by
  have hh := congrArg Matrix.det (mirror_sq hv hn s)
  rw [Matrix.det_mul,Matrix.det_one,← pow_two] at hh
  rcases sq_eq_one_iff.mp hh with h|h <;> simp [h]

theorem mirror_time (hm : v = M *ᵥ time ∨ v = -(M *ᵥ time)) :
    (mirror v 1 * M) *ᵥ time = time ∨ (mirror v 1 * M) *ᵥ time = -time := by
  have hh : mirror v 1 *ᵥ v = time := by
    conv_lhs => arg 2; rw [← finish hv hn]
    rw [Matrix.mulVec_mulVec,mirror_sq hv hn,Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec]
  rcases hm with h|h
  · left
    rwa [← h]
  · right
    have he : M *ᵥ time = -v := by rw [h,neg_neg]
    rw [he,Matrix.mulVec_neg,hh]

def family (v : Vec) (s : unitInterval) := cm (mirror v s) * diag

theorem continuous_family : Continuous (family v) :=
  (show Continuous (fun s => cm (mirror v s)) from continuous_matrix fun i j =>
    continuous_ofReal.comp ((continuous_mirror hv hn).matrix_elem i j)).mul continuous_const

theorem family_sq (s : unitInterval) : (family v s).det^2 = diag.det^2 := by
  rw [family,Matrix.det_mul,mul_pow,det_cm,← ofReal_pow]
  have he := congrArg Matrix.det (mirror_sq hv hn s)
  rw [Matrix.det_mul,Matrix.det_one,← pow_two] at he
  rw [he,ofReal_one,one_mul]

theorem family_ne (s : unitInterval) : (family v s).det ≠ 0 := by
  intro he
  have hs := family_sq hv hn s
  rw [he,zero_pow (by decide)] at hs
  exact pow_ne_zero 2 nz hs.symm

end
end QED.PowerCounting.Plane
end
