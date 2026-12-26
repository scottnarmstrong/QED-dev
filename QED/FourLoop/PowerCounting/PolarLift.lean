/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSafe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuation of the elementary Feynman factors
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

theorem continue_sub {a b : ℂ} {f g : ℝ → ℂ} (h : Continues f a) (k : Continues g b) :
    Continues (fun t => f t - g t) (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((Continues.const (-1)).mul k)

theorem slash_diff (i j : Idx) : Differentiable ℂ (fun v : CVec => slashC v i j) :=
  fun _ => differentiableAt_entry (differentiableAt_slashC differentiableAt_id) i j

variable (P : Params) (D : Ct) (f : Fields) (p : Vec) (i j : Idx)

theorem insertion_lift (y : Gauge G) (a : Option (Port G)) :
    Continues (fun z => insertion P D f y (sectionAt z p) a i j)
      (insertion P D f y (rotate p) a i j) := by
  cases a with
  | some a => exact Continues.const _
  | none =>
    refine axis_entire (rotate p) (f:=fun v => kinetic P D f v i j) ?_
    simp only [kinetic,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact differentiable_const _ |>.mul (((differentiable_const _).mul (slash_diff i j)).add_const _)

theorem photon_lift :
    Continues (fun z => photonV P D (sectionAt z p) i j) (photonV P D (rotate p) i j) := by
  refine axis_entire (rotate p) (f:=fun v => photonV P D v i j) ?_
  have he (m : Idx) : Differentiable ℂ (fun v : CVec => v m) := differentiable_apply _
  exact (differentiable_const _).mul ((differentiable_const _).mul
    ((differentiable_dotC.mul_const _).sub ((he i).mul (he j))))

variable {P}

theorem prop_lift (hp : Regulated P) :
    Continues (fun z => prop P (1 * prescriptionAt z) f (sectionAt z p) i j)
      (prop P 0 f (rotate p) i j) := by
  simp only [prop,epC,Matrix.smul_apply,smul_eq_mul]
  apply (Continues.const _).mul
  apply (axis_inv one_ne_zero _ (rotate_ne (mass_positive hp f) p)).mul
  refine axis_entire (rotate p) (f:=fun v => numC ((flavors P).mass f) v i j) ?_
  exact (differentiable_const _).sub (slash_diff i j)

theorem bridge_lift (hp : Regulated P) :
    Continues (fun z => bridge P (1 * prescriptionAt z) (sectionAt z p) i j)
      (bridge P 0 (rotate p) i j) :=
  (Continues.const _).mul ((Continues.const _).mul
    (continue_sub (axis_inv one_ne_zero _ (rotate_ne hp.hγ p))
      (axis_inv one_ne_zero _ (rotate_ne hp.hΛ p))))

end
end QED.PowerCounting.Polarization
end
