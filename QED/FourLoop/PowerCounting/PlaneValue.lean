/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneJacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphic dependence of the integrated diagram and the real Jacobian law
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
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}
variable (D g)
variable (α β : Wick.FermionVertex κ → Idx) (lor : Wick.PhotonSlot κ → Idx)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec)

def Reparam (L : ℕ) (J : Mat → ℂ) :=
  ∀ U M, Matrix.det M ≠ 0 → J (U * cm M) = ((|M.det| ^ L)⁻¹:ℝ) • J U

def AnalyticLines (J : Mat → ℂ) (U : Mat) :=
  ∀ A, Entire A → ∀ z, A z = U → AnalyticAt ℂ (fun w => J (A w)) z

theorem analytic_from_zero {f : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ (fun w => f (w+z)) 0) : AnalyticAt ℂ f z := by
  have hh : AnalyticAt ℂ (fun w => w-z) z := analyticAt_id.sub analyticAt_const
  have hg := (show AnalyticAt ℂ (fun w => f (w+z)) (z-z) by
    rwa [sub_self]).comp (f:=fun w => w-z) hh
  simpa only [Function.comp_def,sub_add_cancel] using hg

variable [Fintype F]

def value (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
    (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (q : Line C → Vec) (e : Pins nf na) (U : Mat) :=
  ∫ x, evalOn P Φ D g pIn qIn q e U x

theorem real_change (P : Params) (Φ : Lepton.Flavors F) (q : Line C → Vec) (e : Pins nf na) :
    Reparam (n C) (value P Φ D g pIn qIn q e) := by
  intro U M hm
  unfold value
  rw [← simultaneous hm]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [evalOn,lines_act])

theorem integrable (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Good P Φ q U) (e : Pins nf na) :
    Integrable (evalOn P Φ D g pIn qIn q e U) :=
  control_integrable (eval_control D g pIn qIn hc hv (A:=fun _ => U)
    (fun _ _ => differentiable_const _) ht e)

theorem analytic_value (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Good P Φ q U) (e : Pins nf na) :
    AnalyticLines (value P Φ D g pIn qIn q e) U := by
  intro A hA z hz
  have he : Good P Φ q (A (0+z)) := by rwa [zero_add,hz]
  apply analytic_from_zero
  exact (eval_control D g pIn qIn hc hv (hA.translate z) he e).analytic.1

end
end QED.PowerCounting.Plane
end
