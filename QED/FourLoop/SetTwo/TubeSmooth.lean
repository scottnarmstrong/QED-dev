/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Holomorphic and continuous sections with only the physical mass assumptions
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem differential {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {k q : Y → CVec} {x : Y}
    (hk : DifferentiableAt ℂ k x) (hq : DifferentiableAt ℂ q x)
    (h1 : Safe P ε (q x + k x)) (h2 : Safe P ε (q x)) (a : Duo) :
    DifferentiableAt ℂ (fun y => vpC {P with ε} (k y) (q y) a.1 a.2) x := by
  unfold vpC
  refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun f _ =>
    (differentiableAt_const _).mul (differentiableAt_trace ?_))
  exact (((differentiableAt_epC _ _ (hq.add hk) (h1 f)).mul (differentiableAt_const _)).mul
    (differentiableAt_epC _ _ hq (h2 f))).mul (differentiableAt_const _)

theorem eta_cont {k q : CVec} (h1 : Safe P ε (q+k)) (h2 : Safe P ε q) (a : Duo) :
    ContinuousAt (fun s => vpC {P with ε := s} k q a.1 a.2) ε := by
  have hc {u : CVec} (hu : Safe P ε u) (f) :
      ContinuousAt (fun s => (denC (P.mass f) s u)⁻¹) ε := by
    refine ContinuousAt.inv₀ (f:=fun s => denC (P.mass f) s u) ?_ (hu f)
    unfold denC
    fun_prop
  unfold ContinuousAt vpC
  simp only [trace_epC_eq]
  refine Tendsto.const_mul (vpConst P) (tendsto_finsetSum _ fun f _ => ?_)
  exact Tendsto.const_mul (P.loopCoeff f:ℂ) (((hc h1 f).tendsto.mul (hc h2 f).tendsto).mul_const _)
end

theorem mk_diff (y : Space) : Differentiable ℂ (fun z => mk z y) := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i <;> simp

theorem turn_cont (b : ℝ) : Continuous (turn b) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [turn,Fin.tail] <;> fun_prop

theorem sections (hp : Regulated P) (he : 0 ≤ ε) (y : Space) (a : Duo) (hz : z ∈ strip P.m) :
    Continuous (data P ε y a z) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := differential (k:=fun _ : CVec => mk z y) (q:=id)
    (differentiableAt_const _) differentiableAt_id (shifted hp he x hz y) (origin hp he x) a
  exact ContinuousAt.comp (f:=turn 0) h.continuousAt (turn_cont _).continuousAt

theorem integrable (hp : Regulated P) (he : 0 ≤ ε) (y : Space) (a : Duo) (hz : z ∈ strip P.m) :
    Integrable (data P ε y a z) :=
  (major_int P ‖z‖ y a).mono' (sections hp he y a hz).aestronglyMeasurable
    (ae_of_all _ (dominates hp he y a hz le_rfl))
end
end QED.ChainPilot.Marked.Coil.Tube
end
