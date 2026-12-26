/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraComplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuity in the spatial components including zero spatial momentum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)

theorem space_cont (z : ℂ) : Continuous (fun y => mk z y) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem factor_cont (P : Params) (z : ℂ) (a : Duo) :
    Continuous (fun y => Tube.factor P ‖z‖ y a) := by
  unfold Tube.factor Tube.total Tube.fee Tube.price Tube.bound Tube.traceCost Tube.cost
  fun_prop

theorem tcont (hp : Regulated P) (hz : z ∈ strip P.m) (a : Duo) (y : Space) :
    ContinuousAt (fun y => totalAt P 0 y a z) y := by
  let v := Tube.factor P ‖z‖ y a + 1
  have hv : ∀ᶠ u in 𝓝 y, Tube.factor P ‖z‖ u a < v :=
    ((factor_cont P z a).tendsto y).eventually (gt_mem_nhds (lt_add_one _))
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun x => v * jb 5 x) ?_ ?_ ((integrable_jb le_rfl).const_mul v) ?_)
  · exact Eventually.of_forall fun u => (Tube.sections hp le_rfl u a hz).aestronglyMeasurable
  · filter_upwards [hv] with u hu
    refine ae_of_all _ fun x => (Tube.dominates hp le_rfl u a hz le_rfl x).trans ?_
    exact mul_le_mul_of_nonneg_right hu.le (by unfold jb; positivity)
  refine ae_of_all _ fun x => ?_
  have h := Tube.differential (k:=id) (q:=fun _ : CVec => turn 0 x)
    differentiableAt_id (differentiableAt_const _)
      (Tube.shifted hp le_rfl x hz y) (Tube.origin hp le_rfl x) a
  exact h.continuousAt.tendsto.comp ((space_cont z).tendsto y)

theorem left_cont (hp : Regulated P) (hz : z ∈ strip P.m) (a : Duo) (D : Ct) (y : Space) :
    ContinuousAt (fun y => low (oneLoop P D) (-(mk z y)) a) y := by
  simp only [subtracted]
  exact (tcont hp hz a y).sub (continuousAt_const.mul
    ((tensor_diff a).continuous.comp (space_cont z)).continuousAt)

theorem right_cont (hp : Regulated P) (hz : z ∈ strip P.m) (a : Duo) (y : Space) :
    ContinuousAt (fun y => vp P (mk z y) a) y := by
  have hq : Continuous (fun y => scale P (mk z y)) :=
    (differentiable_dotC.continuous.comp (space_cont z)).div_const _
  have ha := (analytic_one (suitable hp) _ (valid hp.hm hz y)).continuousAt
  exact (continuousAt_const.mul (ha.tendsto.comp (f:=fun y => scale P (mk z y)) (hq.tendsto y))).mul
    ((tensor_diff a).continuous.comp (space_cont z)).continuousAt
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
