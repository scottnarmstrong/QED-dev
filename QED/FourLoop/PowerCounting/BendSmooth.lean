/-
Released under Apache 2.0.
Portions adapted from QED/ChainProof/SetALinkIntVCx.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.BendGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analyticity is needed only for the denominators actually present
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {ι : Type} [Fintype ι] {a : ι → Row L} {q : ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

theorem diff_list (ε : ℝ) (l : List ℝ) {w : CVec}
    (h : ∀ M ∈ l, denC M ε w ≠ 0) : DifferentiableAt ℂ (dProdC ε l) w := by
  induction l with
  | nil => exact differentiableAt_const _
  | cons M l ih =>
    have hr : dProdC ε (M::l) = fun w => (denC M ε w)⁻¹ * dProdC ε l w := rfl
    rw [hr]
    exact ((differentiable_denC M ε w).inv (h M (by simp))).mul
      (ih (fun M hM => h M (by simp [hM])))

theorem prescription_list (l : List ℝ) {ε : ℝ} {w : CVec}
    (h : ∀ M ∈ l, denC M ε w ≠ 0) :
    ContinuousAt (fun u : ℝ => dProdC u l w) ε := by
  induction l with
  | nil => exact continuousAt_const
  | cons M l ih =>
    have hr : (fun u => dProdC u (M::l) w) = fun u => (denC M u w)⁻¹ * dProdC u l w := rfl
    have hc : Continuous (fun u : ℝ => denC M u w) :=
      continuous_const.sub (continuous_ofReal.mul continuous_const)
    rw [hr]
    exact (hc.continuousAt.inv₀ (h M (by simp))).mul
      (ih (fun M hM => h M (by simp [hM])))

variable {Nc : ι → CVec → ℂ} {ε : ℝ} {w : CLoops L}

theorem diff_product (hN : ∀ i, Differentiable ℂ (Nc i)) (c : ℂ)
    (h : ∀ i, ∀ M ∈ ms i, denC M ε (lc (a i) (q i) w) ≠ 0) :
    DifferentiableAt ℂ (lineG Nc a q ms ε c) w := by
  unfold lineG
  refine DifferentiableAt.const_mul ?_ c
  have hi (i : ι) : DifferentiableAt ℂ
      (fun w => Nc i (lc (a i) (q i) w) * dProdC ε (ms i) (lc (a i) (q i) w)) w :=
    (((hN i) _).comp w (differentiable_lc _ _ w)).mul
      ((diff_list ε (ms i) (h i)).comp w (differentiable_lc _ _ w))
  exact (HasFDerivAt.finsetProd fun i _ => (hi i).hasFDerivAt).differentiableAt

theorem prescription_point (Nc : ι → CVec → ℂ) (c : ℂ)
    (h : ∀ i, ∀ M ∈ ms i, denC M ε (lc (a i) (q i) w) ≠ 0) :
    ContinuousAt (fun u : ℝ => lineG Nc a q ms u c w) ε := by
  unfold lineG
  refine continuousAt_const.mul ?_
  unfold ContinuousAt
  apply tendsto_finsetProd
  intro i _
  exact (continuousAt_const.mul (prescription_list (ms i) (h i))).tendsto

end
end QED.PowerCounting
end
