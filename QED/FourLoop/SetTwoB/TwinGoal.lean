/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinRecover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two precise analytic obligations suffice for II(b)
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

theorem positive (hu : u ∈ J) : 0 < profile 1 u := by
  have h₁ := pow_lt_one₀ hu.1.le hu.2 (by decide : (4:ℕ) ≠ 0)
  have h : 0 < speed 1 u := Real.sqrt_pos.mpr (by linarith only [h₁])
  have hh := (speed_range zero_le_one u).2
  exact div_pos (mul_pos h (by nlinarith)) (by norm_num)

theorem Pass.measurable (h : Pass K) : AEStronglyMeasurable K square := by
  have hp := finite (a:=1) le_rfl
  have hm := (hp.mul_prod hp).aestronglyMeasurable
  refine ((physical_meas h).aemeasurable.div hm.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [both] with v hv
  exact mul_div_cancel_left₀ _ (mul_ne_zero (positive hv.1).ne' (positive hv.2).ne')

theorem Pass.bound (h : Pass K) : ∃ C, Bound K C := by
  obtain ⟨C,hC,hb⟩ := (unit_control h).bounded
  exact ⟨C,hC,h.measurable,hb⟩

theorem Pass.evaluates (h : Pass K) {g : OrderNine.Campaign.Scheme} (hg : Solitary.Sends g) :
    Block (Solitary.contribution g) (target K) := by
  obtain ⟨_,hK⟩ := h.bound
  exact physical hK h hg

theorem Pass.interval (h : Pass K) {g : OrderNine.Campaign.Scheme} (hg : Solitary.Sends g)
    {A r : ℝ} (hr : |target K - A| ≤ r) : Band (Solitary.contribution g) A r := by
  obtain ⟨_,hK⟩ := h.bound
  exact numerical hK h hg hr

theorem Pass.integrable (h : Pass K) : Integrable (test (profile 1) (profile 1) K) square := by
  obtain ⟨_,hK⟩ := h.bound
  exact hK.product (finite le_rfl) (finite le_rfl)
end
end QED.ChainPilot.Twin
end
