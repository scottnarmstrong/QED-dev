/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinTrimGuard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit integral remainder outside a closed two-mass calculation
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Trim
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open Line (width width_nn)
open Moments (clip)
open QFT.Corner (Has)
variable {z : ℝ × ℝ} {x y t : ℝ}

def keep (t : ℝ) := ((Ioc t 1) ×ˢ (Ioc t 1)).indicator main
def truncated (t : ℝ) := ∫ z, keep t z ∂square

theorem keep_int (t : ℝ) : Integrable (keep t) square :=
  Twin.integrable.indicator (measurableSet_Ioc.prod measurableSet_Ioc)

theorem point (ht : t ∈ J) (hu : u ∈ J) (hv : v ∈ J) :
    |main (u,v) - keep t (u,v)| ≤ edge t u v + edge t v u := by
  have hl := edge_nn ht hu hv
  have hr := edge_nn ht hv hu
  rcases le_or_gt u t with h|h
  · have hx : (u,v) ∉ (Ioc t 1) ×ˢ (Ioc t 1) := fun k => h.not_gt k.1.1
    rw [keep,indicator_of_notMem hx,sub_zero]
    exact (cover hu hv h).trans (le_add_of_nonneg_right hr)
  rcases le_or_gt v t with k|k
  · have hx : (u,v) ∉ (Ioc t 1) ×ˢ (Ioc t 1) := fun a => k.not_gt a.2.1
    rw [keep,indicator_of_notMem hx,sub_zero,flip hu hv]
    exact (cover hv hu k).trans (le_add_of_nonneg_left hl)
  have hx : (u,v) ∈ (Ioc t 1) ×ˢ (Ioc t 1) := ⟨⟨h,hu.2.le⟩,⟨k,hv.2.le⟩⟩
  rw [keep,indicator_of_mem hx,sub_self,abs_zero]
  exact add_nonneg hl hr

theorem bound (ht : t ∈ J) :
    |Twin.result - truncated t| ≤ (8*width/9)*t^2*(1+log (1/t)) := by
  have hi : Integrable main square := Twin.integrable
  have he := edges ht
  have hh : ∀ᵐ z ∂square, ‖main z - keep t z‖ ≤ edge t z.1 z.2 + edge t z.2 z.1 := by
    filter_upwards [both] with z hz
    rw [Real.norm_eq_abs]
    exact point ht hz.1 hz.2
  change |(∫ z, main z ∂square) - (∫ z, keep t z ∂square)| ≤ _
  rw [←integral_sub hi (keep_int t),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le he.1 hh).trans_eq
  rw [he.2,fee,cost]
  ring
end
end QED.ChainPilot.Twin.Trim
end
