/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMomentsValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Clipped spectral and reciprocal weights on the original measure
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Moments
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

variable {x y z : ℝ} {n k : ℕ}

open QFT.Corner (Has)

def clip (a b : ℝ) (f : ℝ → ℝ) := (Ioc a b).indicator f

theorem has_clip {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hi : IntervalIntegrable f volume a b) :
    Has μ (clip a b f) (∫ x in a..b, f x) := by
  have he : μ.restrict (Ioc a b) = volume.restrict (Ioc a b) := by
    rw [QFT.Corner.μ,show volume.restrict J = volume.restrict (Ioc (0:ℝ) 1) from
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb)]
  rw [Has,clip,integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    IntegrableOn,he,intervalIntegral.integral_of_le hab]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi,rfl⟩

def weight (a b : ℝ) (k : ℕ) := primitive k (speed 1 a) - primitive k (speed 1 b)

theorem moment (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ) :
    Has μ (clip a b (term k)) (weight a b k) := by
  rw [weight,← panel ha hab hb k]
  exact has_clip ha hab hb ((term_cont k).intervalIntegrable a b)

theorem length (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Has μ (clip a b fun _ => 1) (b-a) := by
  simpa using has_clip ha hab hb ((continuous_const (y:=(1:ℝ))).intervalIntegrable a b)

theorem reciprocal (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Has μ (clip a b fun x => x⁻¹) (log (b/a)) := by
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne'
  rw [←integral_inv_of_pos ha (ha.trans_le hab)]
  exact has_clip ha.le hab hb (hc.intervalIntegrable)
end
end QED.ChainPilot.Twin.Moments
end
