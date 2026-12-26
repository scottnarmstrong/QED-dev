/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.ResolvePlane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Holomorphic transforms with an integrable signed weight
-/

@[expose] public section
open Set MeasureTheory Filter Topology Complex QFT.Corner
namespace QFT.Fold.Extension
noncomputable section
variable {q : ℂ} {x A : ℝ} {f : ℝ → ℝ}

variable {X : Type} [MeasurableSpace X] {M : Measure X} {u w : X → ℝ}

def sum (M : Measure X) (w u : X → ℝ) (q : ℂ) :=
  ∫ x, (w x:ℂ) * frac q (u x) ∂M

theorem estimate (hw : Measurable w) (hu : Measurable u)
    (hi : Integrable w M) (hj : ∀ᵐ x ∂M, u x ∈ J) (hq : q ∈ region) :
    Integrable (fun x => (w x:ℂ) * frac q (u x)) M := by
  refine (hi.abs.mul_const ‖q‖).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold frac
    fun_prop
  filter_upwards [hj] with x hx
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (frac_le hq hx) (abs_nonneg _)

theorem holomorphic (hw : Measurable w) (hu : Measurable u)
    (hi : Integrable w M) (hj : ∀ᵐ x ∂M, u x ∈ J) :
    AnalyticOnNhd ℂ (sum M w u) region := by
  unfold sum
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated opened
    (fun q hq => (estimate hw hu hi hj hq).aestronglyMeasurable)
    (hj.mono fun _ hx _ hq => analyticAt_const.mul (frac_diff hx _ hq)) ?_
  intro z hz
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds hz)
  refine ⟨r,hr,_,hi.abs.mul_const (r+‖z‖),fun q h => ?_⟩
  have hq := hs h
  rw [Metric.mem_ball,dist_eq_norm_sub] at h
  filter_upwards [hj] with x hx
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((frac_le hq hx).trans
    ((norm_le_norm_sub_add q z).trans (add_le_add_left h.le _))) (abs_nonneg _)
end
end QFT.Fold.Extension
end
