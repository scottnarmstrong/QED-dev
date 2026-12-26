/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A twice differentiable radial line with two powers of decay
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

structure Curve (C : ℝ) (R : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ s, 0 < s → DifferentiableAt ℝ R s
  twice : ∀ s, 0 < s → DifferentiableAt ℝ (deriv R) s
  bound : ∀ s, 0 < s → |R s| ≤ C / (1+s)^2
  slope : ∀ s, 0 < s → |deriv R s| ≤ C / (1+s)^3
  second : ∀ s, 0 < s → |deriv (deriv R) s| ≤ C / (1+s)^4

theorem decrease {n : ℕ} (hn : 0 ≤ C)
    (hd' : ∀ s, 0 < s → DifferentiableAt ℝ R s)
    (hb' : ∀ s, 0 < s → |deriv R s| ≤ C / (1+s)^n) (hs : 0 < s) (hst : s ≤ t) :
    |R s - R t| ≤ C / (1+s)^n * (t-s) := by
  have hd : ∀ u ∈ Icc s t, DifferentiableAt ℝ R u := fun _ hu => hd' _ (hs.trans_le hu.1)
  have hb : ∀ u ∈ Icc s t, ‖deriv R u‖ ≤ C/(1+s)^n := by
    intro u hu
    rw [Real.norm_eq_abs]
    exact (hb' _ (hs.trans_le hu.1)).trans
      (div_le_div_of_nonneg_left hn (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hu.1 1) _))
  have H := (convex_Icc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_deriv_le
    hd hb (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at H
  exact (abs_sub_comm _ _).le.trans H
theorem Curve.diff (h : Curve C R) (hs : 0 < s) (hst : s ≤ t) :
    |R s - R t| ≤ C / (1+s)^3 * (t-s) :=
  decrease h.nonneg h.smooth h.slope hs hst

theorem Curve.slope_diff (h : Curve C R) (hs : 0 < s) (hst : s ≤ t) :
    |deriv R s - deriv R t| ≤ C / (1+s)^4 * (t-s) :=
  decrease h.nonneg h.twice h.second hs hst
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
