/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Estimates for a signed radial insertion
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

theorem flat (h : Ready T R) (hs : 0 ≤ s) : |R s| ≤ 1/T := by
  rcases hs.eq_or_lt with h0 | h0
  · have := h.pos
    simp only [← h0,h.zero,abs_zero]
    positivity
  exact (h.flat s h0).1

theorem geom (h : Ready T R) (hs : 0 < s) : |R s| ≤ 1/(2*√s*√T) :=
  (h.mild.value s hs).trans_eq (by ring)

theorem root_bounds (h : Ready T R) (hs : 0 < s) :
    |R s| ≤ 1/(2*√T*√s) ∧ |deriv R s| ≤ 3/(2*√T*(s*√s)) :=
  ⟨(h.mild.value s hs).trans_eq (by ring), (h.mild.slope s hs).trans_eq (by ring)⟩

theorem geom_slope (h : Ready T R) (hs : 0 < s) : s * |deriv R s| ≤ 3/(2*√s*√T) := by
  have ht := h.pos
  refine (mul_le_mul_of_nonneg_left (h.mild.slope s hs) hs.le).trans_eq ?_
  field_simp

theorem slope (h : Ready T R) (hs : 0 < s) : |deriv R s| ≤ 3/(s*T) := by
  rw [mul_comm s T,← div_div,le_div_iff₀ hs,mul_comm]
  exact (h.flat s hs).2

theorem change_le (h : Ready T R) (hs : 0 < s) (hst : s ≤ t) :
    |R t - R s| ≤ 3/(s*T)*(t-s) := by
  obtain ⟨_,hC⟩ := h.decay
  have ht := h.pos
  have hd : ∀ u ∈ Icc s t, DifferentiableAt ℝ R u := fun u hu =>
    hC.smooth u (hs.trans_le hu.1)
  have hb : ∀ u ∈ Icc s t, ‖deriv R u‖ ≤ 3/(s*T) := by
    intro u hu
    rw [Real.norm_eq_abs]
    exact (slope h (hs.trans_le hu.1)).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (mul_le_mul_of_nonneg_right hu.1 ht.le))
  have H := (convex_Icc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_deriv_le
    hd hb (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using H

theorem shift (h : Ready T R) (ha : 0 ≤ a) :
    IntegrableOn (fun u => R (a+u)) (Ioi (0 : ℝ)) := by
  obtain ⟨K,hK⟩ := h.decay
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul K).integrableOn)
    (h.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs]
  exact (hK.bound _ (add_pos_of_nonneg_of_pos ha hu0)).trans (by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hK.nonneg (by positivity) (by nlinarith))

theorem deriv_shift (h : Ready T R) (ha : 0 ≤ a) :
    IntegrableOn (fun u => (1+(a+u))*deriv R (a+u)) (Ioi (0 : ℝ)) := by
  obtain ⟨K,hK⟩ := h.decay
  have hD := measurable_deriv R
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul K).integrableOn)
    (show Measurable (fun u => (1+(a+u))*deriv R (a+u)) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hs := add_pos_of_nonneg_of_pos ha hu0
  have h1 : 0 < 1+(a+u) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1]
  refine (mul_le_mul_of_nonneg_left (hK.slope _ hs) h1.le).trans ?_
  calc
    _ = K/(1+(a+u))^2 := by field_simp
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hK.nonneg (by positivity) (by nlinarith)
end
end QED.ChainPilot.Centered
end
