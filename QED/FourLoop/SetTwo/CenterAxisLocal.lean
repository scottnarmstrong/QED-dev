/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Value and mass terms sampled on the electron shell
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

def val (R : ℝ → ℝ) := ∫ x in (0:ℝ)..1, valueAt R x
def massVal (R : ℝ → ℝ) := ∫ x in (0:ℝ)..1, massAt R x

theorem val_int (h : Ready T R) : IntervalIntegrable (valueAt R) volume 0 1 := by
  obtain ⟨K,hK⟩ := h.decay
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (value_chart.integrate hK)

theorem mass_int (h : Ready T R) : IntervalIntegrable (massAt R) volume 0 1 := by
  obtain ⟨K,hK⟩ := h.decay
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (mass_chart.integrate hK)

theorem val_bound (h : Ready T R) : |val R| ≤ 1/(3*T) := by
  have hi : IntervalIntegrable (fun x : ℝ => x^2/T) volume 0 1 :=
    (show Continuous (fun x : ℝ => x^2/T) by fun_prop).intervalIntegrable _ _
  rw [val,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one (val_int h).norm hi ?_).trans_eq ?_
  · intro x hx
    rw [Real.norm_eq_abs,valueAt,abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (flat h (shellArg_nonneg 1 hx))
      (sq_nonneg x)).trans_eq (by ring)
  rw [intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

theorem mass_bound (h : Ready T R) : |massVal R| ≤ 4/T := by
  rw [massVal,← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := massAt R) (a := 0) (b := 1) (C := 4/T) ?_
  · simpa using hb
  filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
  rw [uIoc_of_le zero_le_one] at hx
  have hs := shell_pos (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,lt_of_le_of_ne hx.2 hx₁⟩)
  have hh := h.flat _ hs
  rw [massAt,Real.norm_eq_abs,abs_mul,abs_of_pos hx.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ((abs_add_le ..).trans ?_)
  rw [abs_mul,abs_of_pos hs]
  exact (add_le_add hh.1 hh.2).trans_eq (by ring)
end
end QED.ChainPilot.Centered
end
