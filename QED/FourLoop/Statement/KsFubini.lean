/-
Adapted from QED-dev, Chain/SetAFubini by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsDensity
public import QED.Chain.ChainBLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The product of one- and two-loop polarization functions

We use the extra x² in the set (a) dispersive estimate. This gives an
integrable product majorant even in the presence of the additional
one-loop polarization.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

open QED.Chain.ChainB

def integrandX (x : ℝ) := 2 * (1-x) * piHat (x^2/(1-x)) * piHat4 (x^2/(1-x))
def mixed : ℝ := ∫ x in (0:ℝ)..1, integrandX x
def both (δ x : ℝ) := 2 * setAF δ x * piHat (x^2/(1-x))

theorem weight_le {δ x : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    2 * δ / (1-δ^2) * setAKer δ x ≤ x^2 / 2 := by
  have ha : 0 < 1-δ^2 := by nlinarith [hδ.1,hδ.2]
  have hb := sub_pos.mpr hx.2
  have hc := sub_pos.mpr hδ.2
  have he : 2 * δ / (1-δ^2) * setAKer δ x =
      2 * δ * (x^2*(1-x)) / ((1-δ^2)*x^2+4*(1-x)) := by unfold setAKer;field_simp
  have hd : 0 < (1-δ^2)*x^2+4*(1-x) := by positivity
  rw [he,div_le_div_iff₀ hd (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg hb.le hc.le) (sq_nonneg x),
    mul_nonneg ha.le (sq_nonneg (x^2))]

theorem both_integrable :
    Integrable (Function.uncurry both)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have hρ := (integrableOn_ksRho.mono_set Ioo_subset_Ioc_self).norm
  have hπ := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp intervalIntegrable_moment
  refine Integrable.mono' (hρ.mul_prod hπ) ?_ ?_
  · have ha : Measurable (fun t : ℝ × ℝ => piHat (t.2^2/(1-t.2))) :=
      (measurable_comp_photonVar measurable_piHat).comp measurable_snd
    exact (integrable_setAF.aestronglyMeasurable.const_mul 2).mul ha.aestronglyMeasurable
  · rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    rintro ⟨δ,x⟩ ⟨hδ,hx⟩
    have hp : 0 ≤ piHat (x^2/(1-x)) := piHat_nonneg (photonVar_pos hx).le
    have he := (setAWeight_mem hδ hx).1
    change ‖2 * setAF δ x * piHat (x^2/(1-x))‖ ≤ ‖ksRho δ‖ * (x^2 * piHat (x^2/(1-x)))
    rw [show setAF δ x = ksRho δ * (2*δ/(1-δ^2)*setAKer δ x) by unfold setAF;ring,
      norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_of_nonneg he, Real.norm_of_nonneg hp]
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_le hδ hx) (norm_nonneg (ksRho δ))) hp
    linarith

theorem fixed_x {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    integrandX x = ∫ δ in Ioo (0:ℝ) 1, both δ x := by
  unfold integrandX both
  rw [integral_mul_const,integral_const_mul,← interval_eq_Ioo,
    ← one_sub_mul_piHat4_photonVar hx]
  ring

theorem mixed_integrable : IntervalIntegrable integrandX volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine both_integrable.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (fixed_x hx).symm

theorem fixed_u {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    2/(1+u)^2 * (∫ x in Ioo (0:ℝ) 1, both (ksDelta u) x) = integrand u := by
  have he : ∀ x, both (ksDelta u) x =
      (2 * (2*ksDelta u/(1-ksDelta u^2)) * ksRho (ksDelta u)) *
        (setAKer (ksDelta u) x * piHat (x^2/(1-x))) := by
    intro x
    unfold both setAF
    ring
  simp only [he,integral_const_mul]
  rw [← interval_eq_Ioo, (inner_value hu).2,ksRho_ksDelta hu]
  have h0 := hu.1
  have h1 : 0 < 1-ksDelta u^2 := by
    obtain ⟨ha,hb⟩ := ksDelta_mem hu
    nlinarith
  have hj : 2/(1+u)^2 * (2*ksDelta u/(1-ksDelta u^2)) = (1-u)/(u*(1+u)) := by
    field_simp
    unfold ksDelta
    field_simp
    ring
  unfold integrand
  rw [show 2*(1-u)/(u*(1+u)) = 2 * ((1-u)/(u*(1+u))) by ring,← hj]
  ring

theorem mixed_eq : mixed = ∫ u in Ioo (0:ℝ) 1, integrand u := by
  unfold mixed
  rw [interval_eq_Ioo]
  calc
    _ = ∫ x in Ioo (0:ℝ) 1, ∫ δ in Ioo (0:ℝ) 1, both δ x :=
      setIntegral_congr_fun measurableSet_Ioo (fun _ hx => fixed_x hx)
    _ = ∫ δ in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1, both δ x :=
      (integral_integral_swap both_integrable).symm
    _ = _ := by
      rw [integral_Ioo_comp_ksDelta]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ hu => fixed_u hu

end
end QED.ChainPilot.KS
end
