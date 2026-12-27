/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFoldLimit
public import QED.FourLoop.SetTwo.SameSpectralBudget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scale and monotonicity of a single vacuum-polarization density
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

theorem positive_profile (ha : 1 ≤ a) (u : ℝ) : 0 ≤ profile a u := by
  obtain ⟨hx,hy⟩ := speed_range (zero_le_one.trans ha) u
  have h : 0 ≤ 1-speed a u ^ 2/3 := by nlinarith
  exact div_nonneg (mul_nonneg hx h) (by norm_num)

theorem decreasing (ha : 1 ≤ a) (hb : a ≤ b) (u : ℝ) : profile b u ≤ profile a u := by
  have h := zero_le_one.trans ha
  obtain ⟨hx,hy⟩ := speed_range h u
  obtain ⟨hx',hy'⟩ := speed_range (h.trans hb) u
  have hd : speed b u ≤ speed a u :=
    Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hb (by positivity)) _)
  have h₁ : 0 ≤ 1-(speed a u ^ 2+speed a u * speed b u+speed b u ^ 2)/3 := by
    nlinarith only [hx,hy,hx',hy',sq_nonneg (speed a u - speed b u)]
  apply sub_nonneg.mp
  convert mul_nonneg (div_nonneg (sub_nonneg.mpr hd) (by norm_num : (0:ℝ) ≤ 2)) h₁ using 1
  unfold profile slow
  ring

theorem finite (ha : 1 ≤ a) : Integrable (profile a) μ := by
  have h := profile_suitable ha
  refine one_has.1.mono' h.measurable.aestronglyMeasurable ?_
  exact inside.mono fun u hu => (Real.norm_eq_abs _).trans_le (h.bound _ hu.1)

def area := ∫ u, profile 1 u ∂μ

theorem area_bounds : 0 ≤ area ∧ area ≤ 1 := by
  refine ⟨integral_nonneg (positive_profile le_rfl),?_⟩
  rw [←one_has.2]
  exact integral_mono_ae (finite le_rfl) one_has.1
    (inside.mono fun u h => (le_abs_self _).trans ((profile_suitable le_rfl).bound _ h.1))

theorem extend (ha : 1 ≤ a) :
    (∫ u, profile a u ∂μ) = ∫ u in Ioi (0:ℝ), profile a u := by
  rw [μ,← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  by_cases h : u ∈ J
  · rw [indicator_of_mem h,indicator_of_mem (mem_Ioi.mpr h.1)]
  rw [indicator_of_notMem h]
  by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu),(profile_suitable ha).vanish u
      (le_of_not_gt fun he => h ⟨hu,he⟩)]
  rw [indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu)]

theorem scale (ha : 1 ≤ a) : (∫ u, profile a u ∂μ) = area / fourth a := by
  have hp := zero_lt_one.trans_le ha
  have he : profile a = fun u => profile 1 (fourth a*u) := by
    funext u
    simp only [profile,speed,mul_pow,fourth_power hp.le,one_mul]
  rw [area,extend ha,extend le_rfl,he,integral_comp_mul_left_Ioi _ _ (fourth_pos hp),
    mul_zero,smul_eq_mul,div_eq_inv_mul]
end
end QED.ChainPilot.Twin
end
