/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertProfile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A product majorant for every single-flavour Stieltjes transform
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

variable {q s t z : ℝ}

theorem ratio_half (hq : 0 ≤ q) (hs : 0 < s) (ht : 0 < t) :
    q/(q+s*t) ≤ √q/(√s*√t) := by
  have hp := Real.sqrt_pos.mpr hs
  have hq' := sqrt_nonneg q
  have ht' := Real.sqrt_pos.mpr ht
  have hr : √q*(√s*√t) ≤ q+s*t := by
    rw [← Real.sqrt_mul hs.le]
    nlinarith only [hq,mul_pos hs ht,Real.sq_sqrt hq,Real.sq_sqrt (mul_pos hs ht).le,
      sq_nonneg (√q-√(s*t))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hr hq'
  rwa [←mul_assoc,Real.mul_self_sqrt hq] at this

theorem mass_one (hz : z ∈ J) : 1 ≤ √(mass z) := by
  have hm := mass_lower hz
  have hp : 0 ≤ mass z := by linarith
  nlinarith [Real.sqrt_nonneg (mass z),Real.sq_sqrt hp]

theorem profile_bound (hs : 1 ≤ s) (hz : z ∈ J) :
    |profile s z| / √(mass z) ≤ rhoRoot z + log s := by
  have hp := Real.log_nonneg hs
  have hk : 0 ≤ 3/4*(1-z^2) := by nlinarith [hz.1,hz.2]
  have hl : 3/4*(1-z^2) ≤ 1 := by nlinarith
  have ht := mass_one hz
  rw [profile,rhoRoot]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans ht)).trans ?_
  rw [add_div,abs_of_nonneg (mul_nonneg hk hp)]
  exact add_le_add le_rfl ((div_le_self (mul_nonneg hk hp) ht).trans
    (mul_le_of_le_one_left hp hl))

theorem joint_bound (hs : 1 ≤ s) {x : ℝ} (hx : x ∈ J) (hz : z ∈ J) :
    |jointAt s (x,z)| ≤ lambdaRoot x * (rhoRoot z + log s) / √s := by
  have hp := zero_lt_one.trans_le hs
  have hq := Same.qnn hx
  have ht : 0 < mass z := lt_of_lt_of_le (by norm_num) (mass_lower hz)
  simp only [jointAt,lambdaRoot,abs_mul,abs_of_nonneg (div_nonneg hq
    (show 0 ≤ setCKQ x+s*mass z by positivity))]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ratio_half hq hp ht) (abs_nonneg _)) (abs_nonneg _)).trans ?_
  rw [show |setCLambda x| * (|profile s z| * (√(setCKQ x)/(√s*√(mass z)))) =
    |setCLambda x| * √(setCKQ x) * (|profile s z|/√(mass z)) / √s by
    simp only [div_eq_mul_inv,mul_inv];ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (profile_bound hs hz) (by positivity)) (by positivity)

theorem joint_int (ha : Bound lambdaRoot 408) (hb : Bound rhoRoot 204) (hs : 1 ≤ s) :
    Integrable (jointAt s) square := by
  have hi := ha.1.mul_prod (hb.1.add (integrable_const (μ:=μ) (log s)))
  refine (hi.div_const (√s)).mono' (joint_measurable s).aestronglyMeasurable ?_
  filter_upwards [both] with u hu
  rw [Real.norm_eq_abs]
  exact joint_bound hs hu.1 hu.2

theorem pair_has (ha : Bound lambdaRoot 408) (hb : Bound rhoRoot 204) (hs : 1 ≤ s) :
    Has μ (pair s) (area (jointAt s)) := by
  have hi := joint_int ha hb hs
  have hv : pair s =ᵐ[μ] fun z => ∫ x, jointAt s (x,z) ∂μ :=
    inside.mono fun _ hz => fixed_pair hs hz
  exact ⟨hi.integral_prod_right.congr hv.symm,
    (integral_congr_ae hv).trans (integral_prod_symm _ hi).symm⟩

theorem line_has (ha : Bound lambdaRoot 408) (hb : Bound rhoRoot 204) (hs : 1 ≤ s) :
    Has μ (lineAt s) (part s) := by
  have hi := joint_int ha hb hs
  have hv : lineAt s =ᵐ[μ] fun x => ∫ z, jointAt s (x,z) ∂μ :=
    inside.mono fun _ hx => fixed_line hs hx
  exact ⟨hi.integral_prod_left.congr hv.symm, (integral_congr_ae hv).trans
    ((integral_prod _ hi).symm.trans (pair_has ha hb hs).2.symm)⟩

end
end QED.ChainPilot.Insert
end
