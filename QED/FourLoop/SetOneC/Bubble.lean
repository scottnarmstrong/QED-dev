/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Copies

/-!
# Group I(c): the weight of the inner bubble

`bubble_statement` proves `BubbleStatement`: with the weight `T ^ (-β)` the density of the inner
bubble converges in `L¹` to the one without regulators when the two heavy masses tend to infinity.
With `n` the smaller of the two squared masses, the copies together contribute at most
`1 / √(1 - n v⁴)` to the profile and nothing for `n v⁴ ≥ 1` (`copies_profile`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density)
open QED.ChainPilot.Same.Folded

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {x y c d n v p : ℝ}

theorem profile_le_speed {s : ℝ} (hs : 0 ≤ s) (v : ℝ) : |profile s v| ≤ speed s v / 2 := by
  have h := speed_range hs v
  have := slow_delta h (show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 from ⟨le_rfl, zero_le_one⟩)
  simpa [slow, profile, abs_of_nonneg h.1] using this

/-- The contribution of the copies to the profile, for ordered masses. -/
theorem profile_ordered (hx : 1 ≤ x) (hxy : x ≤ y) (hc : 1 + c + d = 0)
    (hm : 1 + c * x + d * y = 0) (v : ℝ) :
    |c * profile x v + d * profile y v| ≤ 1 / √(1 - x * v ^ 4) := by
  have hz : 0 ≤ v ^ 4 := by positivity
  rcases le_or_gt 1 (x * v ^ 4) with h | h
  · rw [above h, above (h.trans (mul_le_mul_of_nonneg_right hxy hz))]
    simp
  have hx0 : 0 ≤ x := by linarith
  have ha := speed_range hx0 v
  have hb := speed_range (hx0.trans hxy) v
  have ha0 : 0 < speed x v := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have ha2 : speed x v ^ 2 = 1 - x * v ^ 4 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hb2 : 1 - y * v ^ 4 ≤ speed y v ^ 2 := by
    rcases le_total 0 (1 - y * v ^ 4) with h | h
    · exact (Real.sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  have hba : speed y v ≤ speed x v :=
    Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hxy hz) _)
  have hg : |d| * (y - x) = x - 1 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy), ← abs_mul, copies_gap hc hm,
      abs_of_nonneg (by linarith)]
  have h1 := profile_le_speed hx0 v
  have h2 : |profile y v - profile x v| ≤ (speed x v - speed y v) / 2 := by
    have := slow_delta hb ha
    rwa [abs_sub_comm (speed y v), abs_of_nonneg (sub_nonneg.mpr hba)] at this
  change _ ≤ 1 / speed x v
  rw [le_div_iff₀ ha0, show c * profile x v + d * profile y v =
    -profile x v + d * (profile y v - profile x v) by linear_combination profile x v * hc]
  have h3 : |d| * (speed x v - speed y v) * speed x v ≤ 1 := by
    have e : (speed x v - speed y v) * speed x v ≤ (y - x) * v ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) hb.1]
    have := mul_le_mul_of_nonneg_left e (abs_nonneg d)
    rw [← mul_assoc, ← mul_assoc, hg] at this
    nlinarith
  have h4 : |-profile x v + d * (profile y v - profile x v)| ≤
      speed x v / 2 + |d| * ((speed x v - speed y v) / 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    gcongr
  refine (mul_le_mul_of_nonneg_right h4 ha0.le).trans ?_
  nlinarith [ha.2]

/-- **The contribution of the copies to the profile.** -/
theorem copies_profile (hX : Regulated X) (v : ℝ) :
    |X.c₁ * profile (X.M₁ ^ 2 / X.m ^ 2) v + X.c₂ * profile (X.M₂ ^ 2 / X.m ^ 2) v| ≤
      1 / √(1 - lightest X * v ^ 4) := by
  obtain ⟨hx, hy, hm⟩ := copies_facts hX
  have hc := hX.ha
  unfold lightest
  rcases le_total (X.M₁ ^ 2 / X.m ^ 2) (X.M₂ ^ 2 / X.m ^ 2) with h | h
  · rw [min_eq_left h]
    exact profile_ordered hx h hc hm v
  · rw [min_eq_right h, add_comm]
    exact profile_ordered hy h (by linarith) (by linarith) v

/-- The scaled majorant. It vanishes for `t ≥ 1`. -/
def bubbleBound (p t : ℝ) : ℝ := t ^ (p - 1) * (1 / √(1 - t ^ 4))

theorem bubbleBound_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bubbleBound p t := by
  unfold bubbleBound; positivity

theorem bubbleBound_integrable (hp : 0 < p) : IntegrableOn (bubbleBound p) (Ioi 0) := by
  have hm : Measurable (bubbleBound p) := by unfold bubbleBound; fun_prop
  have h1 : IntegrableOn (bubbleBound p) (Ioo 0 1) := by
    have i1 : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have i2 : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_left 1
      simp only [sub_zero, sub_self] at h
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h.symm
    refine ((i1.const_mul 2).add (i2.const_mul 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 : 0 < 1 - t := sub_pos.mpr ht.2
    have hle : 1 - t ≤ 1 - t ^ 4 :=
      sub_le_sub_left (pow_le_of_le_one ht.1.le ht.2.le (by norm_num)) _
    have hs : 1 / √(1 - t ^ 4) ≤ (1 - t) ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h0) (Real.sqrt_le_sqrt hle)
    have hq := Real.rpow_nonneg h0.le (-(1 / 2) : ℝ)
    have hr := Real.rpow_nonneg ht.1.le (p - 1)
    rw [Real.norm_of_nonneg (bubbleBound_nonneg ht.1.le)]
    refine (mul_le_mul_of_nonneg_left hs hr).trans ?_
    simp only [Pi.add_apply]
    rcases le_total t (1 / 2) with h | h
    · have : (1 - t) ^ (-(1 / 2) : ℝ) ≤ 2 := by
        rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]
        refine inv_le_of_inv_le₀ two_pos (Real.le_sqrt_of_sq_le ?_)
        norm_num
        linarith
      nlinarith
    · have : t ^ (p - 1) ≤ 2 := by
        refine (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
          (show (-1 : ℝ) ≤ p - 1 by linarith)).trans ?_
        rw [Real.rpow_neg_one]
        exact inv_le_of_inv_le₀ two_pos (by linarith)
      nlinarith
  rw [← Ioo_union_Ici_eq_Ioi (zero_lt_one' ℝ)]
  have h0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ici 1) := integrableOn_zero
  refine h1.union (h0.congr_fun (fun t ht => ?_) measurableSet_Ici)
  dsimp only
  rw [bubbleBound, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (one_le_pow₀ ht))]
  simp

/-- The difference of the weights is bounded by the scaled majorant. -/
theorem weight_diff (hX : Regulated X) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hkn : k ^ 4 = lightest X) (hv : 0 < v) :
    |density X v - 4 / v * profile 1 v| * mass v ^ (-β) ≤
      4 * k ^ (1 - 4 * β) * bubbleBound (4 * β) (k * v) := by
  have e : density X v - 4 / v * profile 1 v = 4 / v *
      (X.c₁ * profile (X.M₁ ^ 2 / X.m ^ 2) v + X.c₂ * profile (X.M₂ ^ 2 / X.m ^ 2) v) := by
    unfold density QFT.Fold.Extension.simple profileAt
    field_simp
    ring
  have hM : mass v ^ (-β) ≤ v ^ (4 * β) := by
    unfold mass
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by norm_num) (by positivity), inv_div,
      ← Real.rpow_natCast v 4, ← Real.rpow_mul hv.le]
    push_cast
    exact div_le_self (by positivity) (Real.one_le_rpow (by norm_num) hβ.le)
  have hM0 : 0 ≤ mass v ^ (-β) := Real.rpow_nonneg (by unfold mass; positivity) _
  have hp := copies_profile hX v
  rw [← hkn, ← mul_pow] at hp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 / v)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hM hM0
    (by positivity)).trans_eq ?_
  have h1 : k ^ (1 - 4 * β) * k ^ (4 * β - 1) = 1 := by
    rw [← Real.rpow_add hk]; simp
  have h2 : v ^ (4 * β - 1) = v ^ (4 * β) / v := by rw [Real.rpow_sub hv, Real.rpow_one]
  rw [bubbleBound, Real.mul_rpow hk.le hv.le, h2]
  linear_combination (-(4 * (v ^ (4 * β) / v) * (1 / √(1 - (k * v) ^ 4)))) * h1

/-- The `L¹` distance of the weights. -/
theorem bubble_le (hX : Regulated X) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hkn : k ^ 4 = lightest X) :
    ∫ v, |density X v - 4 / v * profile 1 v| * mass v ^ (-β) ∂QFT.Corner.μ ≤
      4 * (∫ t in Ioi 0, bubbleBound (4 * β) t) * k ^ (-(4 * β)) := by
  have hi := bubbleBound_integrable (p := 4 * β) (by linarith)
  have hi' : IntegrableOn (fun v => 4 * k ^ (1 - 4 * β) * bubbleBound (4 * β) (k * v)) (Ioi 0) := by
    have h : IntegrableOn (fun v => bubbleBound (4 * β) (k * v)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff _ 0 hk).mpr (by simpa using hi)
    exact h.const_mul _
  have hJ : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  calc _ ≤ ∫ v in Ioo 0 1, 4 * k ^ (1 - 4 * β) * bubbleBound (4 * β) (k * v) := by
        refine integral_mono_of_nonneg ?_ (hi'.mono_set hJ) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mass_pos hv).le _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact weight_diff hX hβ hk hkn hv.1
    _ ≤ ∫ v in Ioi 0, 4 * k ^ (1 - 4 * β) * bubbleBound (4 * β) (k * v) := by
        refine setIntegral_mono_set hi' ?_ (Eventually.of_forall hJ)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (by positivity) (bubbleBound_nonneg (mul_pos hk hv).le)
    _ = _ := by
        rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ hk, mul_zero, smul_eq_mul,
          Real.rpow_sub hk, Real.rpow_one, Real.rpow_neg hk.le]
        field_simp

/-- **Convergence of the bubble weight.** -/
theorem bubble_statement : BubbleStatement := by
  intro β hβ _
  have hk : Tendsto (fun X => √(√(lightest X))) fermionRemoval atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp lightest_atTop)
  have hz := ((tendsto_rpow_neg_atTop (show 0 < 4 * β by linarith)).comp hk).const_mul
    (4 * ∫ t in Ioi 0, bubbleBound (4 * β) t)
  rw [mul_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · refine Eventually.of_forall fun X => integral_nonneg_of_ae ?_
    filter_upwards [QFT.Corner.inside] with v hv
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mass_pos hv).le _)
  · filter_upwards [regulated_eventually] with X hX
    have hn := one_pos.trans_le (one_le_lightest hX)
    refine bubble_le hX hβ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn)) ?_
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hn.le]

end

end QED.FourLoop.DressedLoop

end
