/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowInt

/-!
# Group I(c), decimals: the derivatives in `K` as integrals, and limits for large `s`

The five inner functions are differentiated in `K` under the integral over `s`. The second part
collects the limits for `s → ∞` that are used for the boundary terms.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-! ### Derivatives under the integral -/

theorem hasDerivAt_param_div {g g' : ℝ → ℝ → ℝ} (C : ℝ) (hK : 0 < K)
    (hm : ∀ K, Measurable (g K)) (hm' : Measurable (g' K))
    (hi : IntegrableOn (fun s => g K s / rootW s) (Ioi 4))
    (hle : ∀ K' ∈ Ioo 0 (2 * K), ∀ s, 4 < s → |g' K' s| ≤ C / s)
    (hd : ∀ K' ∈ Ioo 0 (2 * K), ∀ s, 4 < s → HasDerivAt (fun K => g K s) (g' K' s) K') :
    IntegrableOn (fun s => g' K s / rootW s) (Ioi 4) ∧
      HasDerivAt (fun K => ∫ s in Ioi (4 : ℝ), g K s / rootW s)
        (∫ s in Ioi (4 : ℝ), g' K s / rootW s) K := by
  refine hasDerivAt_param (g := fun K s => g K s / rootW s) (g' := fun K s => g' K s / rootW s)
    (b := fun s => C / 2 * (2 / (s * rootW s))) hK (fun K => (hm K).div measurable_rootW)
    (hm'.div measurable_rootW) hi (val_one.1.const_mul _) (fun K' hK' s hs => ?_)
    fun K' hK' s hs => (hd K' hK' s hs).div_const _
  have hw := rootW_pos hs
  have h0 : (0 : ℝ) < s := by linarith
  rw [abs_div, abs_of_pos hw]
  calc |g' K' s| / rootW s ≤ C / s / rootW s :=
        div_le_div_of_nonneg_right (hle K' hK' s hs) hw.le
    _ = _ := by field_simp

theorem hasDerivAt_funE_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => -((s + K - L) / rootR K L s ^ 3) / rootW s) (Ioi 4) ∧
      HasDerivAt (fun K => funE K L)
        (∫ s in Ioi (4 : ℝ), -((s + K - L) / rootR K L s ^ 3) / rootW s) K := by
  have h := hasDerivAt_param_div (g := fun K s => 1 / rootR K L s)
    (g' := fun K s => -((s + K - L) / rootR K L s ^ 3)) 1 hK (fun K => by fun_prop) (by fun_prop)
    ((val_funE hK.le hL.le).1.congr_fun (fun s _ => by simp only [div_div]) measurableSet_Ioi)
    (fun K' hK' s hs => ?_) fun K' hK' s hs => ?_
  · simpa only [funE, div_div] using h
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have h1 := abs_sub_le_rootR (K := K') hL.le h0.le
    have h2 := le_rootR hK'.1.le hL.le h0.le
    rw [abs_neg, abs_div, abs_of_pos (pow_pos hr 3), div_le_div_iff₀ (pow_pos hr 3) h0]
    calc |s + K' - L| * s ≤ rootR K' L s * rootR K' L s := mul_le_mul h1 h2 h0.le hr.le
      _ ≤ 1 * rootR K' L s ^ 3 := by nlinarith [pow_pos hr 2]
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    refine ((hasDerivAt_const K' (1 : ℝ)).div (hasDerivAt_rootR_left hK'.1.le hL.le h0)
      hr.ne').congr_deriv ?_
    field_simp
    ring

theorem hasDerivAt_funN_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => 2 * L * (s + L - K) / rootR K L s ^ 3 / rootW s) (Ioi 4) ∧
      HasDerivAt (fun K => funN K L)
        (∫ s in Ioi (4 : ℝ), 2 * L * (s + L - K) / rootR K L s ^ 3 / rootW s) K := by
  refine hasDerivAt_param_div (g := fun K s => sumN K L s / rootR K L s - 1)
    (g' := fun K s => 2 * L * (s + L - K) / rootR K L s ^ 3) (2 * L) hK (fun K => by fun_prop)
    (by fun_prop) (val_funN hK.le hL.le).1 (fun K' hK' s hs => ?_) fun K' hK' s hs => ?_
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have h1 := abs_sub_le_rootR' (L := L) hK'.1.le h0.le
    have h2 := le_rootR hK'.1.le hL.le h0.le
    rw [abs_div, abs_of_pos (pow_pos hr 3), abs_mul, abs_of_pos (by linarith : 0 < 2 * L),
      div_le_div_iff₀ (pow_pos hr 3) h0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc |s + L - K'| * s ≤ rootR K' L s * rootR K' L s := mul_le_mul h1 h2 h0.le hr.le
      _ ≤ rootR K' L s ^ 3 := by nlinarith [pow_pos hr 2]
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    refine (((hasDerivAt_sumN_left K' L s).div (hasDerivAt_rootR_left hK'.1.le hL.le h0)
      hr.ne').sub_const 1).congr_deriv ?_
    have hr2 := rootR_sq hK'.1.le hL.le h0.le
    have hn : sumN K' L s = s + K' + L := rfl
    rw [hn]
    field_simp
    linear_combination hr2

theorem hasDerivAt_funQ_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => -(s * ((s + K - L) * denQ K L s +
        (2 * (s + K - L) + s * L) * rootR K L s ^ 2) / (rootR K L s ^ 3 * denQ K L s ^ 2)) /
          rootW s) (Ioi 4) ∧
      HasDerivAt (fun K => funQ K L)
        (∫ s in Ioi (4 : ℝ), -(s * ((s + K - L) * denQ K L s +
        (2 * (s + K - L) + s * L) * rootR K L s ^ 2) / (rootR K L s ^ 3 * denQ K L s ^ 2)) /
          rootW s) K := by
  have h := hasDerivAt_param_div (g := fun K s => s / (rootR K L s * denQ K L s))
    (g' := fun K s => -(s * ((s + K - L) * denQ K L s +
        (2 * (s + K - L) + s * L) * rootR K L s ^ 2) / (rootR K L s ^ 3 * denQ K L s ^ 2)))
    (3 + L) hK (fun K => by fun_prop) (by fun_prop)
    ((val_funQ hK.le hL.le).1.congr_fun
      (fun s _ => by simp only [div_div]; congr 1; ring) measurableSet_Ioi)
    (fun K' hK' s hs => ?_) fun K' hK' s hs => ?_
  · refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [div_div] at h2 ⊢
    refine h2.congr_of_eventuallyEq (.of_forall fun K => ?_)
    simp only [funQ, mul_right_comm]
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have hq := denQ_pos hK'.1.le hL.le h0
    have h1 := abs_sub_le_rootR (K := K') hL.le h0.le
    have h2 := le_rootR hK'.1.le hL.le h0.le
    have h3 := sq_le_denQ hK'.1.le hL.le h0.le
    set r := rootR K' L s
    set q := denQ K' L s
    have h5 : |(s + K' - L) * q + (2 * (s + K' - L) + s * L) * r ^ 2| ≤ (3 + L) * (r * q) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (pow_pos hr 2)]
      have h6 : |2 * (s + K' - L) + s * L| ≤ (2 + L) * r := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (mul_pos h0 hL), abs_two]
        nlinarith
      calc _ ≤ r * q + (2 + L) * r * q := add_le_add (mul_le_mul_of_nonneg_right h1 hq.le)
            (mul_le_mul h6 h3 (by positivity) (by positivity))
        _ = _ := by ring
    have h7 : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0.le h2 2
    rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < r ^ 3 * q ^ 2), abs_mul, abs_of_pos h0,
      div_le_div_iff₀ (by positivity) h0]
    calc _ ≤ s * ((3 + L) * (r * q)) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 h0.le) h0.le
      _ = (3 + L) * (r * q) * s ^ 2 := by ring
      _ ≤ (3 + L) * (r * q) * (r ^ 2 * q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 1 ≤ q := by nlinarith
          nlinarith [pow_pos hr 2]
      _ = _ := by ring
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have hq := denQ_pos hK'.1.le hL.le h0
    refine ((hasDerivAt_const K' s).div ((hasDerivAt_rootR_left hK'.1.le hL.le h0).mul
      (hasDerivAt_denQ_left hK'.1.le hL.le h0)) (mul_pos hr hq).ne').congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring

theorem hasDerivAt_funA_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => -(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s) *
        (1 / rootR K L s - 1 / sumN K L s) +
        logL K L s * (1 / sumN K L s ^ 2 - (s + K - L) / rootR K L s ^ 3)) (Ioi 4) ∧
      HasDerivAt (fun K => funA K L)
        (∫ s in Ioi (4 : ℝ), (-(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s) *
        (1 / rootR K L s - 1 / sumN K L s) +
        logL K L s * (1 / sumN K L s ^ 2 - (s + K - L) / rootR K L s ^ 3))) K := by
  refine hasDerivAt_param (g := fun K s => logL K L s * (1 / rootR K L s - 1 / sumN K L s))
    (g' := fun K s => -(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s) *
        (1 / rootR K L s - 1 / sumN K L s) +
        logL K L s * (1 / sumN K L s ^ 2 - (s + K - L) / rootR K L s ^ 3))
    (b := fun s => (L + 4 * (1 + (2 * K + L) / 4)) * (√s / s ^ 2)) hK (fun K => by fun_prop)
    (by fun_prop) (val_funA hK.le hL.le).1 (integrableOn_sqrt.const_mul _)
    (fun K' hK' s hs => ?_) fun K' hK' s hs => ?_
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have hq := denQ_pos hK'.1.le hL.le h0
    have hn := sumN_pos hK'.1.le hL.le h0
    have hw := rootW_pos hs
    have h1 := abs_sub_le_rootR (K := K') hL.le h0.le
    have h1' := abs_sub_le_rootR' (L := L) hK'.1.le h0.le
    have h2 := le_rootR hK'.1.le hL.le h0.le
    have h3 := sq_le_denQ' hK'.1.le hL.le h0
    have h4 := h2.trans (rootR_le hK'.1.le hL.le h0.le)
    have hsq : 1 ≤ √s := by rw [one_le_sqrt]; linarith
    have hl := logL_nonneg hK'.1.le hL.le hs.le
    have a1 : |-(L * rootW s * (s + L - K')) / (denQ K' L s * rootR K' L s)| ≤ L / s := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hL hw), abs_of_pos (mul_pos hq hr),
        div_le_div_iff₀ (mul_pos hq hr) h0]
      calc L * rootW s * |s + L - K'| * s ≤ L * s * rootR K' L s * s := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ h1' (abs_nonneg _) (by positivity))
              h0.le
            exact mul_le_mul_of_nonneg_left (rootW_le h0.le) hL.le
        _ = L * (s ^ 2 * rootR K' L s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hr.le) hL.le
    have a2 : |1 / rootR K' L s - 1 / sumN K' L s| ≤ 1 / s := by
      rw [abs_of_nonneg (inv_sub_inv_nonneg hK'.1.le hL.le h0)]
      have : 0 < 1 / sumN K' L s := by positivity
      linarith [one_div_rootR_le hK'.1.le hL.le h0]
    have a3 : |1 / sumN K' L s ^ 2 - (s + K' - L) / rootR K' L s ^ 3| ≤ 2 / s ^ 2 := by
      refine (abs_sub _ _).trans ?_
      have b1 : |1 / sumN K' L s ^ 2| ≤ 1 / s ^ 2 := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le h4 2)
      have b2 : |(s + K' - L) / rootR K' L s ^ 3| ≤ 1 / s ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hr 3), div_le_div_iff₀ (pow_pos hr 3) (by positivity)]
        calc |s + K' - L| * s ^ 2 ≤ rootR K' L s * rootR K' L s ^ 2 :=
              mul_le_mul h1 (pow_le_pow_left₀ h0.le h2 2) (by positivity) hr.le
          _ = _ := by ring
      calc _ ≤ 1 / s ^ 2 + 1 / s ^ 2 := add_le_add b1 b2
        _ = _ := by ring
    have a4 : logL K' L s ≤ 2 * (1 + (2 * K + L) / 4) * √s := by
      refine (logL_le hK'.1.le hL.le hs.le).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg s))
      linarith [hK'.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl]
    calc _ ≤ L / s * (1 / s) + 2 * (1 + (2 * K + L) / 4) * √s * (2 / s ^ 2) :=
          add_le_add (mul_le_mul a1 a2 (abs_nonneg _) (by positivity))
            (mul_le_mul a4 a3 (abs_nonneg _) (by positivity))
      _ = L * (1 / s ^ 2) + 4 * (1 + (2 * K + L) / 4) * (√s / s ^ 2) := by ring
      _ ≤ L * (√s / s ^ 2) + 4 * (1 + (2 * K + L) / 4) * (√s / s ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hL.le) le_rfl
          exact div_le_div_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have hn := sumN_pos hK'.1.le hL.le h0
    refine ((hasDerivAt_logL_left hK'.1.le hL.le hs).mul
      (((hasDerivAt_const K' (1 : ℝ)).div (hasDerivAt_rootR_left hK'.1.le hL.le h0) hr.ne').sub
        ((hasDerivAt_const K' (1 : ℝ)).div (hasDerivAt_sumN_left K' L s) hn.ne'))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.div_apply]
    congr 2
    field_simp
    ring

/-- **The derivative of `F`**: `∂F/∂K = 2 L E - N`. -/
theorem hasDerivAt_funF (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K => funF K L) (2 * L * funE K L - funN K L) K := by
  have h := hasDerivAt_param_div (g := fun K s => sumN K L s - rootR K L s)
    (g' := fun K s => 1 - (s + K - L) / rootR K L s) (2 * L) hK (fun K => by fun_prop)
    (by fun_prop) (val_funF hK.le hL.le).1 (fun K' hK' s hs => ?_) fun K' hK' s hs => ?_
  · refine h.2.congr_deriv (Val.congr (((val_funE hK.le hL.le).smul (2 * L)).sub
      (val_funN hK.le hL.le)) fun s hs => ?_).2
    have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK.le hL.le h0
    have hw := rootW_pos hs
    unfold sumN
    field_simp
    ring
  · have h0 : (0 : ℝ) < s := by linarith
    have hr := rootR_pos hK'.1.le hL.le h0
    have h1 := (le_abs_self _).trans (abs_sub_le_rootR (K := K') hL.le h0.le)
    have h2 := rootR_le hK'.1.le hL.le h0.le
    rw [show 1 - (s + K' - L) / rootR K' L s = (rootR K' L s - (s + K' - L)) / rootR K' L s by
      field_simp, abs_of_nonneg (div_nonneg (by linarith) hr.le)]
    refine div_le_div₀ (by positivity) ?_ h0 (le_rootR hK'.1.le hL.le h0.le)
    unfold sumN at h2
    linarith
  · exact (hasDerivAt_sumN_left K' L s).sub
      (hasDerivAt_rootR_left hK'.1.le hL.le (by linarith : (0 : ℝ) < s))

/-! ### Limits for large `s` -/

theorem tendsto_rootR_sub (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Tendsto (fun s => rootR K L s - s) atTop (𝓝 (K + L)) := by
  have hi : Tendsto (fun s : ℝ => (4 * K * L) * s⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (4 * K * L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun s => K + L - (4 * K * L) * s⁻¹)
    (h := fun _ => K + L) (by simpa using tendsto_const_nhds.sub hi) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
    have hr := rootR_pos hK hL h0
    have h1 := rootR_le hK hL h0.le
    have h2 := le_rootR hK hL h0.le
    have hsq := rootR_sq hK hL h0.le
    have h3 : (sumN K L s - rootR K L s) * s ≤ 4 * K * L := by
      calc _ ≤ (sumN K L s - rootR K L s) * (sumN K L s + rootR K L s) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by unfold sumN; linear_combination -hsq
    have h4 := (le_div_iff₀ h0).2 h3
    rw [div_eq_mul_inv] at h4
    unfold sumN at h4
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
    have := rootR_le hK hL h0.le
    unfold sumN at this
    linarith

theorem tendsto_ratioR (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Tendsto (fun s => s / rootR K L s) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (1 + (rootR K L s - s) * s⁻¹)⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_rootR_sub hK hL).mul tendsto_inv_atTop_zero).const_add 1
    simpa using this.inv₀ (by simp)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  rw [show 1 + (rootR K L s - s) * s⁻¹ = rootR K L s / s by field_simp; ring, inv_div]

theorem tendsto_ratioQ (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Tendsto (fun s => s ^ 2 / denQ K L s) atTop (𝓝 1) := by
  have h1 := ((tendsto_ratioR hK hL).inv₀ one_ne_zero).pow 2
  have h : Tendsto (fun s : ℝ => (((s / rootR K L s)⁻¹) ^ 2 + K * L * s⁻¹)⁻¹) atTop (𝓝 1) := by
    have := h1.add (tendsto_inv_atTop_zero.const_mul (K * L))
    simpa using this.inv₀ (by simp)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  have hr := rootR_pos hK hL h0
  have hq := denQ_pos hK hL h0
  unfold denQ at hq ⊢
  field_simp

theorem tendsto_logL_div (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Tendsto (fun s => logL K L s / s) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 2 * (1 + (K + L) / 4) * (√s)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul
      (2 * (1 + (K + L) / 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
    exact div_nonneg (logL_nonneg hK hL hs) (by linarith)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
    have h0 : 0 < s := by linarith
    have hq : 0 < √s := sqrt_pos.2 h0
    rw [div_le_iff₀ h0]
    refine (logL_le hK hL hs).trans (le_of_eq ?_)
    have : s = √s * √s := (mul_self_sqrt h0.le).symm
    nth_rewrite 3 [this]
    field_simp

/-! ### Continuity at the threshold -/

theorem continuous_rootR (K L : ℝ) : Continuous (rootR K L) := by unfold rootR sumN; fun_prop

theorem continuous_sumN (K L : ℝ) : Continuous (sumN K L) := by unfold sumN; fun_prop

theorem continuous_denQ (K L : ℝ) : Continuous (denQ K L) := by
  have := continuous_rootR K L
  unfold denQ; fun_prop

theorem continuousAt_logL_four (hK : 0 ≤ K) (hL : 0 ≤ L) : ContinuousAt (logL K L) 4 := by
  have h1 : ContinuousAt (fun s => rootW s / s * rootR K L s) 4 :=
    (continuous_rootW.continuousAt.div continuousAt_id (by norm_num)).mul
      (continuous_rootR K L).continuousAt
  have hn := (continuous_sumN K L).continuousAt (x := 4)
  have hm := arg_sub_pos hK hL (le_refl (4 : ℝ))
  exact ((hn.add h1).div (hn.sub h1) hm.ne').log
    (div_pos (arg_add_pos hK hL (by norm_num)) hm).ne'

end QED.FourLoop.DressedLoop.Num.Flow

end
