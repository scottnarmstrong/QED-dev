/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowBase

/-!
# Group I(c), decimals: integrability and derivatives under the integral

The integrands of the inner functions are integrable on `(4, ∞)`, and the inner functions can be
differentiated in `K` under the integral. The predicate `Val f v` says that `f` is integrable on
`(4, ∞)` with integral `v`; it is used to add up the terms of the relations.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-! ### Integrals with known values -/

/-- `f` is integrable on `(4, ∞)` and its integral is `v`. -/
def Val (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f (Ioi 4) ∧ ∫ s in Ioi (4 : ℝ), f s = v

theorem Val.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Val f a) (hg : Val g b) :
    Val (fun s => f s + g s) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem Val.sub {f g : ℝ → ℝ} {a b : ℝ} (hf : Val f a) (hg : Val g b) :
    Val (fun s => f s - g s) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem Val.smul {f : ℝ → ℝ} {a : ℝ} (c : ℝ) (hf : Val f a) : Val (fun s => c * f s) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem Val.congr {f g : ℝ → ℝ} {a : ℝ} (hf : Val f a) (h : ∀ s, 4 < s → g s = f s) : Val g a :=
  ⟨hf.1.congr_fun (fun s hs => (h s hs).symm) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi fun s hs => h s hs).trans hf.2⟩

theorem Val.eq {f : ℝ → ℝ} {a b : ℝ} (hf : Val f a) (h : a = b) : Val f b := h ▸ hf

theorem val_of_integrableOn {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 4)) :
    Val f (∫ s in Ioi (4 : ℝ), f s) := ⟨h, rfl⟩

/-- **The total derivative of a certificate that vanishes at both ends has integral zero.** If `d`
is integrable, `g` has the integral `v` and `d - g` is the derivative of such a certificate, then
the integral of `d` is `v`. -/
theorem Val.of_cert {d g c : ℝ → ℝ} {v : ℝ} (hd : IntegrableOn d (Ioi 4)) (hg : Val g v)
    (hc : ∀ s, 4 < s → HasDerivAt c (d s - g s) s) (h4 : ContinuousAt c 4) (h0 : c 4 = 0)
    (hi : Tendsto c atTop (𝓝 0)) : Val d v := by
  refine ⟨hd, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto h4.continuousWithinAt (fun s hs => hc s hs)
    (hd.sub hg.1) hi
  rw [integral_sub hd hg.1, hg.2, h0] at h
  linarith

/-! ### Measurability -/

@[fun_prop]
theorem measurable_rootW : Measurable rootW := by unfold rootW; fun_prop

@[fun_prop]
theorem measurable_sumN (K L : ℝ) : Measurable (sumN K L) := by unfold sumN; fun_prop

@[fun_prop]
theorem measurable_rootR (K L : ℝ) : Measurable (rootR K L) := by unfold rootR; fun_prop

@[fun_prop]
theorem measurable_denQ (K L : ℝ) : Measurable (denQ K L) := by unfold denQ; fun_prop

@[fun_prop]
theorem measurable_logL (K L : ℝ) : Measurable (logL K L) := by unfold logL; fun_prop

/-! ### Two integrable bounds -/

theorem hasDerivAt_ratioW (hs : 4 < s) :
    HasDerivAt (fun s => rootW s / s) (2 / (s * rootW s)) s := by
  have h0 : 0 < s := by linarith
  have hw := rootW_pos hs
  refine ((hasDerivAt_rootW hs).div (hasDerivAt_id s) h0.ne').congr_deriv ?_
  have h2 := rootW_sq hs.le
  simp only [id_eq]
  field_simp
  linear_combination -h2

theorem tendsto_ratioW : Tendsto (fun s => rootW s / s) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => √(1 - 4 * s⁻¹)) atTop (𝓝 √(1 - 4 * 0)) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul 4)).sqrt
  rw [mul_zero, sub_zero, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [rootW, eq_div_iff hs.ne']
  nth_rewrite 2 [← sqrt_sq hs.le]
  rw [← sqrt_mul' _ (sq_nonneg s)]
  congr 1
  field_simp

theorem continuous_rootW : Continuous rootW := by unfold rootW; fun_prop

/-- `∫ 2 / (s w) ds = 1`. -/
theorem val_one : Val (fun s => 2 / (s * rootW s)) 1 := by
  have hc : ContinuousWithinAt (fun s => rootW s / s) (Ici 4) 4 :=
    (continuous_rootW.continuousAt.div continuousAt_id (by norm_num)).continuousWithinAt
  have hp : ∀ s ∈ Ioi (4 : ℝ), 0 ≤ 2 / (s * rootW s) := fun s hs => by
    have := rootW_pos hs
    have : (0 : ℝ) < s := lt_trans (by norm_num) hs
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc (fun s hs => hasDerivAt_ratioW hs) hp
    tendsto_ratioW, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun s hs => hasDerivAt_ratioW hs) hp
    tendsto_ratioW, rootW_four]
  norm_num

/-- A bound by a multiple of `1 / (s w)` gives integrability. -/
theorem integrableOn_div_rootW {g : ℝ → ℝ} (hm : Measurable g) (C : ℝ)
    (h : ∀ s, 4 < s → |g s| ≤ C / s) : IntegrableOn (fun s => g s / rootW s) (Ioi 4) := by
  refine Integrable.mono' (val_one.1.const_mul (C / 2))
    (hm.div measurable_rootW).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hw := rootW_pos hs
  have h0 : (0 : ℝ) < s := lt_trans (by norm_num) hs
  rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos hw]
  calc |g s| / rootW s ≤ C / s / rootW s := div_le_div_of_nonneg_right (h s hs) hw.le
    _ = _ := by field_simp

theorem integrableOn_sqrt : IntegrableOn (fun s : ℝ => √s / s ^ 2) (Ioi 4) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) (by norm_num)).congr_fun
    (fun s hs => ?_) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := lt_trans (by norm_num) hs
  change s ^ (-(3 / 2) : ℝ) = √s / s ^ 2
  rw [sqrt_eq_rpow, ← rpow_natCast s 2, ← rpow_sub h0]
  norm_num

/-! ### The logarithmic integrand -/

theorem inv_sub_inv_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    0 ≤ 1 / rootR K L s - 1 / sumN K L s :=
  sub_nonneg.2 (one_div_le_one_div_of_le (rootR_pos hK hL hs) (rootR_le hK hL hs.le))

theorem sumN_sub_rootR_le (hL : 0 ≤ L) (hs : 0 ≤ s) : sumN K L s - rootR K L s ≤ 2 * L := by
  have := (le_abs_self _).trans (abs_sub_le_rootR (K := K) hL hs)
  unfold sumN
  linarith

theorem inv_sub_inv_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    1 / rootR K L s - 1 / sumN K L s ≤ 2 * L / s ^ 2 := by
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  have hrs := le_rootR hK hL hs.le
  have hns := hrs.trans (rootR_le hK hL hs.le)
  rw [div_sub_div _ _ hr.ne' hn.ne', one_mul, mul_one]
  exact div_le_div₀ (by positivity) (sumN_sub_rootR_le hL hs.le) (by positivity)
    (by rw [sq]; exact mul_le_mul hrs hns hs.le hr.le)

theorem integrableOn_of_sqrt {g : ℝ → ℝ} (hm : Measurable g) (C : ℝ)
    (h : ∀ s, 4 < s → |g s| ≤ C * (√s / s ^ 2)) : IntegrableOn g (Ioi 4) := by
  refine Integrable.mono' (integrableOn_sqrt.const_mul C) (by fun_prop) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => h s hs)

/-! ### The five inner functions -/

theorem one_div_rootR_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : 1 / rootR K L s ≤ 1 / s :=
  one_div_le_one_div_of_le hs (le_rootR hK hL hs.le)

theorem cube_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : s ^ 3 ≤ rootR K L s * denQ K L s := by
  have hr := le_rootR hK hL hs.le
  calc s ^ 3 = s * s ^ 2 := by ring
    _ ≤ _ := mul_le_mul hr ((pow_le_pow_left₀ hs.le hr 2).trans (sq_le_denQ hK hL hs.le))
      (by positivity) (hs.le.trans hr)

theorem val_funE (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => 1 / (rootR K L s * rootW s)) (funE K L) := by
  refine val_of_integrableOn ?_
  refine (integrableOn_div_rootW (g := fun s => 1 / rootR K L s) (by fun_prop) 1
    fun s hs => ?_).congr_fun (fun s _ => by simp only [div_div]) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := by linarith
  rw [abs_of_pos (one_div_pos.2 (rootR_pos hK hL h0))]
  exact one_div_rootR_le hK hL h0

theorem val_funN (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => (sumN K L s / rootR K L s - 1) / rootW s) (funN K L) := by
  refine val_of_integrableOn (integrableOn_div_rootW (by fun_prop) (2 * L) fun s hs => ?_)
  have h0 : (0 : ℝ) < s := by linarith
  have hr := rootR_pos hK hL h0
  have h1 := rootR_le hK hL h0.le
  rw [show sumN K L s / rootR K L s - 1 = (sumN K L s - rootR K L s) / rootR K L s by field_simp,
    abs_of_nonneg (div_nonneg (by linarith) hr.le)]
  exact div_le_div₀ (by positivity) (sumN_sub_rootR_le hL h0.le) h0 (le_rootR hK hL h0.le)

theorem val_funF (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => (sumN K L s - rootR K L s) / rootW s) (funF K L) := by
  refine val_of_integrableOn (integrableOn_div_rootW (by fun_prop) (4 * K * L) fun s hs => ?_)
  have h0 : (0 : ℝ) < s := by linarith
  have hr := rootR_pos hK hL h0
  have h1 := rootR_le hK hL h0.le
  have h2 := le_rootR hK hL h0.le
  have hsq := rootR_sq hK hL h0.le
  rw [abs_of_nonneg (by linarith), le_div_iff₀ h0]
  calc (sumN K L s - rootR K L s) * s
      ≤ (sumN K L s - rootR K L s) * (sumN K L s + rootR K L s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = 4 * K * L := by unfold sumN; linear_combination -hsq

theorem val_funQ (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => s / (rootR K L s * rootW s * denQ K L s)) (funQ K L) := by
  refine val_of_integrableOn ?_
  refine (integrableOn_div_rootW (g := fun s => s / (rootR K L s * denQ K L s)) (by fun_prop) 1
    fun s hs => ?_).congr_fun (fun s _ => by simp only [div_div]; congr 1; ring) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := by linarith
  have h3 := cube_le hK hL h0
  rw [abs_of_nonneg (div_nonneg h0.le ((pow_pos h0 3).le.trans h3)),
    div_le_div_iff₀ ((pow_pos h0 3).trans_le h3) h0]
  nlinarith [pow_pos h0 2]

theorem integrableOn_thirdKind (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => 1 / (rootR K L s * rootW s * denQ K L s)) (Ioi 4) := by
  refine (integrableOn_div_rootW (g := fun s => 1 / (rootR K L s * denQ K L s)) (by fun_prop) 1
    fun s hs => ?_).congr_fun (fun s _ => by simp only [div_div]; congr 1; ring) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := by linarith
  have h3 := cube_le hK hL h0
  rw [abs_of_nonneg (div_nonneg zero_le_one ((pow_pos h0 3).le.trans h3))]
  exact one_div_le_one_div_of_le h0 (le_trans (by nlinarith [pow_pos h0 2]) h3)

theorem sq_le_denQ' (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : s ^ 2 ≤ denQ K L s :=
  (pow_le_pow_left₀ hs.le (le_rootR hK hL hs.le) 2).trans (sq_le_denQ hK hL hs.le)

theorem integrableOn_denQ (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => s / (rootW s * denQ K L s)) (Ioi 4) := by
  refine (integrableOn_div_rootW (g := fun s => s / denQ K L s) (by fun_prop) 1
    fun s hs => ?_).congr_fun (fun s _ => by simp only [div_div]; congr 1; ring) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := by linarith
  have hq := denQ_pos hK hL h0
  rw [abs_of_pos (div_pos h0 hq), div_le_div_iff₀ hq h0]
  linarith [sq_le_denQ' hK hL h0]

theorem integrableOn_denQ' (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => 1 / (rootW s * denQ K L s)) (Ioi 4) := by
  refine (integrableOn_div_rootW (g := fun s => 1 / denQ K L s) (by fun_prop) 1
    fun s hs => ?_).congr_fun (fun s _ => by simp only [div_div]; congr 1; ring) measurableSet_Ioi
  have h0 : (0 : ℝ) < s := by linarith
  have hq := denQ_pos hK hL h0
  rw [abs_of_pos (one_div_pos.2 hq)]
  exact one_div_le_one_div_of_le h0 (le_trans (by nlinarith) (sq_le_denQ' hK hL h0))

theorem val_funA (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => logL K L s * (1 / rootR K L s - 1 / sumN K L s)) (funA K L) := by
  refine val_of_integrableOn (integrableOn_of_sqrt (by fun_prop)
    (2 * (1 + (K + L) / 4) * (2 * L)) fun s hs => ?_)
  have h0 : (0 : ℝ) < s := by linarith
  have h1 := inv_sub_inv_nonneg hK hL h0
  rw [abs_of_nonneg (mul_nonneg (logL_nonneg hK hL hs.le) h1)]
  refine (mul_le_mul (logL_le hK hL hs.le) (inv_sub_inv_le hK hL h0) h1 (by positivity)).trans
    (le_of_eq (by ring))

/-! ### The one-loop function -/

/-- `∫ 2 / (w (s + X)) ds = J(X)`. -/
theorem val_loopJ {X : ℝ} (hX : 0 < X) : Val (fun s => 2 / (rootW s * (s + X))) (loopJ X) := by
  set Y := √(1 + 4 / X) with hY
  have h4 : 0 < 4 / X := by positivity
  have hY1 : 1 < Y := by
    rw [hY, lt_sqrt (by norm_num)]; linarith
  have hY2 : Y ^ 2 = 1 + 4 / X := sq_sqrt (by linarith)
  have hYX : X * Y ^ 2 = X + 4 := by rw [hY2]; field_simp
  let c : ℝ → ℝ := fun s =>
    2 / (X * Y) * log ((Y + rootW s / s) / (Y - rootW s / s))
  have hβ : ∀ s, 4 ≤ s → rootW s / s ≤ 1 := fun s hs =>
    (div_le_one (by linarith)).2 (rootW_le (by linarith))
  have hβ0 : ∀ s, 4 ≤ s → 0 ≤ rootW s / s := fun s hs =>
    div_nonneg (rootW_nonneg s) (by linarith)
  have hd : ∀ s ∈ Ioi (4 : ℝ), HasDerivAt c (2 / (rootW s * (s + X))) s := fun s hs => by
    have hs' : 4 < s := hs
    have h0 : 0 < s := by linarith
    have hw := rootW_pos hs'
    have h1 := hβ s hs'.le
    have h2 := hβ0 s hs'.le
    have hp : 0 < Y + rootW s / s := by linarith
    have hm : 0 < Y - rootW s / s := by linarith
    refine ((hasDerivAt_logRatio (hasDerivAt_const s Y) (hasDerivAt_ratioW hs') hp hm).const_mul
      (2 / (X * Y))).congr_deriv ?_
    have he : (Y + rootW s / s) * (Y - rootW s / s) = 4 * (s + X) / (X * s) := by
      have hw2 := rootW_sq hs'.le
      have : (Y + rootW s / s) * (Y - rootW s / s) = Y ^ 2 - rootW s ^ 2 / s ^ 2 := by
        field_simp; ring
      rw [this, hw2, hY2]
      field_simp
      ring
    rw [he]
    have : 0 < s + X := by linarith
    field_simp
    ring
  have hc : ContinuousWithinAt c (Ici 4) 4 := by
    have h1 : ContinuousAt (fun s => rootW s / s) 4 :=
      continuous_rootW.continuousAt.div continuousAt_id (by norm_num)
    refine ContinuousAt.continuousWithinAt (continuousAt_const.mul
      (((continuousAt_const.add h1).div (continuousAt_const.sub h1) ?_).log ?_))
    · change Y - rootW 4 / 4 ≠ 0
      rw [rootW_four, zero_div, sub_zero]; linarith
    · change (Y + rootW 4 / 4) / (Y - rootW 4 / 4) ≠ 0
      rw [rootW_four, zero_div, sub_zero, add_zero, div_self (by linarith)]; norm_num
  have hp : ∀ s ∈ Ioi (4 : ℝ), 0 ≤ 2 / (rootW s * (s + X)) := fun s hs => by
    have := rootW_pos hs
    have : (0 : ℝ) < s := lt_trans (by norm_num) hs
    positivity
  have hl : Tendsto c atTop (𝓝 (loopJ X)) := by
    have : loopJ X = 2 / (X * Y) * log ((Y + 1) / (Y - 1)) := by
      rw [loopJ, ← hY]; ring
    rw [this]
    refine ((((tendsto_const_nhds.add tendsto_ratioW).div (tendsto_const_nhds.sub
      tendsto_ratioW) (by linarith)).log ?_)).const_mul _
    exact (div_pos (by linarith) (by linarith)).ne'
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl]
  simp [c, rootW_four, show Y ≠ 0 by linarith]

/-! ### Differentiation under the integral -/

/-- Differentiation in `K` under the integral over `s`. -/
theorem hasDerivAt_param {g g' : ℝ → ℝ → ℝ} {b : ℝ → ℝ} (hK : 0 < K)
    (hm : ∀ K, Measurable (g K)) (hm' : Measurable (g' K)) (hi : IntegrableOn (g K) (Ioi 4))
    (hb : IntegrableOn b (Ioi 4))
    (hle : ∀ K' ∈ Ioo 0 (2 * K), ∀ s, 4 < s → |g' K' s| ≤ b s)
    (hd : ∀ K' ∈ Ioo 0 (2 * K), ∀ s, 4 < s → HasDerivAt (fun K => g K s) (g' K' s) K') :
    IntegrableOn (g' K) (Ioi 4) ∧
      HasDerivAt (fun K => ∫ s in Ioi (4 : ℝ), g K s) (∫ s in Ioi (4 : ℝ), g' K s) K := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 (2 * K)) (bound := b)
    (Ioo_mem_nhds hK (by linarith)) (.of_forall fun K => (hm K).aestronglyMeasurable) hi
    hm'.aestronglyMeasurable ?_ hb ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs K' hK' => hle K' hK' s hs)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs K' hK' => hd K' hK' s hs)

end QED.FourLoop.DressedLoop.Num.Flow

end
