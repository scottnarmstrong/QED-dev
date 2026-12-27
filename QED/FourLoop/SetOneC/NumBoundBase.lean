/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundDefs

/-!
# Group I(c), decimals: estimates of the integrands of the inner functions

With `ratio K = √(K + 4) / 2` the root satisfies `n ≤ ratio K * r` and `r ≤ n`. This gives the
estimates of the five integrands. The function `loopJ` is identified with the integral
`∫_{s > 4} 2 / (w (s + X)) ds`, and bounded by `1` and by `6 (1 + log (1 + X)) / (1 + X)`.
At `X = 0` the integral is `1`, while the formula defining `loopJ` returns `0`; hence `0 < X`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L s X : ℝ}

/-! ### The roots -/

/-- The ratio `√(K + 4) / 2` bounding `n / r`. -/
def ratio (K : ℝ) : ℝ := √(K + 4) / 2

theorem ratio_sq (hK : 0 ≤ K) : ratio K ^ 2 = (K + 4) / 4 := by
  rw [ratio, div_pow, sq_sqrt (by linarith)]
  norm_num

theorem ratio_mono {κ : ℝ} (h : K ≤ κ) : ratio K ≤ ratio κ := by
  unfold ratio
  gcongr

theorem one_le_ratio (hK : 0 ≤ K) : 1 ≤ ratio K := by
  have h : ratio 0 = 1 := by
    rw [ratio, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  exact h ▸ ratio_mono hK

theorem ratio_pos (hK : 0 ≤ K) : 0 < ratio K := one_pos.trans_le (one_le_ratio hK)

theorem sumN_ge (hK : 0 ≤ K) : s + L ≤ sumN K L s := by
  unfold sumN
  linarith

theorem sumN_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) : 0 < sumN K L s := by
  unfold sumN
  linarith

theorem rootR_sq (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    rootR K L s ^ 2 = sumN K L s ^ 2 - 4 * K * L := by
  refine sq_sqrt ?_
  have h : (K + L) ^ 2 ≤ sumN K L s ^ 2 := by
    unfold sumN
    gcongr
    linarith
  nlinarith [sq_nonneg (K - L)]

theorem rootR_nonneg (K L s : ℝ) : 0 ≤ rootR K L s := sqrt_nonneg _

/-- **The root is comparable to the sum**: `n ≤ (√(K + 4) / 2) r`. -/
theorem sumN_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    sumN K L s ≤ ratio K * rootR K L s := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (mul_nonneg (ratio_pos hK).le (rootR_nonneg _ _ _)))
  rw [mul_pow, ratio_sq hK, rootR_sq hK hL hs]
  have h1 : (4 + K + L) ^ 2 ≤ sumN K L s ^ 2 := by
    unfold sumN
    gcongr
  have h2 : 4 * L * (K + 4) ≤ sumN K L s ^ 2 := by nlinarith [sq_nonneg (K + 4 - L)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem rootR_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) : 0 < rootR K L s := by
  have h := (sumN_pos hK hL hs).trans_le (sumN_le hK hL hs)
  exact pos_of_mul_pos_right h (ratio_pos hK).le

theorem rootR_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) : rootR K L s ≤ sumN K L s := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (sumN_pos hK hL hs).le)
  rw [rootR_sq hK hL hs]
  linarith [mul_nonneg hK hL]

/-- `1 / r ≤ ratio K / (s + L)`. -/
theorem inv_rootR_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    1 / rootR K L s ≤ ratio K / (s + L) := by
  rw [div_le_div_iff₀ (rootR_pos hK hL hs) (by linarith), one_mul]
  exact (sumN_ge hK).trans (sumN_le hK hL hs)

/-- `n - r = 4 K L / (n + r)`. -/
theorem sumN_sub_rootR (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    sumN K L s - rootR K L s = 4 * K * L / (sumN K L s + rootR K L s) := by
  have h1 := sumN_pos hK hL hs
  have h2 := rootR_pos hK hL hs
  rw [eq_div_iff (by positivity)]
  linear_combination -rootR_sq hK hL hs

theorem sub_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    sumN K L s - rootR K L s ≤ 4 * K * L / (s + L) := by
  rw [sumN_sub_rootR hK hL hs]
  have := sumN_ge (L := L) (s := s) hK
  have := rootR_nonneg K L s
  have := mul_nonneg hK hL
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- `|r - (s + L)| ≤ K (2 + K / 4)`. -/
theorem abs_rootR_sub (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    |rootR K L s ^ 2 - (s + L) ^ 2| ≤ K * (2 + K / 4) * (s + L) ∧
      |rootR K L s - (s + L)| ≤ K * (2 + K / 4) := by
  have hR : 0 < s + L := by linarith
  have h1 : |rootR K L s ^ 2 - (s + L) ^ 2| ≤ K * (2 + K / 4) * (s + L) := by
    have e : rootR K L s ^ 2 - (s + L) ^ 2 = K * (2 * (s - L) + K) := by
      rw [rootR_sq hK hL hs, sumN]
      ring
    have h : |2 * (s - L) + K| ≤ (2 + K / 4) * (s + L) := by
      have : K ≤ K / 4 * (s + L) := by nlinarith
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [e, abs_mul, abs_of_nonneg hK, mul_assoc]
    gcongr
  refine ⟨h1, ?_⟩
  have h2 := rootR_nonneg K L s
  have e : rootR K L s ^ 2 - (s + L) ^ 2 =
      (rootR K L s - (s + L)) * (rootR K L s + (s + L)) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ rootR K L s + (s + L))] at h1
  refine le_of_mul_le_mul_right (le_trans ?_ h1) hR
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem rootR_sq_le_denQ (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    rootR K L s ^ 2 ≤ denQ K L s := by
  have : 0 ≤ s * K * L := by positivity
  unfold denQ
  linarith

theorem denQ_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) : 0 < denQ K L s :=
  (pow_pos (rootR_pos hK hL hs) 2).trans_le (rootR_sq_le_denQ hK hL hs)

theorem inv_denQ_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    1 / denQ K L s ≤ ratio K ^ 2 / (s + L) ^ 2 := by
  have h := inv_rootR_le hK hL hs
  have h1 := rootR_pos hK hL hs
  calc 1 / denQ K L s ≤ 1 / rootR K L s ^ 2 := by
        gcongr
        exact rootR_sq_le_denQ hK hL hs
    _ = (1 / rootR K L s) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (ratio K / (s + L)) ^ 2 := by gcongr
    _ = _ := div_pow _ _ _

theorem rootW_sq (hs : 4 < s) : rootW s ^ 2 = s * (s - 4) :=
  sq_sqrt (mul_nonneg (by linarith) (by linarith))

theorem rootW_pos (hs : 4 < s) : 0 < rootW s :=
  sqrt_pos.2 (mul_pos (by linarith) (by linarith))

theorem rootW_lt (hs : 4 < s) : rootW s < s := by
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [rootW_sq hs]
  nlinarith

/-- `1 ≤ s / w ≤ 1 + 4 / w`. -/
theorem div_rootW (hs : 4 < s) : 1 ≤ s / rootW s ∧ s / rootW s ≤ 1 + 4 / rootW s := by
  have hw := rootW_pos hs
  refine ⟨(one_le_div hw).2 (rootW_lt hs).le, ?_⟩
  have h : s - 4 ≤ rootW s := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ hw.le)
    rw [rootW_sq hs]
    nlinarith
  rw [div_le_iff₀ hw, add_mul, div_mul_cancel₀ _ hw.ne']
  linarith

/-! ### The logarithm -/

theorem velocity_mem (hs : 4 < s) : rootW s / s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (rootW_pos hs) (by linarith), (div_lt_one (by linarith)).2 (rootW_lt hs)⟩

/-- `n² - (w / s)² r² = 4 q / s`. -/
theorem sq_sub_eq (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    (sumN K L s + rootW s / s * rootR K L s) * (sumN K L s - rootW s / s * rootR K L s) =
      4 * denQ K L s / s := by
  have h0 : s ≠ 0 := by linarith
  have e : (sumN K L s + rootW s / s * rootR K L s) * (sumN K L s - rootW s / s * rootR K L s) =
      sumN K L s ^ 2 - rootW s ^ 2 / s ^ 2 * rootR K L s ^ 2 := by ring
  have h : sumN K L s ^ 2 = rootR K L s ^ 2 + 4 * K * L := by rw [rootR_sq hK hL hs]; ring
  rw [e, rootW_sq hs, h, denQ]
  field_simp
  ring

theorem log_args_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 < sumN K L s - rootW s / s * rootR K L s ∧
      sumN K L s - rootW s / s * rootR K L s ≤ sumN K L s + rootW s / s * rootR K L s ∧
      sumN K L s + rootW s / s * rootR K L s ≤ 2 * sumN K L s := by
  obtain ⟨v0, v1⟩ := velocity_mem hs
  have h1 := rootR_pos hK hL hs
  have h2 := rootR_le hK hL hs
  have h3 : rootW s / s * rootR K L s < 1 * rootR K L s := by gcongr
  have h4 : 0 < rootW s / s * rootR K L s := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem logL_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) : 0 ≤ logL K L s := by
  obtain ⟨h1, h2, -⟩ := log_args_pos hK hL hs
  exact log_nonneg ((one_le_div h1).2 h2)

/-- `l ≤ log ((K + 4) s / 4)`. -/
theorem logL_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    logL K L s ≤ log (ratio K ^ 2 * s) := by
  obtain ⟨h1, h2, h3⟩ := log_args_pos hK hL hs
  have hs0 : 0 < s := by linarith
  refine log_le_log (div_pos (h1.trans_le h2) h1) ?_
  rw [div_le_iff₀ h1]
  have hp := h1.trans_le h2
  refine le_of_mul_le_mul_left ?_ hp
  have e := sq_sub_eq hK hL hs
  have hq := rootR_sq_le_denQ hK hL hs
  have hn := sumN_le hK hL hs
  have hn0 := sumN_pos hK hL hs
  have h5 : sumN K L s ^ 2 ≤ ratio K ^ 2 * denQ K L s := by
    calc sumN K L s ^ 2 ≤ (ratio K * rootR K L s) ^ 2 := by gcongr
      _ = ratio K ^ 2 * rootR K L s ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (2 * sumN K L s) * (2 * sumN K L s) := by gcongr
    _ = 4 * sumN K L s ^ 2 := by ring
    _ ≤ 4 * (ratio K ^ 2 * denQ K L s) := by gcongr
    _ = ratio K ^ 2 * s * (4 * denQ K L s / s) := by field_simp
    _ = _ := by rw [← e]; ring

/-! ### The kernel of the one-loop function -/

/-- The derivative of the velocity `√(1 - 4 / s)`. -/
theorem hasDerivAt_velocity (hs : 4 < s) :
    HasDerivAt (fun s : ℝ => √(1 - 4 / s)) (2 / (rootW s * s)) s := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < 1 - 4 / s := by
    rw [sub_pos, div_lt_one hs0]
    exact hs
  have h2 : HasDerivAt (fun s : ℝ => 1 - 4 / s) (4 / s ^ 2) s := by
    have := ((hasDerivAt_inv hs0.ne').const_mul 4).const_sub 1
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · field_simp
    · simp only [div_eq_mul_inv]
  refine (h2.sqrt h1.ne').congr_deriv ?_
  have e : rootW s = s * √(1 - 4 / s) := by
    rw [rootW, show s * (s - 4) = s ^ 2 * (1 - 4 / s) by field_simp, sqrt_mul (sq_nonneg s),
      sqrt_sq hs0.le]
  have h3 : √(1 - 4 / s) ≠ 0 := (sqrt_pos.2 h1).ne'
  rw [e]
  field_simp
  norm_num

theorem velocity_cont : ContinuousWithinAt (fun s : ℝ => √(1 - 4 / s)) (Ici 4) 4 := by
  refine (ContinuousAt.sqrt (continuousAt_const.sub ?_)).continuousWithinAt
  exact continuousAt_const.div continuousAt_id (by norm_num)

theorem velocity_tendsto : Tendsto (fun s : ℝ => √(1 - 4 / s)) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 1 - 4 / s) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  simpa using h.sqrt

theorem kernel_zero_int : IntegrableOn (fun s => 2 / (rootW s * s)) (Ioi 4) :=
  integrableOn_Ioi_deriv_of_nonneg velocity_cont (fun s hs => hasDerivAt_velocity hs)
    (fun s hs => by
      have := rootW_pos hs
      have : (0 : ℝ) < s := lt_trans (by norm_num) hs
      positivity) velocity_tendsto

theorem kernel_zero_eq : ∫ s in Ioi (4 : ℝ), 2 / (rootW s * s) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto velocity_cont (fun s hs => hasDerivAt_velocity hs)
    kernel_zero_int velocity_tendsto]
  norm_num

theorem measurable_rootW : Measurable rootW := by
  unfold rootW
  fun_prop

theorem kernel_int (hX : 0 ≤ X) : IntegrableOn (fun s => 2 / (rootW s * (s + X))) (Ioi 4) := by
  refine kernel_zero_int.mono' ?_ ?_
  · have := measurable_rootW
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have h1 := rootW_pos hs
    have h2 : (0 : ℝ) < s := lt_trans (by norm_num) hs
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    linarith

theorem loopRoot_gt (hX : 0 < X) : 1 < √(1 + 4 / X) :=
  lt_sqrt_of_sq_lt (by rw [one_pow]; linarith [div_pos four_pos hX])

/-- **The one-loop function as an integral over the invariant mass.** -/
theorem loopJ_eq (hX : 0 < X) : loopJ X = ∫ s in Ioi (4 : ℝ), 2 / (rootW s * (s + X)) := by
  set Y := √(1 + 4 / X) with hY
  have hY1 : 1 < Y := loopRoot_gt hX
  have hY2 : Y ^ 2 = 1 + 4 / X := sq_sqrt (by positivity)
  have hd : ∀ s ∈ Ioi (4 : ℝ), HasDerivAt
      (fun s => 2 / (X * Y) * (log (Y + √(1 - 4 / s)) - log (Y - √(1 - 4 / s))))
      (2 / (rootW s * (s + X))) s := by
    intro s hs
    have hs' : 4 < s := hs
    have hs0 : 0 < s := lt_trans (by norm_num) hs'
    have hw := rootW_pos hs'
    have h1 := hasDerivAt_velocity hs'
    have hv0 : 0 ≤ √(1 - 4 / s) := sqrt_nonneg _
    have hv2 : √(1 - 4 / s) ^ 2 = 1 - 4 / s :=
      sq_sqrt (by rw [sub_nonneg, div_le_one hs0]; exact hs'.le)
    have hv1 : √(1 - 4 / s) < 1 := by
      have : 0 < 4 / s := by positivity
      nlinarith
    set v := √(1 - 4 / s)
    have p1 : 0 < Y + v := by linarith
    have p2 : 0 < Y - v := by linarith
    refine (((h1.const_add Y).log p1.ne').sub ((h1.const_sub Y).log p2.ne') |>.const_mul
      (2 / (X * Y))).congr_deriv ?_
    have e : (Y + v) * (Y - v) = 4 * (s + X) / (s * X) := by
      rw [show (Y + v) * (Y - v) = Y ^ 2 - v ^ 2 by ring, hY2, hv2]
      field_simp
      ring
    have e2 : 2 / (rootW s * s) / (Y + v) - -(2 / (rootW s * s)) / (Y - v) =
        2 / (rootW s * s) * (2 * Y) / ((Y + v) * (Y - v)) := by
      field_simp
      ring
    rw [e2, e]
    field_simp
    norm_num
  have hc : ContinuousWithinAt
      (fun s => 2 / (X * Y) * (log (Y + √(1 - 4 / s)) - log (Y - √(1 - 4 / s)))) (Ici 4) 4 := by
    have z : √(1 - 4 / (4 : ℝ)) = 0 := by norm_num
    refine continuousWithinAt_const.mul (((continuousWithinAt_const.add velocity_cont).log ?_).sub
      ((continuousWithinAt_const.sub velocity_cont).log ?_))
    · simp only [Pi.add_apply, z]; linarith
    · simp only [Pi.sub_apply, z]; linarith
  have ht : Tendsto (fun s => 2 / (X * Y) * (log (Y + √(1 - 4 / s)) - log (Y - √(1 - 4 / s))))
      atTop (𝓝 (2 / (X * Y) * (log (Y + 1) - log (Y - 1)))) :=
    (((velocity_tendsto.const_add Y).log (by linarith)).sub
      ((velocity_tendsto.const_sub Y).log (by linarith))).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd (kernel_int hX.le) ht, loopJ, ← hY,
    log_div (by linarith) (by linarith)]
  norm_num
  ring

theorem loopJ_le_one (hX : 0 < X) : loopJ X ≤ 1 := by
  rw [loopJ_eq hX, ← kernel_zero_eq]
  refine setIntegral_mono_on (kernel_int hX.le) kernel_zero_int measurableSet_Ioi fun s hs => ?_
  have h1 := rootW_pos hs
  have h2 : (0 : ℝ) < s := lt_trans (by norm_num) hs
  gcongr
  linarith

/-- `4 / (X + 4) ≤ J(X)`. -/
theorem loopJ_ge (hX : 0 < X) : 4 / (X + 4) ≤ loopJ X := by
  rw [loopJ_eq hX, ← mul_one (4 / (X + 4)), ← kernel_zero_eq, ← integral_const_mul]
  refine setIntegral_mono_on (kernel_zero_int.const_mul _) (kernel_int hX.le) measurableSet_Ioi
    fun s hs => ?_
  have h1 := rootW_pos hs
  have hs' : (4 : ℝ) < s := hs
  have h2 : (0 : ℝ) < s := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 4 * (s + X) ≤ (X + 4) * s := by nlinarith
  calc 4 * 2 * (rootW s * (s + X)) = 2 * rootW s * (4 * (s + X)) := by ring
    _ ≤ 2 * rootW s * ((X + 4) * s) := by gcongr
    _ = _ := by ring

theorem loopJ_pos (hX : 0 < X) : 0 < loopJ X :=
  (by positivity : 0 < 4 / (X + 4)).trans_le (loopJ_ge hX)

/-- **The one-loop function decays like `log X / X`.** -/
theorem loopJ_le (hX : 0 < X) : loopJ X ≤ 6 * (1 + log (1 + X)) / (1 + X) := by
  have hl : 0 ≤ log (1 + X) := log_nonneg (by linarith)
  rcases le_or_gt X 1 with h | h
  · refine (loopJ_le_one hX).trans ?_
    rw [one_le_div (by linarith)]
    linarith
  · have hY1 := loopRoot_gt hX
    have hY2 : √(1 + 4 / X) ^ 2 = 1 + 4 / X := sq_sqrt (by positivity)
    have h4 : 4 / X < 4 := by rw [div_lt_iff₀ hX]; linarith
    rw [loopJ]
    set Y := √(1 + 4 / X)
    have hY3 : Y < 3 := by nlinarith
    have h5 : (Y + 1) / (Y - 1) ≤ 4 * (1 + X) := by
      rw [div_le_iff₀ (by linarith)]
      have e : (Y - 1) * (Y + 1) * X = 4 := by
        rw [show (Y - 1) * (Y + 1) = Y ^ 2 - 1 by ring, hY2]
        field_simp
        ring
      have h6 : 1 ≤ (Y - 1) * X := by nlinarith
      nlinarith
    have h7 : log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      have := log_two_lt_d9
      norm_num
      linarith
    have h8 : log ((Y + 1) / (Y - 1)) ≤ 1.4 + log (1 + X) := by
      refine (log_le_log (div_pos (by linarith) (by linarith)) h5).trans ?_
      rw [log_mul (by norm_num) (by linarith)]
      linarith
    have h9 : 0 ≤ log ((Y + 1) / (Y - 1)) :=
      log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    calc 2 * log ((Y + 1) / (Y - 1)) / (X * Y) ≤ 2 * (1.4 + log (1 + X)) / (X * 1) := by gcongr
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hl hX.le, mul_nonneg hl (by linarith : 0 ≤ X - 1)]

theorem continuousOn_loopJ : ContinuousOn loopJ (Ioi 0) := by
  have h1 : ContinuousOn (fun X : ℝ => √(1 + 4 / X)) (Ioi 0) :=
    (continuousOn_const.add (continuousOn_const.div continuousOn_id fun X hX =>
      (ne_of_gt hX))).sqrt
  have h2 : ∀ X ∈ Ioi (0 : ℝ), √(1 + 4 / X) - 1 ≠ 0 := fun X hX =>
    (sub_pos.2 (loopRoot_gt hX)).ne'
  have h3 : ∀ X ∈ Ioi (0 : ℝ), √(1 + 4 / X) + 1 ≠ 0 := fun X hX => by positivity
  refine (continuousOn_const.mul (((h1.add continuousOn_const).div
    (h1.sub continuousOn_const) h2).log fun X hX => div_ne_zero (h3 X hX) (h2 X hX))).div
    (continuousOn_id.mul h1) fun X hX => ?_
  have := loopRoot_gt hX
  exact mul_ne_zero (ne_of_gt hX) (by linarith)

/-! ### Powers of `s + L` -/

theorem hasDerivAt_neg_inv_sq (hR : 0 < s + L) :
    HasDerivAt (fun s : ℝ => -(1 / (2 * (s + L) ^ 2))) (1 / (s + L) ^ 3) s := by
  have h := (((hasDerivAt_id s).add_const L).pow 2).const_mul 2
  simp only [id_eq] at h
  refine ((h.inv (mul_pos two_pos (pow_pos hR 2)).ne').neg.congr_of_eventuallyEq
    (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
  field_simp
  norm_num
  try ring

theorem sq_tendsto (L : ℝ) : Tendsto (fun s : ℝ => (s + L) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ L tendsto_id)

theorem cube_facts (hL : 0 ≤ L) : IntegrableOn (fun s : ℝ => 1 / (s + L) ^ 3) (Ioi 4) ∧
    ∫ s in Ioi (4 : ℝ), 1 / (s + L) ^ 3 = 1 / (2 * (4 + L) ^ 2) := by
  have hd : ∀ s ∈ Ici (4 : ℝ), HasDerivAt (fun s : ℝ => -(1 / (2 * (s + L) ^ 2)))
      (1 / (s + L) ^ 3) s := fun s hs => hasDerivAt_neg_inv_sq (by
        have : (4 : ℝ) ≤ s := hs
        linarith)
  have ht : Tendsto (fun s : ℝ => -(1 / (2 * (s + L) ^ 2))) atTop (𝓝 (-0)) :=
    (tendsto_const_nhds.div_atTop ((sq_tendsto L).const_mul_atTop two_pos)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun s hs => by
    have : (4 : ℝ) < s := hs
    have : 0 < s + L := by linarith
    positivity) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  ring

/-- The integral of `(b + log (s + L)) / (s + L)³`. -/
theorem log_cube_facts (hL : 0 ≤ L) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun s : ℝ => (b + log (s + L)) / (s + L) ^ 3) (Ioi 4) ∧
    ∫ s in Ioi (4 : ℝ), (b + log (s + L)) / (s + L) ^ 3 =
      (b + log (4 + L) + 1 / 2) / (2 * (4 + L) ^ 2) := by
  have hd : ∀ s ∈ Ici (4 : ℝ), HasDerivAt
      (fun s : ℝ => -((b + log (s + L) + 1 / 2) / (2 * (s + L) ^ 2)))
      ((b + log (s + L)) / (s + L) ^ 3) s := by
    intro s hs
    have h4 : (4 : ℝ) ≤ s := hs
    have hR : 0 < s + L := by linarith
    have h1 : HasDerivAt (fun s : ℝ => s + L) 1 s := (hasDerivAt_id s).add_const L
    refine ((((h1.log hR.ne').const_add b).add_const (1 / 2)).div ((h1.pow 2).const_mul 2)
      (mul_pos two_pos (pow_pos hR 2)).ne').neg.congr_deriv ?_
    field_simp
    norm_num
    try ring
  have ht : Tendsto (fun s : ℝ => -((b + log (s + L) + 1 / 2) / (2 * (s + L) ^ 2))) atTop
      (𝓝 (-0)) := by
    have h1 : Tendsto (fun x : ℝ => (b + log x + 1 / 2) / (2 * x ^ 2)) atTop (𝓝 0) := by
      have a1 : Tendsto (fun x : ℝ => log x / x ^ 2) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
      have a2 : Tendsto (fun x : ℝ => (b + 1 / 2) / x ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have a3 := (a1.add a2).div_const 2
      simp only [add_zero, zero_div] at a3
      refine a3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
      ring
    exact (h1.comp (tendsto_atTop_add_const_right _ L tendsto_id)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun s hs => by
    have : (4 : ℝ) < s := hs
    have : 0 < s + L := by linarith
    have : 0 ≤ log (s + L) := log_nonneg (by linarith)
    positivity) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  ring

end

end QED.FourLoop.DressedLoop.Num.Bound

end
