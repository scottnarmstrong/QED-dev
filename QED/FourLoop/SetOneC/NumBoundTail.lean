/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumBoundInner

/-!
# Group I(c), decimals: the function `Q` at large `L`

`funQ_sub`: for `K, L > 0`, `|Q L² - J(K) / 2| ≤ tailConst K * J(L)`, with an explicit constant.
The leading term is `∫_{s > 0} L² / ((s + L) ((s + L)² + s K L)) ds = J(K) / 2` (`lead_eq`), which
has an elementary primitive in `t = s / L`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L s t κ : ℝ}

/-! ### The primitive of the leading term -/

/-- The quadratic `(1 + t)² + K t`. -/
def quad (K t : ℝ) : ℝ := (1 + t) ^ 2 + K * t

/-- The primitive of `1 / ((1 + t) ((1 + t)² + K t))` that vanishes at infinity;
`d = K √(1 + 4 / K) / 2`. -/
def leadPrim (K t : ℝ) : ℝ :=
  1 / (2 * K) * log (1 + K * (t / (1 + t) ^ 2)) +
    1 / (2 * K * √(1 + 4 / K)) *
      log (1 - K * √(1 + 4 / K) / (t + 1 + K / 2 + K * √(1 + 4 / K) / 2))

theorem quad_pos (hK : 0 < K) (ht : 0 ≤ t) : 0 < quad K t := by
  unfold quad
  positivity

theorem root_facts (hK : 0 < K) : 0 < K * √(1 + 4 / K) ∧
    (K * √(1 + 4 / K)) ^ 2 = K ^ 2 + 4 * K ∧ K * √(1 + 4 / K) < K + 2 := by
  have h1 : (K * √(1 + 4 / K)) ^ 2 = K ^ 2 + 4 * K := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
  have h2 : 0 < K * √(1 + 4 / K) := mul_pos hK (sqrt_pos.2 (by positivity))
  exact ⟨h2, h1, by nlinarith⟩

theorem hasDerivAt_leadPrim (hK : 0 < K) (ht : 0 ≤ t) :
    HasDerivAt (leadPrim K) (1 / ((1 + t) * quad K t)) t := by
  obtain ⟨d0, d2, d1⟩ := root_facts hK
  have hD := quad_pos hK ht
  have hY : 0 < √(1 + 4 / K) := sqrt_pos.2 (by positivity)
  have e : leadPrim K = fun t => 1 / (2 * K) * log (1 + K * (t / (1 + t) ^ 2)) +
    1 / (2 * (K * √(1 + 4 / K))) *
      log (1 - K * √(1 + 4 / K) / (t + 1 + K / 2 + K * √(1 + 4 / K) / 2)) := by
    funext t
    rw [leadPrim, mul_assoc 2 K]
  rw [e]
  generalize K * √(1 + 4 / K) = d at d0 d2 d1
  have hb : 0 < t + 1 + K / 2 + d / 2 := by positivity
  have hb' : 0 < t + 1 + K / 2 - d / 2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := (((hasDerivAt_id t).div (h1.pow 2) (pow_pos (by linarith) 2).ne').const_mul
    K).const_add 1
  have h3 : HasDerivAt (fun t : ℝ => t + 1 + K / 2 + d / 2) 1 t :=
    (((hasDerivAt_id t).add_const 1).add_const _).add_const _
  have h4 := ((hasDerivAt_const t d).div h3 hb.ne').const_sub 1
  have p1 : 1 + K * (t / (1 + t) ^ 2) = quad K t / (1 + t) ^ 2 := by
    unfold quad
    field_simp
  have p2 : 1 - d / (t + 1 + K / 2 + d / 2) =
      (t + 1 + K / 2 - d / 2) / (t + 1 + K / 2 + d / 2) := by
    field_simp
    ring
  have p3 : (t + 1 + K / 2 + d / 2) * (t + 1 + K / 2 - d / 2) = quad K t := by
    unfold quad
    linear_combination -d2 / 4
  have q1 : 1 + K * (t / (1 + t) ^ 2) ≠ 0 := by rw [p1]; positivity
  have q2 : 1 - d / (t + 1 + K / 2 + d / 2) ≠ 0 := by rw [p2]; positivity
  refine (((h2.log q1).const_mul (1 / (2 * K))).add
    ((h4.log q2).const_mul (1 / (2 * d)))).congr_deriv ?_
  simp only [id_eq, Pi.div_apply, Pi.pow_apply]
  rw [p1, p2]
  have r1 : 1 / (2 * d) * (-((0 * (t + 1 + K / 2 + d / 2) - d * 1) /
      (t + 1 + K / 2 + d / 2) ^ 2) / ((t + 1 + K / 2 - d / 2) / (t + 1 + K / 2 + d / 2))) =
      1 / (2 * quad K t) := by
    rw [← p3]
    field_simp
    ring
  rw [r1]
  field_simp
  push_cast
  ring

theorem leadPrim_tendsto (K : ℝ) : Tendsto (leadPrim K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t / (1 + t) ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_gt_atTop 0] with t ht
      positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith
  have h2 : Tendsto (fun t : ℝ => K * √(1 + 4 / K) /
      (t + 1 + K / 2 + K * √(1 + 4 / K) / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)))
  have h3 := ((((h1.const_mul K).const_add 1).log (by norm_num)).const_mul (1 / (2 * K))).add
    (((h2.const_sub 1).log (by norm_num)).const_mul (1 / (2 * K * √(1 + 4 / K))))
  simp only [mul_zero, add_zero, sub_zero, log_one] at h3
  exact h3

/-- The value at `t = 0` is `-J(K) / 2`. -/
theorem leadPrim_zero (hK : 0 < K) : leadPrim K 0 = -(loopJ K / 2) := by
  obtain ⟨d0, d2, d1⟩ := root_facts hK
  have hY := loopRoot_gt hK
  have hY2 : √(1 + 4 / K) ^ 2 = 1 + 4 / K := sq_sqrt (by positivity)
  rw [leadPrim, loopJ]
  set Y := √(1 + 4 / K)
  have hKY : K * Y ^ 2 = K + 4 := by rw [hY2]; field_simp
  have e : 1 - K * Y / (0 + 1 + K / 2 + K * Y / 2) = ((Y - 1) / (Y + 1)) ^ 2 := by
    have hY1 : 0 < Y - 1 := by linarith
    have hS : 0 + 1 + K / 2 + K * Y / 2 = (Y + 1) / (Y - 1) := by
      rw [eq_div_iff hY1.ne']
      linear_combination hKY / 2
    rw [hS]
    field_simp
    linear_combination -Y * hKY
  rw [e, log_pow, ← inv_div (Y + 1), log_inv]
  simp only [zero_div, mul_zero, add_zero, log_one, zero_add]
  field_simp
  push_cast
  ring

/-! ### The leading term -/

/-- The integrand of the leading term. -/
def lead (K L s : ℝ) : ℝ := 1 / ((s + L) * ((s + L) ^ 2 + s * K * L))

theorem hasDerivAt_lead (hK : 0 < K) (hL : 0 < L) (hs : 0 ≤ s) :
    HasDerivAt (fun s => leadPrim K (s / L)) (L ^ 2 * lead K L s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / L) (1 / L) s := (hasDerivAt_id s).div_const L
  refine ((hasDerivAt_leadPrim hK (div_nonneg hs hL.le)).comp s h1).congr_deriv ?_
  have e1 : 1 + s / L = (s + L) / L := by field_simp; ring
  have e2 : quad K (s / L) = ((s + L) ^ 2 + s * K * L) / L ^ 2 := by
    rw [quad, e1]
    field_simp
  rw [e1, e2, lead]
  field_simp

theorem lead_nonneg (hK : 0 < K) (hL : 0 < L) (hs : 0 ≤ s) : 0 ≤ lead K L s := by
  unfold lead
  positivity

theorem lead_facts (hK : 0 < K) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s => L ^ 2 * lead K L s) (Ioi a) ∧
      ∫ s in Ioi a, L ^ 2 * lead K L s = -leadPrim K (a / L) := by
  have hd : ∀ s ∈ Ici a, HasDerivAt (fun s => leadPrim K (s / L)) (L ^ 2 * lead K L s) s :=
    fun s hs => hasDerivAt_lead hK hL (ha.trans hs)
  have ht := (leadPrim_tendsto K).comp (tendsto_id.atTop_div_const hL)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun s hs =>
    mul_nonneg (sq_nonneg L) (lead_nonneg hK hL (ha.trans (le_of_lt hs)))) ht
  exact ⟨hi, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht, zero_sub]⟩

/-- **The leading term of `Q L²`.** -/
theorem lead_eq (hK : 0 < K) (hL : 0 < L) :
    ∫ s in Ioi (0 : ℝ), L ^ 2 * lead K L s = loopJ K / 2 := by
  rw [(lead_facts hK hL le_rfl).2, zero_div, leadPrim_zero hK, neg_neg]

/-- The part of the leading term below the threshold. -/
theorem lead_sub (hK : 0 < K) (hL : 0 < L) :
    |(∫ s in Ioi (4 : ℝ), L ^ 2 * lead K L s) - loopJ K / 2| ≤ 4 / (4 + L) := by
  have h0 := lead_facts hK hL le_rfl
  have hsplit : ∫ s in Ioi (0 : ℝ), L ^ 2 * lead K L s =
      (∫ s in Ioc (0 : ℝ) 4, L ^ 2 * lead K L s) + ∫ s in Ioi (4 : ℝ), L ^ 2 * lead K L s := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4)]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h0.1.mono_set Ioc_subset_Ioi_self) (h0.1.mono_set (Ioi_subset_Ioi (by norm_num)))
  rw [← lead_eq hK hL, hsplit, sub_add_cancel_right, abs_neg]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 4, HasDerivAt (fun s : ℝ => L ^ 2 * -(1 / (2 * (s + L) ^ 2)))
      (L ^ 2 * (1 / (s + L) ^ 3)) s := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    exact (hasDerivAt_neg_inv_sq (by linarith [hs.1])).const_mul _
  have hci : IntervalIntegrable (fun s : ℝ => L ^ 2 * (1 / (s + L) ^ 3)) volume 0 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le (by norm_num)] at hs
    exact (pow_pos (by linarith [hs.1]) 3).ne'
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
  rw [intervalIntegral.integral_of_le (by norm_num)] at hc
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs =>
    mul_nonneg (sq_nonneg L) (lead_nonneg hK hL hs.1.le))]
  refine (setIntegral_mono_on (h0.1.mono_set Ioc_subset_Ioi_self)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hci) measurableSet_Ioc
    fun s hs => ?_).trans ?_
  · have hs0 : 0 < s := hs.1
    unfold lead
    have : 0 ≤ s * K * L := by positivity
    gcongr
    calc (s + L) ^ 3 = (s + L) * (s + L) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [hc, zero_add, show L ^ 2 * -(1 / (2 * (4 + L) ^ 2)) - L ^ 2 * -(1 / (2 * L ^ 2)) =
      (4 * L + 8) / (4 + L) ^ 2 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### The remainder -/

/-- The constant in `funQ_sub`. -/
def tailConst (K : ℝ) : ℝ := 2 * ratio K ^ 3 + K * (2 + K / 4) * ratio K ^ 3 / 4 + 1

theorem tailConst_mono (hK : 0 ≤ K) (h : K ≤ κ) : tailConst K ≤ tailConst κ := by
  have h1 := ratio_mono h
  have h2 := ratio_pos hK
  have h3 := h2.trans_le h1
  have h4 := hK.trans h
  unfold tailConst
  gcongr

theorem tailConst_pos (hK : 0 ≤ K) : 0 < tailConst K := by
  have := ratio_pos hK
  unfold tailConst
  positivity

theorem point_tail (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    |s / (rootR K L s * rootW s * denQ K L s) - lead K L s| ≤
      2 * ratio K ^ 3 / (4 + L) ^ 2 * (2 / (rootW s * (s + L))) +
        2 * (K * (2 + K / 4)) * ratio K ^ 3 / (4 + L) * (1 / (s + L) ^ 3) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK.le hL.le hs
  have hq := denQ_pos hK.le hL.le hs
  have hR : 0 < s + L := by linarith
  have hs0 : 0 < s := by linarith
  have ha := ratio_pos hK.le
  have ha1 := one_le_ratio hK.le
  have h1 := inv_rootR_le hK.le hL.le hs
  have h2 := inv_denQ_le hK.le hL.le hs
  obtain ⟨b1, b2⟩ := abs_rootR_sub hK.le hL.le hs
  obtain ⟨w1, w2⟩ := div_rootW hs
  have hT : 0 < (s + L) ^ 2 + s * K * L := by positivity
  have hq0 : denQ K L s - ((s + L) ^ 2 + s * K * L) = rootR K L s ^ 2 - (s + L) ^ 2 := by
    unfold denQ
    ring
  set c := K * (2 + K / 4) with hc
  have hc0 : 0 ≤ c := by positivity
  set R := s + L
  set T := R ^ 2 + s * K * L
  have hTR : 1 / T ≤ 1 / R ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : 0 ≤ s * K * L := by positivity
    change R ^ 2 ≤ R ^ 2 + s * K * L
    linarith
  have hA : 1 / rootR K L s * (1 / denQ K L s) ≤ ratio K ^ 3 / R ^ 3 := by
    calc _ ≤ ratio K / R * (ratio K ^ 2 / R ^ 2) := by gcongr
      _ = _ := by field_simp
  have e : s / (rootR K L s * rootW s * denQ K L s) - lead K L s =
      1 / rootR K L s * (1 / denQ K L s) * (s / rootW s - 1) -
        ((rootR K L s - R) * (1 / rootR K L s * (1 / denQ K L s)) * (1 / R) +
          (rootR K L s ^ 2 - R ^ 2) * (1 / denQ K L s * (1 / T)) * (1 / R)) := by
    rw [← hq0]
    change _ - 1 / (R * T) = _
    field_simp
    ring
  rw [e]
  have t1 : |1 / rootR K L s * (1 / denQ K L s) * (s / rootW s - 1)| ≤
      2 * ratio K ^ 3 / (4 + L) ^ 2 * (2 / (rootW s * R)) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    calc _ ≤ ratio K ^ 3 / R ^ 3 * (4 / rootW s) := by
          gcongr
          linarith
      _ = 2 * ratio K ^ 3 / R ^ 2 * (2 / (rootW s * R)) := by field_simp; ring
      _ ≤ _ := by
          gcongr
          change 4 + L ≤ s + L
          linarith
  have t2 : |(rootR K L s - R) * (1 / rootR K L s * (1 / denQ K L s)) * (1 / R)| ≤
      c * ratio K ^ 3 / R ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 1 / rootR K L s * (1 / denQ K L s)), abs_of_nonneg (by positivity : 0 ≤ 1 / R)]
    calc _ ≤ c * (ratio K ^ 3 / R ^ 3) * (1 / R) := by gcongr
      _ = _ := by field_simp
  have t3 : |(rootR K L s ^ 2 - R ^ 2) * (1 / denQ K L s * (1 / T)) * (1 / R)| ≤
      c * ratio K ^ 3 / R ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 1 / denQ K L s * (1 / T)), abs_of_nonneg (by positivity : 0 ≤ 1 / R)]
    calc _ ≤ c * R * (ratio K ^ 2 / R ^ 2 * (1 / R ^ 2)) * (1 / R) := by gcongr
      _ = c * ratio K ^ 2 / R ^ 4 := by field_simp
      _ ≤ _ := by
          have := pow_le_pow_right₀ ha1 (by norm_num : 2 ≤ 3)
          gcongr
  have t4 : 2 * (c * ratio K ^ 3 / R ^ 4) ≤ 2 * c * ratio K ^ 3 / (4 + L) * (1 / R ^ 3) := by
    calc _ = 2 * c * ratio K ^ 3 / R * (1 / R ^ 3) := by field_simp
      _ ≤ _ := by
          gcongr
          change 4 + L ≤ s + L
          linarith
  refine (abs_sub _ _).trans ?_
  have t5 := abs_add_le ((rootR K L s - R) * (1 / rootR K L s * (1 / denQ K L s)) * (1 / R))
    ((rootR K L s ^ 2 - R ^ 2) * (1 / denQ K L s * (1 / T)) * (1 / R))
  linarith

/-- **The function `Q` at large `L`**: `Q L²` tends to `J(K) / 2` with the rate of `J(L)`. -/
theorem funQ_sub (hK : 0 < K) (hL : 0 < L) :
    |funQ K L * L ^ 2 - loopJ K / 2| ≤ tailConst K * loopJ L := by
  have ha := ratio_pos hK.le
  have hj := loopJ_pos hL
  have hl := lead_facts hK hL (a := 4) (by norm_num)
  have hl' : IntegrableOn (lead K L) (Ioi 4) := by
    refine IntegrableOn.congr_fun (hl.1.const_mul (L ^ 2)⁻¹) (fun s _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 hL.ne') _
  have hQ := integrand_Q hK.le hL.le
  have hg := ((kernel_int hL.le).const_mul (2 * ratio K ^ 3 / (4 + L) ^ 2)).add
    ((cube_facts hL.le).1.const_mul (2 * (K * (2 + K / 4)) * ratio K ^ 3 / (4 + L)))
  have h1 : |funQ K L - ∫ s in Ioi (4 : ℝ), lead K L s| ≤
      2 * ratio K ^ 3 / (4 + L) ^ 2 * loopJ L +
        2 * (K * (2 + K / 4)) * ratio K ^ 3 / (4 + L) * (1 / (2 * (4 + L) ^ 2)) := by
    rw [funQ, ← integral_sub hQ hl', loopJ_eq hL, ← (cube_facts hL.le).2, ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((kernel_int hL.le).const_mul _)
        ((cube_facts hL.le).1.const_mul _)]
    exact norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 4)) (f := fun s =>
      s / (rootR K L s * rootW s * denQ K L s) - lead K L s) hg
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
        point_tail hK hL hs))
  have h2 := lead_sub hK hL
  rw [integral_const_mul] at h2
  have h3 : 4 / (4 + L) ≤ loopJ L := by rw [add_comm]; exact loopJ_ge hL
  have h4 : 1 / (4 + L) ≤ loopJ L / 4 := by
    calc 1 / (4 + L) = 4 / (4 + L) / 4 := by ring
      _ ≤ _ := by gcongr
  have h5 : L ^ 2 / (4 + L) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr; linarith)
  have e : funQ K L * L ^ 2 - loopJ K / 2 = L ^ 2 * (funQ K L - ∫ s in Ioi (4 : ℝ), lead K L s) +
      (L ^ 2 * (∫ s in Ioi (4 : ℝ), lead K L s) - loopJ K / 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
  calc _ ≤ L ^ 2 * (2 * ratio K ^ 3 / (4 + L) ^ 2 * loopJ L +
        2 * (K * (2 + K / 4)) * ratio K ^ 3 / (4 + L) * (1 / (2 * (4 + L) ^ 2))) +
          4 / (4 + L) := by gcongr
    _ = L ^ 2 / (4 + L) ^ 2 * (2 * ratio K ^ 3 * loopJ L +
        K * (2 + K / 4) * ratio K ^ 3 * (1 / (4 + L))) + 4 / (4 + L) := by field_simp
    _ ≤ 1 * (2 * ratio K ^ 3 * loopJ L + K * (2 + K / 4) * ratio K ^ 3 * (loopJ L / 4)) +
        loopJ L := by gcongr
    _ = _ := by rw [tailConst]; ring

end

end QED.FourLoop.DressedLoop.Num.Bound

end
