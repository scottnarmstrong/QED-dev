/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumBoundBase

/-!
# Group I(c), decimals: estimates and continuity of the inner functions

For `K ≥ 0` and `L > 0`, with `a = ratio K = √(K + 4) / 2` and `J = loopJ L`:

* `funE_bound`: `0 ≤ E ≤ (a / 2) J`;
* `funE_sub`: `|E - J / 2| ≤ (a K (2 + K / 4) / 2) J / (4 + L)`;
* `funN_bound`: `0 ≤ N ≤ 2 a K (L / (4 + L)) J`;
* `funF_bound`: `0 ≤ F ≤ 2 K L J`;
* `funQ_bound`: `0 ≤ Q ≤ (5 / 2) a³ / (4 + L)²`;
* `funA_bound`: `0 ≤ A ≤ 9 a² K (1 + log (1 + L)) / (1 + L)`.

The integrands are integrable for `K, L ≥ 0` (`integrand_E`, ...), the functions are symmetric
(`funE_symm`, ...) and continuous on `[0, ∞)²` (`continuousOn_funE`, ...), and `funE_zero`,
`funN_zero`, `funF_zero`, `funA_zero` are the values at `L = 0`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L s κ : ℝ}

/-! ### Pointwise estimates -/

theorem point_E (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 ≤ 1 / (rootR K L s * rootW s) ∧
      1 / (rootR K L s * rootW s) ≤ ratio K / 2 * (2 / (rootW s * (s + L))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hR : 0 < s + L := by linarith
  have h1 := inv_rootR_le hK hL hs
  have ha := ratio_pos hK
  refine ⟨by positivity, ?_⟩
  calc 1 / (rootR K L s * rootW s) = 1 / rootR K L s * (1 / rootW s) := by field_simp
    _ ≤ ratio K / (s + L) * (1 / rootW s) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by field_simp

theorem point_N (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 ≤ (sumN K L s / rootR K L s - 1) / rootW s ∧
      (sumN K L s / rootR K L s - 1) / rootW s ≤
        2 * ratio K * K * (L / (4 + L)) * (2 / (rootW s * (s + L))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hR : 0 < s + L := by linarith
  have ha := ratio_pos hK
  have h0 : 0 ≤ sumN K L s - rootR K L s := sub_nonneg.2 (rootR_le hK hL hs)
  have e : (sumN K L s / rootR K L s - 1) / rootW s =
      (sumN K L s - rootR K L s) * (1 / rootR K L s) * (1 / rootW s) := by field_simp
  rw [e]
  refine ⟨by positivity, ?_⟩
  have h1 := inv_rootR_le hK hL hs
  have h2 := sub_le hK hL hs
  calc _ ≤ 4 * K * L / (s + L) * (ratio K / (s + L)) * (1 / rootW s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity))
          (by positivity)
    _ = 4 * K * ratio K * (L / (s + L)) * (1 / (rootW s * (s + L))) := by field_simp
    _ ≤ 4 * K * ratio K * (L / (4 + L)) * (1 / (rootW s * (s + L))) := by gcongr
    _ = _ := by ring

theorem point_F (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 ≤ (sumN K L s - rootR K L s) / rootW s ∧
      (sumN K L s - rootR K L s) / rootW s ≤ 2 * K * L * (2 / (rootW s * (s + L))) := by
  have hw := rootW_pos hs
  have hR : 0 < s + L := by linarith
  refine ⟨div_nonneg (sub_nonneg.2 (rootR_le hK hL hs)) hw.le, ?_⟩
  calc _ ≤ 4 * K * L / (s + L) / rootW s := by
        gcongr
        exact sub_le hK hL hs
    _ = _ := by field_simp; ring

theorem point_Q (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 ≤ s / (rootR K L s * rootW s * denQ K L s) ∧
      s / (rootR K L s * rootW s * denQ K L s) ≤
        ratio K ^ 3 * (1 / (s + L) ^ 3 + 2 / (4 + L) ^ 2 * (2 / (rootW s * (s + L)))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hq := denQ_pos hK hL hs
  have hR : 0 < s + L := by linarith
  have hs0 : 0 < s := by linarith
  have ha := ratio_pos hK
  refine ⟨by positivity, ?_⟩
  calc _ = 1 / rootR K L s * (1 / denQ K L s) * (s / rootW s) := by field_simp
    _ ≤ ratio K / (s + L) * (ratio K ^ 2 / (s + L) ^ 2) * (1 + 4 / rootW s) := by
      have h1 := inv_rootR_le hK hL hs
      have h2 := inv_denQ_le hK hL hs
      have h3 := (div_rootW hs).2
      gcongr
    _ = ratio K ^ 3 * (1 / (s + L) ^ 3 + 2 / (s + L) ^ 2 * (2 / (rootW s * (s + L)))) := by
      field_simp
      ring
    _ ≤ _ := by gcongr

theorem point_A (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    0 ≤ logL K L s * (1 / rootR K L s - 1 / sumN K L s) ∧
      logL K L s * (1 / rootR K L s - 1 / sumN K L s) ≤
        4 * ratio K * K * L * ((log (ratio K ^ 2) + log (s + L)) / (s + L) ^ 3) := by
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  have hR : 0 < s + L := by linarith
  have ha := ratio_pos hK
  have hl := logL_nonneg hK hL hs
  have h0 : 0 ≤ sumN K L s - rootR K L s := sub_nonneg.2 (rootR_le hK hL hs)
  have e : logL K L s * (1 / rootR K L s - 1 / sumN K L s) =
      logL K L s * ((sumN K L s - rootR K L s) * (1 / rootR K L s) * (1 / sumN K L s)) := by
    field_simp
  rw [e]
  refine ⟨by positivity, ?_⟩
  have h1 : logL K L s ≤ log (ratio K ^ 2) + log (s + L) := by
    refine (logL_le hK hL hs).trans ?_
    rw [← log_mul (by positivity) hR.ne']
    refine log_le_log (mul_pos (by positivity) (by linarith)) ?_
    gcongr
    linarith
  have h2 := sub_le hK hL hs
  have h3 := inv_rootR_le hK hL hs
  have h4 := sumN_ge (L := L) (s := s) hK
  have h5 := hl.trans h1
  calc _ ≤ (log (ratio K ^ 2) + log (s + L)) *
        (4 * K * L / (s + L) * (ratio K / (s + L)) * (1 / (s + L))) := by gcongr
    _ = _ := by field_simp

/-! ### Measurability -/

theorem measurable_rootR (K L : ℝ) : Measurable (rootR K L) := by
  unfold rootR sumN
  fun_prop

theorem measurable_sumN (K L : ℝ) : Measurable (sumN K L) := by
  unfold sumN
  fun_prop

theorem measurable_denQ (K L : ℝ) : Measurable (denQ K L) := by
  have := measurable_rootR K L
  unfold denQ
  fun_prop

theorem measurable_logL (K L : ℝ) : Measurable (logL K L) := by
  have := measurable_rootR K L
  have := measurable_sumN K L
  have := measurable_rootW
  unfold logL
  fun_prop

/-- An integrand between `0` and an integrable function. -/
theorem dominated {f g : ℝ → ℝ} (hf : Measurable f) (hg : IntegrableOn g (Ioi 4))
    (h : ∀ s, 4 < s → 0 ≤ f s ∧ f s ≤ g s) :
    IntegrableOn f (Ioi 4) ∧ 0 ≤ ∫ s in Ioi (4 : ℝ), f s ∧
      ∫ s in Ioi (4 : ℝ), f s ≤ ∫ s in Ioi (4 : ℝ), g s := by
  have hi : IntegrableOn f (Ioi 4) := by
    refine hg.mono' hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [norm_eq_abs, abs_of_nonneg (h s hs).1]
    exact (h s hs).2
  exact ⟨hi, setIntegral_nonneg measurableSet_Ioi fun s hs => (h s hs).1,
    setIntegral_mono_on hi hg measurableSet_Ioi fun s hs => (h s hs).2⟩

theorem measurable_E (K L : ℝ) : Measurable fun s => 1 / (rootR K L s * rootW s) := by
  have := measurable_rootR K L
  have := measurable_rootW
  fun_prop

theorem measurable_N (K L : ℝ) :
    Measurable fun s => (sumN K L s / rootR K L s - 1) / rootW s := by
  have := measurable_rootR K L
  have := measurable_sumN K L
  have := measurable_rootW
  fun_prop

theorem measurable_F (K L : ℝ) : Measurable fun s => (sumN K L s - rootR K L s) / rootW s := by
  have := measurable_rootR K L
  have := measurable_sumN K L
  have := measurable_rootW
  fun_prop

theorem measurable_Q (K L : ℝ) :
    Measurable fun s => s / (rootR K L s * rootW s * denQ K L s) := by
  have := measurable_rootR K L
  have := measurable_denQ K L
  have := measurable_rootW
  fun_prop

theorem measurable_A (K L : ℝ) :
    Measurable fun s => logL K L s * (1 / rootR K L s - 1 / sumN K L s) := by
  have := measurable_rootR K L
  have := measurable_sumN K L
  have := measurable_logL K L
  fun_prop

/-! ### Integrability of the integrands -/

theorem integrand_E (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => 1 / (rootR K L s * rootW s)) (Ioi 4) :=
  (dominated (measurable_E K L) ((kernel_int hL).const_mul _) fun _ hs => point_E hK hL hs).1

theorem integrand_N (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => (sumN K L s / rootR K L s - 1) / rootW s) (Ioi 4) :=
  (dominated (measurable_N K L) ((kernel_int hL).const_mul _) fun _ hs => point_N hK hL hs).1

theorem integrand_F (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => (sumN K L s - rootR K L s) / rootW s) (Ioi 4) :=
  (dominated (measurable_F K L) ((kernel_int hL).const_mul _) fun _ hs => point_F hK hL hs).1

theorem majorant_Q (K : ℝ) (hL : 0 ≤ L) : IntegrableOn (fun s =>
    ratio K ^ 3 * (1 / (s + L) ^ 3 + 2 / (4 + L) ^ 2 * (2 / (rootW s * (s + L))))) (Ioi 4) :=
  ((cube_facts hL).1.add ((kernel_int hL).const_mul _)).const_mul _

theorem integrand_Q (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => s / (rootR K L s * rootW s * denQ K L s)) (Ioi 4) :=
  (dominated (measurable_Q K L) (majorant_Q K hL) fun _ hs => point_Q hK hL hs).1

theorem log_ratio_nonneg (hK : 0 ≤ K) : 0 ≤ log (ratio K ^ 2) :=
  log_nonneg (one_le_pow₀ (one_le_ratio hK))

theorem integrand_A (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IntegrableOn (fun s => logL K L s * (1 / rootR K L s - 1 / sumN K L s)) (Ioi 4) :=
  (dominated (measurable_A K L) ((log_cube_facts hL (log_ratio_nonneg hK)).1.const_mul _)
    fun _ hs => point_A hK hL hs).1

/-! ### Bounds of the inner functions -/

/-- `0 ≤ E ≤ (√(K + 4) / 4) J(L)`. -/
theorem funE_bound (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funE K L ∧ funE K L ≤ ratio K / 2 * loopJ L := by
  rw [loopJ_eq hL, ← integral_const_mul]
  exact (dominated (measurable_E K L) ((kernel_int hL.le).const_mul _)
    fun _ hs => point_E hK hL.le hs).2

/-- `0 ≤ N ≤ √(K + 4) K (L / (4 + L)) J(L)`. -/
theorem funN_bound (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funN K L ∧ funN K L ≤ 2 * ratio K * K * (L / (4 + L)) * loopJ L := by
  rw [loopJ_eq hL, ← integral_const_mul]
  exact (dominated (measurable_N K L) ((kernel_int hL.le).const_mul _)
    fun _ hs => point_N hK hL.le hs).2

/-- `0 ≤ F ≤ 2 K L J(L)`. -/
theorem funF_bound (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funF K L ∧ funF K L ≤ 2 * K * L * loopJ L := by
  rw [loopJ_eq hL, ← integral_const_mul]
  exact (dominated (measurable_F K L) ((kernel_int hL.le).const_mul _)
    fun _ hs => point_F hK hL.le hs).2

/-- `0 ≤ Q ≤ (5 / 2) (√(K + 4) / 2)³ / (4 + L)²`. -/
theorem funQ_bound (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funQ K L ∧ funQ K L ≤ 5 / 2 * ratio K ^ 3 / (4 + L) ^ 2 := by
  have h := (dominated (measurable_Q K L) (majorant_Q K hL.le)
    fun _ hs => point_Q hK hL.le hs).2
  refine ⟨h.1, h.2.trans ?_⟩
  have ha := ratio_pos hK
  rw [integral_const_mul, integral_add (cube_facts hL.le).1 ((kernel_int hL.le).const_mul _),
    integral_const_mul, (cube_facts hL.le).2, ← loopJ_eq hL]
  calc _ ≤ ratio K ^ 3 * (1 / (2 * (4 + L) ^ 2) + 2 / (4 + L) ^ 2 * 1) := by
        gcongr
        exact loopJ_le_one hL
    _ = _ := by field_simp; norm_num

/-- `0 ≤ A ≤ (9 / 4) (K + 4) K (1 + log (1 + L)) / (1 + L)`. -/
theorem funA_bound (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funA K L ∧
      funA K L ≤ 9 * ratio K ^ 2 * K * ((1 + log (1 + L)) / (1 + L)) := by
  have hb := log_ratio_nonneg hK
  have h := (dominated (measurable_A K L) ((log_cube_facts hL.le hb).1.const_mul _)
    fun _ hs => point_A hK hL.le hs).2
  refine ⟨h.1, h.2.trans ?_⟩
  have ha := one_le_ratio hK
  have ha0 := ratio_pos hK
  have hl : 0 ≤ log (1 + L) := log_nonneg (by linarith)
  rw [integral_const_mul, (log_cube_facts hL.le hb).2]
  have h1 : log (ratio K ^ 2) ≤ 2 * ratio K - 2 := by
    rw [log_pow]
    have := log_le_sub_one_of_pos ha0
    push_cast
    linarith
  have h2 : log (4 + L) ≤ 1.4 + log (1 + L) := by
    have h3 : log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      have := log_two_lt_d9
      norm_num
      linarith
    refine (log_le_log (by linarith) (by linarith : 4 + L ≤ 4 * (1 + L))).trans ?_
    rw [log_mul (by norm_num) (by linarith)]
    linarith
  have h4 : log (ratio K ^ 2) + log (4 + L) + 1 / 2 ≤ 2 * ratio K * (1 + log (1 + L)) := by
    nlinarith
  calc 4 * ratio K * K * L * ((log (ratio K ^ 2) + log (4 + L) + 1 / 2) / (2 * (4 + L) ^ 2))
      ≤ 4 * ratio K * K * L * (2 * ratio K * (1 + log (1 + L)) / (2 * (4 + L) ^ 2)) := by gcongr
    _ = 4 * ratio K ^ 2 * K * (1 + log (1 + L)) * (L / (4 + L) ^ 2) := by field_simp
    _ ≤ 4 * ratio K ^ 2 * K * (1 + log (1 + L)) * (1 / (1 + L)) := by
      gcongr 4 * ratio K ^ 2 * K * (1 + log (1 + L)) * ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ = 4 * (ratio K ^ 2 * K * ((1 + log (1 + L)) / (1 + L))) := by ring
    _ ≤ 9 * (ratio K ^ 2 * K * ((1 + log (1 + L)) / (1 + L))) := by gcongr; norm_num
    _ = _ := by ring

/-- `|E - J(L) / 2| ≤ (a K (2 + K / 4) / 2) J(L) / (4 + L)` with `a = √(K + 4) / 2`. -/
theorem funE_sub (hK : 0 ≤ K) (hL : 0 < L) :
    |funE K L - loopJ L / 2| ≤ ratio K * K * (2 + K / 4) / 2 * (loopJ L / (4 + L)) := by
  have ha := ratio_pos hK
  have hk := kernel_int hL.le
  have e : funE K L - loopJ L / 2 = ∫ s in Ioi (4 : ℝ),
      (1 / (rootR K L s * rootW s) - 1 / 2 * (2 / (rootW s * (s + L)))) := by
    rw [integral_sub (integrand_E hK hL.le) (hk.const_mul _), integral_const_mul,
      ← loopJ_eq hL, funE]
    ring
  rw [e]
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 4)) (f := fun s =>
    1 / (rootR K L s * rootW s) - 1 / 2 * (2 / (rootW s * (s + L))))
    (hk.const_mul (ratio K * K * (2 + K / 4) / 2 / (4 + L)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))).trans ?_
  · have hs' : 4 < s := hs
    have hw := rootW_pos hs'
    have hr := rootR_pos hK hL.le hs'
    have hR : 0 < s + L := by linarith
    have e2 : 1 / (rootR K L s * rootW s) - 1 / 2 * (2 / (rootW s * (s + L))) =
        -(rootR K L s - (s + L)) * (1 / rootR K L s * (1 / (rootW s * (s + L)))) := by
      field_simp
      ring
    rw [e2, norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity :
      0 ≤ 1 / rootR K L s * (1 / (rootW s * (s + L))))]
    have h1 : 1 / rootR K L s ≤ ratio K / (4 + L) := (inv_rootR_le hK hL.le hs').trans
      (div_le_div_of_nonneg_left ha.le (by linarith) (by linarith))
    calc _ ≤ K * (2 + K / 4) * (ratio K / (4 + L) * (1 / (rootW s * (s + L)))) :=
          mul_le_mul (abs_rootR_sub hK hL.le hs').2
            (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) (by positivity)
      _ = _ := by field_simp
  · rw [integral_const_mul, ← loopJ_eq hL]
    exact le_of_eq (by ring)

/-! ### Symmetry and values at `L = 0` -/

theorem sumN_symm (K L s : ℝ) : sumN K L s = sumN L K s := by
  unfold sumN
  ring

theorem rootR_symm (K L s : ℝ) : rootR K L s = rootR L K s := by
  rw [rootR, rootR, sumN_symm K L]
  congr 1
  ring

theorem denQ_symm (K L s : ℝ) : denQ K L s = denQ L K s := by
  rw [denQ, denQ, rootR_symm K L]
  ring

theorem logL_symm (K L s : ℝ) : logL K L s = logL L K s := by
  rw [logL, logL, rootR_symm K L, sumN_symm K L]

theorem funE_symm (K L : ℝ) : funE K L = funE L K := by
  simp only [funE, rootR_symm K L]

theorem funN_symm (K L : ℝ) : funN K L = funN L K := by
  simp only [funN, rootR_symm K L, sumN_symm K L]

theorem funF_symm (K L : ℝ) : funF K L = funF L K := by
  simp only [funF, rootR_symm K L, sumN_symm K L]

theorem funQ_symm (K L : ℝ) : funQ K L = funQ L K := by
  simp only [funQ, rootR_symm K L, denQ_symm K L]

theorem funA_symm (K L : ℝ) : funA K L = funA L K := by
  simp only [funA, rootR_symm K L, sumN_symm K L, logL_symm K L]

theorem rootR_zero (hK : 0 ≤ K) (hs : 4 < s) : rootR K 0 s = s + K := by
  rw [rootR, sumN, mul_zero, sub_zero, add_zero, sqrt_sq (by linarith)]

/-- `E = J(K) / 2` at `L = 0`. -/
theorem funE_zero (hK : 0 < K) : funE K 0 = loopJ K / 2 := by
  rw [loopJ_eq hK, funE, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hw := rootW_pos hs
  have hs' : (4 : ℝ) < s := hs
  have : 0 < s + K := by linarith
  simp only [rootR_zero hK.le hs]
  field_simp

theorem funN_zero (hK : 0 ≤ K) : funN K 0 = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hs' : (4 : ℝ) < s := hs
  rw [rootR_zero hK hs, sumN, add_zero, div_self (by linarith), sub_self, zero_div]

theorem funF_zero (hK : 0 ≤ K) : funF K 0 = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [rootR_zero hK hs, sumN, add_zero, sub_self, zero_div]

theorem funA_zero (hK : 0 ≤ K) : funA K 0 = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [rootR_zero hK hs, sumN, add_zero, sub_self, mul_zero]

/-! ### Continuity -/

/-- The closed quadrant of the squared momenta. -/
abbrev quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

/-- Continuity on the quadrant of an integral with locally uniform integrable bounds. -/
theorem continuousOn_of_bound {f : ℝ × ℝ → ℝ → ℝ} {b : ℝ → ℝ → ℝ} (hm : ∀ p, Measurable (f p))
    (hb : ∀ κ, 0 ≤ κ → IntegrableOn (b κ) (Ioi 4))
    (hle : ∀ κ K L s, 0 ≤ K → 0 ≤ L → K ≤ κ → L ≤ κ → 4 < s → |f (K, L) s| ≤ b κ s)
    (hc : ∀ s, 4 < s → ContinuousOn (fun p => f p s) quadrant) :
    ContinuousOn (fun p => ∫ s in Ioi (4 : ℝ), f p s) quadrant := by
  rintro ⟨K, L⟩ ⟨hK, hL⟩
  have hK' : 0 ≤ K := hK
  have hL' : 0 ≤ L := hL
  refine continuousWithinAt_of_dominated (bound := b (K + L + 1))
    (Eventually.of_forall fun p => (hm p).aestronglyMeasurable) ?_ (hb _ (by positivity)) ?_
  · have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (K, L), p.1 < K + L + 1 :=
      continuous_fst.continuousAt.eventually_lt_const (by simp only; linarith)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (K, L), p.2 < K + L + 1 :=
      continuous_snd.continuousAt.eventually_lt_const (by simp only; linarith)
    filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds,
      h2.filter_mono nhdsWithin_le_nhds] with p hp h1 h2
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => hle _ p.1 p.2 s hp.1 hp.2 h1.le h2.le hs)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => hc s hs _ ⟨hK, hL⟩)

theorem continuous_sumN (s : ℝ) : Continuous fun p : ℝ × ℝ => sumN p.1 p.2 s := by
  unfold sumN
  fun_prop

theorem continuous_rootR (s : ℝ) : Continuous fun p : ℝ × ℝ => rootR p.1 p.2 s := by
  unfold rootR sumN
  fun_prop

theorem continuous_denQ (s : ℝ) : Continuous fun p : ℝ × ℝ => denQ p.1 p.2 s := by
  have := continuous_rootR s
  unfold denQ
  fun_prop

theorem continuousOn_logL (hs : 4 < s) :
    ContinuousOn (fun p : ℝ × ℝ => logL p.1 p.2 s) quadrant := by
  have h1 := continuous_rootR s
  have h2 := continuous_sumN s
  have h : ∀ p ∈ quadrant, 0 < sumN p.1 p.2 s - rootW s / s * rootR p.1 p.2 s ∧
      0 < sumN p.1 p.2 s + rootW s / s * rootR p.1 p.2 s := fun p hp => by
    obtain ⟨a, b, -⟩ := log_args_pos hp.1 hp.2 hs
    exact ⟨a, a.trans_le b⟩
  unfold logL
  exact ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (h p hp).1.ne')
    fun p hp => (div_pos (h p hp).2 (h p hp).1).ne'

theorem kernel_le (hL : 0 ≤ L) (hs : 4 < s) :
    2 / (rootW s * (s + L)) ≤ 2 / (rootW s * (s + 0)) := by
  have hw := rootW_pos hs
  have : 0 < s := by linarith
  rw [add_zero]
  gcongr
  linarith

theorem continuousOn_funE : ContinuousOn (fun p : ℝ × ℝ => funE p.1 p.2) quadrant := by
  refine continuousOn_of_bound (b := fun κ s => ratio κ / 2 * (2 / (rootW s * (s + 0))))
    (fun p => measurable_E p.1 p.2) (fun κ _ => (kernel_int le_rfl).const_mul _) ?_ ?_
  · intro κ K L s hK hL hκ _ hs
    have hκ0 := hK.trans hκ
    have hc := ratio_pos hκ0
    have h := point_E hK hL hs
    have ha := ratio_pos hK
    have hb := ratio_mono hκ
    have hw := rootW_pos hs
    have hR : 0 < s + L := by linarith
    rw [abs_of_nonneg h.1]
    exact h.2.trans (mul_le_mul (by linarith) (kernel_le hL hs) (by positivity) (by linarith))
  · intro s hs
    have := continuous_rootR s
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      (mul_pos (rootR_pos hp.1 hp.2 hs) (rootW_pos hs)).ne'

theorem continuousOn_funN : ContinuousOn (fun p : ℝ × ℝ => funN p.1 p.2) quadrant := by
  refine continuousOn_of_bound (b := fun κ s => 2 * ratio κ * κ * (2 / (rootW s * (s + 0))))
    (fun p => measurable_N p.1 p.2) (fun κ _ => (kernel_int le_rfl).const_mul _) ?_ ?_
  · intro κ K L s hK hL hκ _ hs
    have hκ0 := hK.trans hκ
    have hc := ratio_pos hκ0
    have h := point_N hK hL hs
    have ha := ratio_pos hK
    have hb := ratio_mono hκ
    have hw := rootW_pos hs
    have hR : 0 < s + L := by linarith
    have hk := kernel_le hL hs
    have hd : L / (4 + L) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [abs_of_nonneg h.1]
    calc _ ≤ 2 * ratio K * K * (L / (4 + L)) * (2 / (rootW s * (s + L))) := h.2
      _ ≤ 2 * ratio K * K * 1 * (2 / (rootW s * (s + L))) := by gcongr
      _ = 2 * ratio K * K * (2 / (rootW s * (s + L))) := by ring
      _ ≤ _ := by gcongr
  · intro s hs
    have h1 := continuous_rootR s
    have h2 := continuous_sumN s
    exact ((h2.continuousOn.div h1.continuousOn fun p hp =>
      (rootR_pos hp.1 hp.2 hs).ne').sub continuousOn_const).div_const _

theorem continuousOn_funF : ContinuousOn (fun p : ℝ × ℝ => funF p.1 p.2) quadrant := by
  refine continuousOn_of_bound (b := fun κ s => 2 * κ * κ * (2 / (rootW s * (s + 0))))
    (fun p => measurable_F p.1 p.2) (fun κ _ => (kernel_int le_rfl).const_mul _) ?_ ?_
  · intro κ K L s hK hL hκ hκ' hs
    have hκ0 := hK.trans hκ
    have hc := ratio_pos hκ0
    have h := point_F hK hL hs
    have hw := rootW_pos hs
    have hR : 0 < s + L := by linarith
    have hk := kernel_le hL hs
    rw [abs_of_nonneg h.1]
    refine h.2.trans ?_
    gcongr
  · intro s _
    have h1 := continuous_rootR s
    have h2 := continuous_sumN s
    exact ((h2.sub h1).div_const _).continuousOn

theorem continuousOn_funQ : ContinuousOn (fun p : ℝ × ℝ => funQ p.1 p.2) quadrant := by
  refine continuousOn_of_bound (b := fun κ s =>
      ratio κ ^ 3 * (1 / (s + 0) ^ 3 + 2 / (4 + 0) ^ 2 * (2 / (rootW s * (s + 0)))))
    (fun p => measurable_Q p.1 p.2) (fun κ _ => majorant_Q κ le_rfl) ?_ ?_
  · intro κ K L s hK hL hκ _ hs
    have hκ0 := hK.trans hκ
    have hc := ratio_pos hκ0
    have h := point_Q hK hL hs
    have ha := ratio_pos hK
    have hb := ratio_mono hκ
    have hw := rootW_pos hs
    have hR : 0 < s + L := by linarith
    have hs0 : 0 < s + 0 := by linarith
    have hk := kernel_le hL hs
    rw [abs_of_nonneg h.1]
    refine h.2.trans ?_
    gcongr
  · intro s hs
    have h1 := continuous_rootR s
    have h2 := continuous_denQ s
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      (mul_pos (mul_pos (rootR_pos hp.1 hp.2 hs) (rootW_pos hs)) (denQ_pos hp.1 hp.2 hs)).ne'

theorem continuousOn_funA : ContinuousOn (fun p : ℝ × ℝ => funA p.1 p.2) quadrant := by
  refine continuousOn_of_bound (b := fun κ s => 4 * ratio κ * κ * κ *
      ((log (ratio κ ^ 2) + log (1 + κ) + log (s + 0)) / (s + 0) ^ 3))
    (fun p => measurable_A p.1 p.2) (fun κ hκ => (log_cube_facts le_rfl
      (add_nonneg (log_ratio_nonneg hκ) (log_nonneg (by linarith)))).1.const_mul _) ?_ ?_
  · intro κ K L s hK hL hκ hκ' hs
    have hκ0 := hK.trans hκ
    have hc := ratio_pos hκ0
    have h := point_A hK hL hs
    have ha := ratio_pos hK
    have hb := ratio_mono hκ
    have hl := log_ratio_nonneg hK
    have hR : 0 < s + L := by linarith
    have hs0 : 0 < s + 0 := by linarith
    have h1 : 0 ≤ log (s + L) := log_nonneg (by linarith)
    have h2 : log (s + L) ≤ log (1 + κ) + log (s + 0) := by
      rw [← log_mul (by linarith) hs0.ne']
      refine log_le_log hR ?_
      nlinarith
    have h3 : log (ratio K ^ 2) ≤ log (ratio κ ^ 2) := log_le_log (by positivity) (by gcongr)
    rw [abs_of_nonneg h.1]
    refine h.2.trans ?_
    have h4 : (log (ratio K ^ 2) + log (s + L)) / (s + L) ^ 3 ≤
        (log (ratio κ ^ 2) + log (1 + κ) + log (s + 0)) / (s + 0) ^ 3 :=
      div_le_div₀ (by linarith) (by linarith) (pow_pos hs0 3)
        (pow_le_pow_left₀ hs0.le (by linarith) 3)
    exact mul_le_mul (by gcongr) h4 (by positivity) (by positivity)
  · intro s hs
    have h1 := continuous_rootR s
    have h2 := continuous_sumN s
    exact (continuousOn_logL hs).mul
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        (rootR_pos hp.1 hp.2 hs).ne').sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (sumN_pos hp.1 hp.2 hs).ne'))

end

end QED.FourLoop.DressedLoop.Num.Bound

end
