/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2LogVal
import QED.Polylog.HPLLowWeight

/-!
# Set (d), master `I₁₂`: the closed form of `K₂`

In the elementary kernel of `QED/ThreeLoopD/SetDMastersI12RHighSParK2I.lean`
we retain the two endpoint-singular terms as one integrable pair. The other
terms are elementary logarithmic moments or the dilogarithmic derivative
integrals of the weight-three kernel. Combining their values gives `K₂`.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

open HPL HPL.Letter ParamHPL

private theorem i12HSQK2_pointFacts {ξ : ℝ} (hξ : 1 < ξ) :
    ∀ σ ∈ Icc (0 : ℝ) 1, 0 < ξ ^ 2 - σ ^ 2 := by
  intro σ hσ
  nlinarith [hσ.1, hσ.2]

private theorem i12HSQK2_sigma_integral {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ : ℝ => σ / (ξ ^ 2 - σ ^ 2)) (Ioo 0 1) ∧
      (∫ σ in Ioo (0 : ℝ) 1, σ / (ξ ^ 2 - σ ^ 2)) = i12HSQK2lam ξ 0 / 2 := by
  have hc : ContinuousOn (fun σ : ℝ => σ / (ξ ^ 2 - σ ^ 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hu := (i12HSQK2_pointFacts hξ σ hσ).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun r => -log (ξ ^ 2 - r ^ 2) / 2) (σ / (ξ ^ 2 - σ ^ 2)) σ := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    have hu := (i12HSQK2_pointFacts hξ σ hσ).ne'
    refine ((((hasDerivAt_pow 2 σ).const_sub (ξ ^ 2)).log hu).neg.div_const 2).congr_deriv ?_
    norm_num
    ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    hc.intervalIntegrable, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, i12HSQK2lam]
  norm_num
  ring

private theorem i12HSQK2_lambda_integral {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (i12HSQK2lam ξ) (Ioo 0 1) ∧
      (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2lam ξ σ) = 2 * ξ * i12HSQKA ξ⁻¹ - 2 := by
  have hc : ContinuousOn (i12HSQK2lam ξ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hu := (i12HSQK2_pointFacts hξ σ hσ).ne'
    exact ContinuousAt.continuousWithinAt (by unfold i12HSQK2lam; fun_prop (disch := assumption))
  have hI : IntervalIntegrable (i12HSQK2lam ξ) volume 0 1 := hc.intervalIntegrable
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hI
  refine ⟨hi, ?_⟩
  let k : ℝ → ℝ := fun σ => 2 * ξ ^ 2 * (1 / (ξ ^ 2 - σ ^ 2)) - 2
  have hk : IntegrableOn k (Ioo 0 1) :=
    ((integrableOn_i12HSQK2Inv hξ).const_mul _).sub (integrableOn_const (by simp))
  have hd : ∀ σ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => r * i12HSQK2lam ξ r) (i12HSQK2lam ξ σ - k σ) σ := by
    intro σ hσ
    have hu := (i12HSQK2_pointFacts hξ σ (Ioo_subset_Icc_self hσ)).ne'
    have h := ((((hasDerivAt_pow 2 σ).const_sub (ξ ^ 2)).log hu).sub_const (log (ξ ^ 2 - 1)))
    refine ((hasDerivAt_id σ).mul h).congr_deriv ?_
    dsimp [k, i12HSQK2lam]
    norm_num
    field_simp [hu]
    ring
  have ht : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousAt (fun r => r * i12HSQK2lam ξ r) σ := by
    intro σ hσ
    have hu := (i12HSQK2_pointFacts hξ σ hσ).ne'
    unfold i12HSQK2lam
    fun_prop (disch := assumption)
  have h₀ : Tendsto (fun r => r * i12HSQK2lam ξ r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht 0 (by norm_num)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₁ : Tendsto (fun r => r * i12HSQK2lam ξ r) (𝓝[<] 1) (𝓝 0) := by
    simpa [i12HSQK2lam] using
      (ht 1 (by norm_num)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have h := setIntegral_Ioo_eq_add_of_eq_add_deriv (f := i12HSQK2lam ξ) (k := k)
    zero_lt_one (fun _ _ => by ring) hk hd (hi.sub hk) h₀ h₁
  rw [h]
  dsimp [k]
  rw [integral_sub ((integrableOn_i12HSQK2Inv hξ).const_mul _) (integrableOn_const (by simp)),
    integral_const_mul, integral_i12HSQK2Inv hξ]
  simp only [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul,
    sub_self, add_zero]
  have hn : ξ ≠ 0 := by linarith
  field_simp [hn]

private theorem i12HSQK2_log_logsq_integrable (n : ℕ) :
    IntegrableOn (fun σ : ℝ => log (1 - σ ^ 2) ^ n) (Ioo 0 1) := by
  refine integrableOn_Ioo_of_abs_le_logs zero_le_one zero_le_one n
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ hσ => ?_)
  · have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    fun_prop (disch := assumption)
  · have hu := sub_pos.mpr hσ.2
    have hh : 1 - σ ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    have ht : 0 < 1 - σ ^ 2 := hu.trans_le hh
    have hLog : |log (1 - σ ^ 2)| ≤ |log (1 - σ)| := by
      rw [abs_of_nonpos (log_nonpos ht.le (by nlinarith)),
        abs_of_nonpos (log_nonpos hu.le (by linarith [hσ.1]))]
      exact neg_le_neg (log_le_log hu hh)
    rw [abs_pow, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (hLog.trans (by linarith [abs_nonneg (log σ)])) n

private theorem i12HSQK2_weighted_logs {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ : ℝ => i12HSQK2lam ξ σ / (ξ ^ 2 - σ ^ 2)) (Ioo 0 1) ∧
    IntegrableOn (fun σ : ℝ => log (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2)) (Ioo 0 1) := by
  have hc : ContinuousOn (fun σ : ℝ => (ξ ^ 2 - σ ^ 2)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hu := (i12HSQK2_pointFacts hξ σ hσ).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hib : IntegrableOn (fun σ : ℝ => log (1 - σ ^ 2)) (Ioo 0 1) := by
    simpa only [pow_one] using i12HSQK2_log_logsq_integrable 1
  constructor
  · have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (i12HSQK2_lambda_integral hξ).1
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (by simpa only [div_eq_mul_inv] using hI.mul_continuousOn hc)
  · have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hib
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (by simpa only [div_eq_mul_inv] using hI.mul_continuousOn hc)

private theorem i12HSQK2_rescale_kernel {ξ : ℝ} (hξ : 1 < ξ) (f : ℝ → ℝ) :
    (∫ σ in Ioo (0 : ℝ) 1, f σ / (ξ ^ 2 - σ ^ 2)) =
      ξ⁻¹ ^ 2 * (∫ σ in Ioo (0 : ℝ) 1, f σ / (1 - ξ⁻¹ ^ 2 * σ ^ 2)) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro σ hσ
  have hξ₀ : 0 < ξ := by linarith
  have hu := (i12HSQK2_pointFacts hξ σ (Ioo_subset_Icc_self hσ)).ne'
  have he : 1 - ξ⁻¹ ^ 2 * σ ^ 2 = ξ⁻¹ ^ 2 * (ξ ^ 2 - σ ^ 2) := by
    field_simp [hξ₀.ne']
  dsimp only
  rw [he]
  have hinv := pow_ne_zero 2 (inv_ne_zero hξ₀.ne')
  field_simp [hu, hinv]

private theorem i12HSQK2_lambda_div_value {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2lam ξ σ / (ξ ^ 2 - σ ^ 2)) =
      (hpl [one, one] ξ⁻¹ + hpl [one, negOne] ξ⁻¹ -
        hpl [negOne, one] ξ⁻¹ - hpl [negOne, negOne] ξ⁻¹) / (2 * ξ) := by
  have hξ₀ : 0 < ξ := by linarith
  have hx : ξ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hξ₀, inv_lt_one_of_one_lt₀ hξ⟩
  rw [i12HSQK2_rescale_kernel hξ]
  rw [setIntegral_congr_fun (g := fun σ => i12HSQK2Log ξ⁻¹ σ / (1 - ξ⁻¹ ^ 2 * σ ^ 2))
    measurableSet_Ioo (fun σ hσ => by dsimp only; rw [i12HSQK2Log_inv hξ hσ]),
    i12HSQK2Log_integral hx]
  field_simp [hξ₀.ne']

private theorem i12HSQK2_log_div_value {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2)) =
      (2 * i12HSQKA ξ⁻¹ * log 2 - Li₂ (2 / (1 + ξ)) - i12HSQKA ξ⁻¹ ^ 2) / ξ := by
  have hξ₀ : 0 < ξ := by linarith
  have hx : ξ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hξ₀, inv_lt_one_of_one_lt₀ hξ⟩
  rw [i12HSQK2_rescale_kernel hξ, integral_i12HSQK2Mixed hx]
  have he : 2 * ξ⁻¹ / (1 + ξ⁻¹) = 2 / (1 + ξ) := by
    have hp : 1 + ξ ≠ 0 := by linarith
    have hp' : 1 + ξ⁻¹ ≠ 0 := by linarith [hx.1]
    field_simp [hξ₀.ne', hp, hp']
    ring
  rw [he]
  field_simp [hξ₀.ne']

private theorem i12HSQK2_integral_combo (l : List (ℝ × (ℝ → ℝ)))
    (hi : ∀ e ∈ l, IntegrableOn e.2 (Ioo 0 1)) :
    (∫ σ in Ioo (0 : ℝ) 1, (l.map fun e => e.1 * e.2 σ).sum) =
      (l.map fun e => e.1 * (∫ σ in Ioo (0 : ℝ) 1, e.2 σ)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have htail : ∀ t ∈ l, IntegrableOn t.2 (Ioo 0 1) := fun t ht => hi t (by simp [ht])
    have htail' : IntegrableOn (fun σ => (l.map fun t => t.1 * t.2 σ).sum) (Ioo 0 1) := by
      clear ih hi
      induction l with
      | nil => simp
      | cons t l ih =>
        exact ((htail t (by simp)).const_mul t.1).add
          (ih fun u hu => htail u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add ((hi e (by simp)).const_mul e.1) htail',
      integral_const_mul, ih htail]

/-- The value of the elementary part of the order-two kernel. -/
@[expose] noncomputable def i12HSQK2eClosed (ξ : ℝ) : ℝ :=
  let q := ξ ^ 2 - 1
  let Q := log q
  let l := log 2
  let A := i12HSQKA ξ⁻¹
  let d := (q - 2) * (q + 1)
  let L := 2 * l - 2
  let J := hpl [one, one] ξ⁻¹ + hpl [one, negOne] ξ⁻¹ -
    hpl [negOne, one] ξ⁻¹ - hpl [negOne, negOne] ξ⁻¹
  24 * q * (-(1 / 2) - l + ξ * A - q / 2 * A ^ 2) -
    9 * q * i12HSQK2lam ξ 0 - 36 * d * (J / (2 * ξ)) - 24 * (2 * ξ * A - 2) +
    12 * (2 * q ^ 2 + 3 * q - 4) * A ^ 2 - (36 * Q - 24 * l) * d * (A / ξ) +
    24 * d * ((2 * A * l - Li₂ (2 / (1 + ξ)) - A ^ 2) / ξ) +
    (48 - 24 * Q + 24 * l) * L + 6 * (L ^ 2 + 4 - π ^ 2 / 3) -
    2 * (36 * Q - 24 * l) + 18 * Q ^ 2 - 24 * Q * l

/-- Evaluation of the elementary kernel in the integration-by-parts formula for `K₂`. -/
theorem integral_i12HSQK2e_closed {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2e ξ σ) = i12HSQK2eClosed ξ := by
  let q := ξ ^ 2 - 1
  let Q := log q
  let l := log 2
  let d := (q - 2) * (q + 1)
  let V : List (ℝ × (ℝ → ℝ)) :=
    [(24 * q, i12HSQK2Sing ξ),
      (-18 * q, fun σ => σ / (ξ ^ 2 - σ ^ 2)),
      (-36 * d, fun σ => i12HSQK2lam ξ σ / (ξ ^ 2 - σ ^ 2)),
      (-24, i12HSQK2lam ξ),
      (12 * (2 * q ^ 2 + 3 * q - 4), fun σ => i12HSQK2lam ξ σ / (1 - σ ^ 2)),
      (-(36 * Q - 24 * l) * d, fun σ => 1 / (ξ ^ 2 - σ ^ 2)),
      (24 * d, fun σ => log (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2)),
      (48 - 24 * Q + 24 * l, fun σ => log (1 - σ ^ 2)),
      (6, fun σ => log (1 - σ ^ 2) ^ 2),
      (-2 * (36 * Q - 24 * l) + 18 * Q ^ 2 - 24 * Q * l, fun _ => 1)]
  have he : ∀ σ ∈ Ioo (0 : ℝ) 1,
      i12HSQK2e ξ σ = (V.map fun e => e.1 * e.2 σ).sum := by
    intro σ hσ
    have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hu := (i12HSQK2_pointFacts hξ σ (Ioo_subset_Icc_self hσ)).ne'
    simp only [V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [q, d, Q, l, i12HSQK2e, i12HSQK2M, i12HSQK2Sing]
    field_simp [ht, hu]
    ring
  have hi : ∀ e ∈ V, IntegrableOn e.2 (Ioo 0 1) := by
    intro e he
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact integrableOn_i12HSQK2Sing hξ
    · exact (i12HSQK2_sigma_integral hξ).1
    · exact (i12HSQK2_weighted_logs hξ).1
    · exact (i12HSQK2_lambda_integral hξ).1
    · exact integrableOn_i12HSQK2LamDiv hξ
    · exact integrableOn_i12HSQK2Inv hξ
    · exact (i12HSQK2_weighted_logs hξ).2
    · simpa only [pow_one] using i12HSQK2_log_logsq_integrable 1
    · exact i12HSQK2_log_logsq_integrable 2
    · exact integrableOn_const (by simp)
  rw [setIntegral_congr_fun measurableSet_Ioo he, i12HSQK2_integral_combo V hi]
  simp only [V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [integral_i12HSQK2Sing hξ, (i12HSQK2_sigma_integral hξ).2,
    i12HSQK2_lambda_div_value hξ, (i12HSQK2_lambda_integral hξ).2, integral_i12HSQK2LamDiv hξ,
    integral_i12HSQK2Inv hξ, i12HSQK2_log_div_value hξ, integral_i12HSQK2LogT,
    integral_i12HSQK2LogTSq]
  simp only [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul,
    add_zero, i12HSQK2eClosed]
  dsimp [q, Q, l, d]
  ring

/-- The closed value of the order-two parametric kernel. -/
@[expose] noncomputable def i12HSQK2Closed (ξ : ℝ) : ℝ :=
  let q := ξ ^ 2 - 1
  let w := i12HSQK2MomentWords (24 * (log 2 - 3 * log q / 2)) 24 (-18)
  (i12HSQK2eClosed ξ - q * (ξ ^ 2 + 3) / 2 *
    hplSum (prepend one w ++ prepend negOne w) ξ⁻¹ + q / 2 * i12HSQK2M ξ 0) / q

/-- Closed parametric form for `K₂` at positive `z = (ξ²-1)/4`. -/
theorem i12HSQK2_closed {ξ : ℝ} (hξ : 1 < ξ) :
    i12HSQK2 ((ξ ^ 2 - 1) / 4) = i12HSQK2Closed ξ := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  rw [i12HSQK2_eq_integral hξ, i12HSQK2Closed, eq_div_iff hq.ne', mul_comm]
  rw [integral_i12HSQKf2_eq hξ, integral_i12HSQK2e_closed hξ, integral_i12HSQK2k_hpl hξ]
  ring

end QED.ThreeLoopD
