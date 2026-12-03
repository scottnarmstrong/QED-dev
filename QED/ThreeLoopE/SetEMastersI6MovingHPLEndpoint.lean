/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLTransport
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regular endpoint of a moving-letter word

The deletion formula extends to a regular right endpoint. If the
deletion exposes a pole at the endpoint, the corresponding coefficient
vanishes there. The quantitative argument limit also permits taking
constant terms after a shuffle expansion.
-/

public section

open Set Real Filter Topology MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopE

private theorem i6_movingHPL_contAt_argument_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (w : List I6MovingLetter) (ha : a ≠ I6MovingLetter.one) :
    ContinuousWithinAt (i6MovingHPL s (a :: w)) (Icc 0 1) 1 := by
  by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
  · rw [i6_movingHPL_allZero hw]
    simp only [List.map_cons]
    exact continuousWithinAt_hpl_one (by cases a <;> simp_all [I6MovingLetter.fixed]) _
  rw [i6_movingHPL_cons hw]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (i6_movingHPL_integrand_one hs ha hw)
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one])
  rw [uIcc_of_le zero_le_one] at hc
  exact hc 1 ⟨zero_le_one, le_rfl⟩

/-- A word without a leading pole at one has its ordinary endpoint limit. -/
theorem i6_movingHPL_tendsto_argument_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) (hw : w.head? ≠ some I6MovingLetter.one) :
    Tendsto (i6MovingHPL s w) (𝓝[<] 1) (𝓝 (i6MovingHPL s w 1)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    have ha : a ≠ I6MovingLetter.one := by simpa using hw
    exact (i6_movingHPL_contAt_argument_one hs a w ha).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT zero_lt_one)

private theorem i6_moving_wordSum_tendsto_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ws : List (ℝ × List I6MovingLetter))
    (hw : ∀ c ∈ ws, c.2.head? ≠ some I6MovingLetter.one) :
    Tendsto (fun t => i6MovingWordSum s t ws) (𝓝[<] 1) (𝓝 (i6MovingWordSum s 1 ws)) := by
  induction ws with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    obtain ⟨b,w⟩ := c
    exact ((i6_movingHPL_tendsto_argument_one hs w
      (hw (b,w) List.mem_cons_self)).const_mul b).add
      (ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)))

private theorem i6_argument_compl_mul_tendsto {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) :
    Tendsto (fun t => (1 - t) * i6MovingHPL s w t) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨A,hA,h⟩ := abs_hpl_le_one_sub_rpow (w.map I6MovingLetter.fixed)
    (ε := 1 / 2) (by norm_num)
  let C := s⁻¹ ^ w.length * A
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (inv_nonneg.mpr hs.1.le) _) hA
  have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ)) 1 :=
    (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).comp_of_eq
      (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) 1) (sub_self 1)
  have hl := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).const_mul C
  rw [sub_self, zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have h1t := sub_pos.mpr ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1t]
  calc
    _ ≤ (1 - t) * (s⁻¹ ^ w.length * |hpl (w.map I6MovingLetter.fixed) t|) :=
      mul_le_mul_of_nonneg_left ((i6_movingHPL_control hs w).2 t ht') h1t.le
    _ ≤ (1 - t) * (s⁻¹ ^ w.length * (A * (1 - t) ^ (-(1 / 2) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h t ⟨ht.1.le, ht.2⟩)
        (pow_nonneg (inv_nonneg.mpr hs.1.le) _)) h1t.le
    _ = C * (1 - t) ^ (1 / 2 : ℝ) := by
      unfold C
      rw [show (1 - t) * (s⁻¹ ^ w.length * (A * (1 - t) ^ (-(1 / 2) : ℝ))) =
        (s⁻¹ ^ w.length * A) * ((1 - t) ^ (1 : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)) by
          rw [rpow_one]; ring,
        ← rpow_add h1t]
      norm_num

private theorem i6_location_ne_one {s : ℝ} (hs : 0 < s) {a : I6MovingLetter}
    (ha : a ≠ I6MovingLetter.one) : 1 - a.location s ≠ 0 := by
  cases a <;> simp_all [I6MovingLetter.location] <;> positivity

private theorem i6_edge_at_one (s : ℝ) (a : I6MovingLetter) :
    a.edge s 1 = I6MovingLetter.one.pair s a := by
  unfold I6MovingLetter.edge I6MovingLetter.pair I6MovingLetter.kernel
  simp only [I6MovingLetter.velocity, I6MovingLetter.location, zero_sub, div_eq_mul_inv]

private theorem i6_movingTransport_eq_cons (s t : ℝ) (a : I6MovingLetter)
    (w : List I6MovingLetter) :
    i6MovingTransport s t (a :: w) =
      (a.edge s t - a.pair s (w.headD I6MovingLetter.zero)) * i6MovingHPL s w t +
        i6MovingWordSum s t ((i6MovingPairTerms s a w).map fun c => (c.1, a :: c.2)) := by
  simp only [i6MovingTransport, i6MovingPairTerms, i6MovingWordSum]
  ring

private theorem i6_edge_tail_tendsto_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (w : List I6MovingLetter) (ha : a ≠ I6MovingLetter.one) :
    Tendsto (fun t => (a.edge s t - a.pair s (w.headD I6MovingLetter.zero)) *
      i6MovingHPL s w t) (𝓝[<] 1)
      (𝓝 ((I6MovingLetter.one.pair s a - a.pair s (w.headD I6MovingLetter.zero)) *
        i6MovingHPL s w 1)) := by
  have hc : ContinuousAt (fun t => a.edge s t) 1 := by
    unfold I6MovingLetter.edge I6MovingLetter.kernel
    fun_prop (disch := exact i6_location_ne_one hs.1 ha)
  by_cases hw : w.head? = some I6MovingLetter.one
  · have hh : w.headD I6MovingLetter.zero = I6MovingLetter.one := by
      cases w <;> simp_all
    rw [hh, I6MovingLetter.pair_comm s I6MovingLetter.one a, sub_self, zero_mul]
    let e := a.location s
    let v := a.velocity s
    have he : 1 - e ≠ 0 := i6_location_ne_one hs.1 ha
    let f (t : ℝ) := -v / ((t - e) * (1 - e))
    have hf : ContinuousAt f 1 := by
      unfold f
      fun_prop (disch := exact mul_ne_zero he he)
    have h := (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).mul
      (i6_argument_compl_mul_tendsto hs w)
    rw [mul_zero] at h
    apply h.congr'
    have hne : ∀ᶠ t : ℝ in 𝓝[<] 1, t - e ≠ 0 := by
      have hh : IsOpen {t : ℝ | t - e ≠ 0} :=
        isOpen_ne.preimage (by fun_prop : Continuous (fun t : ℝ => t - e))
      exact nhdsWithin_le_nhds (hh.mem_nhds he)
    filter_upwards [hne] with t ht
    rw [← I6MovingLetter.pair_comm s I6MovingLetter.one a, ← i6_edge_at_one s a]
    unfold f
    change (-v / ((t - e) * (1 - e))) * ((1 - t) * i6MovingHPL s w t) =
      (-v * (t - e)⁻¹ - -v * (1 - e)⁻¹) * i6MovingHPL s w t
    field_simp
    ring
  · have h := ((hc.tendsto.sub_const (a.pair s (w.headD I6MovingLetter.zero))).mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).mul (i6_movingHPL_tendsto_argument_one hs w hw)
    rwa [i6_edge_at_one s a] at h

private theorem i6_moving_transport_tendsto_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (w : List I6MovingLetter) (ha : a ≠ I6MovingLetter.one) :
    Tendsto (fun t => i6MovingTransport s t (a :: w)) (𝓝[<] 1)
      (𝓝 (i6MovingWordSum s 1 (i6MovingPairTerms s I6MovingLetter.one (a :: w)))) := by
  have ht := i6_edge_tail_tendsto_one hs a w ha
  have hs' := i6_moving_wordSum_tendsto_one hs
    ((i6MovingPairTerms s a w).map fun c => (c.1, a :: c.2)) (by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      simpa using ha)
  simp_rw [i6_movingTransport_eq_cons]
  exact ht.add hs'

/-- The deletion formula for the share derivative at a regular right endpoint. -/
theorem i6_movingHPL_hasDerivAt_share_endpoint (w : List I6MovingLetter) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hw : w.head? ≠ some I6MovingLetter.one) :
    HasDerivAt (fun s => i6MovingHPL s w 1)
      (i6MovingWordSum s 1 (i6MovingPairTerms s I6MovingLetter.one w)) s := by
  cases w with
  | nil => exact hasDerivAt_const _ _
  | cons a w =>
    have ha : a ≠ I6MovingLetter.one := by simpa using hw
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hD := i6_movingHPLD_tendsto_argument_one hs' a w ha
    have hT := i6_moving_transport_tendsto_one hs' a w ha
    have he : (fun t => i6MovingHPLD s (a :: w) t) =ᶠ[𝓝[<] 1]
        fun t => i6MovingTransport s t (a :: w) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact i6_movingHPLD_eq_transport hs ht (a :: w)
    have hv := tendsto_nhds_unique (hD.congr' he) hT
    exact (i6_movingHPL_hasDerivAt_share (a :: w) hs ⟨zero_lt_one, le_rfl⟩
      (fun _ => hw)).congr_deriv hv


private theorem i6_integral_arg_compl_rpow (x : ℝ) :
    IntervalIntegrable (fun t => (1 - t) ^ (-(1 / 2) : ℝ)) volume x 1 ∧
      (∫ t in x..1, (1 - t) ^ (-(1 / 2) : ℝ)) = 2 * (1 - x) ^ (1 / 2 : ℝ) := by
  have he := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x)
    (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
  have hi : IntervalIntegrable (fun t => (1 - t) ^ (-(1 / 2) : ℝ)) volume x 1 := by
    simpa only [sub_sub_cancel, sub_zero] using he.symm
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2) : ℝ)),
    sub_self, integral_rpow (Or.inl (by norm_num))]
  norm_num [zero_rpow]
  ring

/-- A regular right-endpoint word differs from its value there by at most a square-root bound. -/
theorem i6_movingHPL_remainder_bound {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) (hw : w.head? ≠ some I6MovingLetter.one) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      |i6MovingHPL s w t - i6MovingHPL s w 1| ≤ C * (1 - t) ^ (1 / 2 : ℝ) := by
  cases w with
  | nil => exact ⟨0, le_rfl, by simp [i6MovingHPL]⟩
  | cons a w =>
    have ha : a ≠ I6MovingLetter.one := by simpa using hw
    have haf : a.fixed ≠ Letter.one := by cases a <;> simp_all [I6MovingLetter.fixed]
    obtain ⟨C,hC,h⟩ := abs_hpl_le_one_sub_rpow (w.map I6MovingLetter.fixed)
      (ε := 1 / 2) (by norm_num)
    let K := 2 * s⁻¹ * (s⁻¹ ^ w.length * C)
    have hK : 0 ≤ K := by unfold K; have := hs.1; positivity
    refine ⟨2 * K, by positivity, fun t ht => ?_⟩
    let f (z : ℝ) := a.kernel s z * i6MovingHPL s w z
    have ht0 : 0 < t := by linarith [ht.1]
    have hi0 := i6_integral_arg_compl_rpow t
    have hb (z : ℝ) (hz : z ∈ Ioo t 1) : |f z| ≤ K * (1 - z) ^ (-(1 / 2) : ℝ) := by
      have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans hz.1, hz.2⟩
      have hz1 : z ∈ Ico (1 / 2 : ℝ) 1 := ⟨ht.1.trans hz.1.le, hz.2⟩
      have hk := i6_kernel_majorant hs hz' a
      have hkm := i6_fixedKernel_nonneg a.fixed hz'
      have hkc := abs_kernel_le_two haf hz1
      rw [abs_of_nonneg hkm] at hkc
      have he := (i6_movingHPL_control hs w).2 z hz'
      have hk' : |a.kernel s z| ≤ 2 * s⁻¹ := by
        exact hk.trans (by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hkc (inv_nonneg.mpr hs.1.le))
      have hf' := he.trans (mul_le_mul_of_nonneg_left (h z hz1)
        (pow_nonneg (inv_nonneg.mpr hs.1.le) _))
      unfold f K
      rw [abs_mul]
      exact (mul_le_mul hk' hf' (abs_nonneg _) (by have := hs.1; positivity)).trans_eq (by ring)
    have hci : ContinuousOn f (Ioo t 1) :=
      ((i6_movingKernel_cont hs.1 a).mul (i6_movingHPL_control hs w).1).mono
        fun z hz => ⟨ht0.trans hz.1, hz.2⟩
    have hiD := hi0.1.const_mul K
    have hi : IntervalIntegrable f volume t 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le] at hiD ⊢
      apply hiD.mono' (hci.aestronglyMeasurable measurableSet_Ioo)
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
        (Real.norm_eq_abs _).trans_le (hb z hz)
    have hc : ContinuousOn (i6MovingHPL s (a :: w)) (Icc t 1) := by
      intro z hz
      rcases eq_or_lt_of_le hz.2 with rfl | hz1
      · exact (i6_movingHPL_contAt_argument_one hs a w ha).mono
          fun z hz => ⟨ht0.le.trans hz.1, hz.2⟩
      · exact (i6_movingHPL_hasDerivAt_argument hs ⟨ht0.trans_le hz.1, hz1⟩ a w)
          |>.continuousAt.continuousWithinAt
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hc
      (fun z hz => i6_movingHPL_hasDerivAt_argument hs ⟨ht0.trans hz.1, hz.2⟩ a w) hi
    rw [abs_sub_comm, ← hv]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.2.le).trans ?_
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le hi.abs hiD hb
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, hi0.2]
    ring

/-- A logarithm power times the remainder of an admissible word tends to zero. -/
theorem i6_movingHPL_log_remainder {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) (hw : w.head? ≠ some I6MovingLetter.one) (n : ℕ) :
    Tendsto (fun t => log (1 - t) ^ n * (i6MovingHPL s w t - i6MovingHPL s w 1))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := i6_movingHPL_remainder_bound hs w hw
  obtain ⟨A,hA,hA'⟩ := abs_log_pow_le n (δ := 1 / 4) (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ (1 / 4 : ℝ)) 1 :=
    (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).comp_of_eq
      (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) 1) (sub_self 1)
  have hl := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).const_mul (A*C)
  rw [sub_self, zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
  have ht1 := sub_pos.mpr ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hv := mul_le_mul (hA' (1 - t) ⟨ht1, by linarith [ht.1]⟩)
    (h t ⟨ht.1.le,ht.2⟩) (abs_nonneg _) (mul_nonneg hA (rpow_nonneg ht1.le _))
  refine hv.trans_eq ?_
  rw [mul_mul_mul_comm, ← rpow_add ht1]
  norm_num

end QED.ThreeLoopE
