/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLBoundary
public import QED.ThreeLoopD.SetDMastersI5C2MPLRegular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite part at the upper endpoint

Every convergent word approaches its endpoint value faster than any power
of the endpoint logarithm grows. We use this to replace each coefficient in
the shuffle polynomial by its endpoint value with an error tending to zero.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private theorem eq_of_hasDerivAt_zero_of_tendsto_zero {F : ℝ → ℂ}
    (hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 y)
    (ht : Tendsto F (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : x ∈ Ioo 0 1) : F x = 0 := by
  have hconst : ∀ y ∈ Ioo (0 : ℝ) 1, F y = F x := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using (hconst y hy).symm

theorem iterated_one_singleton {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    iterated s [.one] x = (Real.log (1 - x) : ℂ) := by
  apply sub_eq_zero.mp
  apply eq_of_hasDerivAt_zero_of_tendsto_zero (F :=
    fun v => iterated s [.one] v - (Real.log (1 - v) : ℂ)) ?_ ?_ hx
  · intro y hy
    have d := hasDerivAt_iterated_cons hs hy .one []
    rw [iterated_nil, mul_one] at d
    have h := (((hasDerivAt_id y).const_sub 1).log (sub_pos.mpr hy.2).ne').ofReal_comp
    apply (d.sub h).congr_deriv
    simp only [kernel, position, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    have h0 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
    simp only [id_eq]
    rw [show y - 1 = -(1 - y) by ring, inv_neg]
    ring
  · have h := tendsto_iterated_zero hs (w := [.one]) (by decide)
    have ht : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => Real.log (1 - x)) 0 :=
        (continuousAt_const.sub continuousAt_id).log (by simp)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Complex.ofReal_zero, sub_zero] using h.sub (Filter.tendsto_ofReal_iff.2 ht)

private theorem norm_kernel_bdd_at_one {s : ℝ} (hs : s ∈ Ioo 0 1) {a : I5C2Pole}
    (ha : a ≠ .one) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (1 / 2 : ℝ) 1, ‖kernel s a t‖ ≤ B := by
  have hc : ContinuousOn (kernel s a) (Icc (1 / 2 : ℝ) 1) := by
    unfold kernel
    refine (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ ?_
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · change ((1 : ℝ) : ℂ) - position s a ≠ 0
      rw [Complex.ofReal_one]
      exact sub_ne_zero.mpr (position_ne_one hs ha).symm
    · exact sub_position_ne_zero hs ⟨by linarith [ht.1], ht1⟩ a
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩

private theorem integral_i5EndpointWeight (x : ℝ) :
    (∫ t in x..1, (1 - t) ^ (-(1 / 2) : ℝ)) = 2 * (1 - x) ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2) : ℝ)),
    sub_self, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

private theorem intervalIntegrable_i5EndpointWeight (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) volume x 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := 1 - x) (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
  simpa using h.symm

private theorem norm_iterated_sub_one_le {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) (hw : ∀ u, w ≠ .one :: u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico (1 / 2 : ℝ) 1,
      ‖iterated s w x - iterated s w 1‖ ≤ C * (1 - x) ^ (1 / 2 : ℝ) := by
  cases w with
  | nil => exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | cons a w =>
    have ha : a ≠ .one := fun h => hw w (by rw [h])
    by_cases hz : AllZero ((a :: w).map shadow)
    · refine ⟨2, by norm_num, fun x hx => ?_⟩
      have hn : 0 < (a :: w).length := by simp
      have hx0 : 0 < x := by linarith [hx.1]
      rw [iterated_of_allZero hz, iterated_of_allZero hz, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, hpl_of_allZero hz, hpl_of_allZero hz,
        List.length_map, Real.log_one, zero_pow hn.ne', zero_div, sub_zero,
        abs_div, abs_pow, Nat.abs_cast]
      have hlog := abs_log_le_one hx
      have hlog' : |Real.log x| ≤ 2 * (1 - x) := by
        rw [abs_of_nonpos (Real.log_nonpos hx0.le hx.2.le), ← Real.log_inv]
        calc
          _ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
          _ = (1 - x) / x := by field_simp
          _ ≤ _ := (div_le_iff₀ hx0).2 (by nlinarith [hx.1, hx.2])
      have hpow : |Real.log x| ^ (a :: w).length ≤ |Real.log x| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg _) hlog (show 1 ≤ (a :: w).length by omega)
      have hsqrt : 1 - x ≤ (1 - x) ^ (1 / 2 : ℝ) := by
        calc
          1 - x = (1 - x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2)
            (by linarith [hx.1]) (by norm_num)
      have hd : |Real.log x| ^ (a :: w).length / ((a :: w).length.factorial : ℝ) ≤
          |Real.log x| ^ (a :: w).length :=
        div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))
      exact hd.trans (hpow.trans (hlog'.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))))
    · obtain ⟨B, hB, hK⟩ := norm_kernel_bdd_at_one hs ha
      obtain ⟨D, hD, hH⟩ := abs_hpl_le_one_sub_rpow (w.map shadow) (ε := 1 / 2) (by norm_num)
      let K := B * (normFactor s ^ w.length * D)
      have hF : 0 ≤ normFactor s := (by norm_num : (0 : ℝ) ≤ 2).trans (normFactor_ge_two hs)
      have hK0 : 0 ≤ K := mul_nonneg hB (mul_nonneg (pow_nonneg hF _) hD)
      refine ⟨K * 2, by positivity, fun x hx => ?_⟩
      have hx0 : 0 < x := by linarith [hx.1]
      let f := fun t => kernel s a t * iterated s w t
      have h0 := intervalIntegrable_iterated_cons hs ⟨hx0, hx.2⟩ hz
      have h1 := intervalIntegrable_iterated_cons_one hs ha hz
      have h' : IntervalIntegrable f volume x 1 := h0.symm.trans h1
      have he := intervalIntegral.integral_add_adjacent_intervals h0 h'
      rw [congrFun (iterated_cons_of_not_allZero hz s) x,
        congrFun (iterated_cons_of_not_allZero hz s) 1]
      change ‖(∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..1, f t‖ ≤ _
      rw [← he, sub_add_cancel_left, norm_neg]
      have hdom : IntervalIntegrable (fun t : ℝ => K * (1 - t) ^ (-(1 / 2) : ℝ)) volume x 1 :=
        (intervalIntegrable_i5EndpointWeight x).const_mul K
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le] at hdom
      have hb : ∀ t ∈ Ioo x 1, ‖f t‖ ≤ K * (1 - t) ^ (-(1 / 2) : ℝ) := by
        intro t ht
        have ht' : t ∈ Ico (1 / 2 : ℝ) 1 := ⟨hx.1.trans ht.1.le, ht.2⟩
        have ht'' : t ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans ht.1, ht.2⟩
        unfold f K
        rw [norm_mul, mul_assoc]
        apply mul_le_mul (hK t ⟨ht'.1, ht.2.le⟩) _ (norm_nonneg _) hB
        rw [mul_assoc]
        exact (norm_iterated_le hs ht'' w).trans <|
          mul_le_mul_of_nonneg_left (hH t ht') (pow_nonneg hF _)
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
      calc
        _ ≤ ∫ t in Ioo x 1, K * (1 - t) ^ (-(1 / 2) : ℝ) :=
          MeasureTheory.norm_integral_le_of_norm_le hdom
            ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hb))
        _ = _ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le,
            intervalIntegral.integral_const_mul, integral_i5EndpointWeight x]
          ring

private theorem tendsto_log_pow_mul_rpow_half (n : ℕ) :
    Tendsto (fun t : ℝ => Real.log t ^ n * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [pow_zero, one_mul] using
      (tendsto_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num))
  have hr : 0 < (1 / 2 : ℝ) / n := by positivity
  have h := (tendsto_log_mul_rpow_nhdsGT_zero hr).pow n
  rw [zero_pow hn.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 / 2 : ℝ) / n)) n,
    ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity)]

private theorem tendsto_endpoint_log_bound (n : ℕ) (C : ℝ) :
    Tendsto (fun x : ℝ => C * |Real.log (1 - x) ^ n * (1 - x) ^ (1 / 2 : ℝ)|)
      (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt (fun x : ℝ => 1 - x) 1 :=
        continuousAt_const.sub continuousAt_id
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa only [sub_self] using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
  simpa [Function.comp_def] using ((tendsto_log_pow_mul_rpow_half n).comp h).abs.const_mul C

private theorem tendsto_iterated_log_pow_mul_sub_one {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) (hw : ∀ u, w ≠ .one :: u) (n : ℕ) :
    Tendsto (fun x => iterated s [.one] x ^ n * (iterated s w x - iterated s w 1))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, -, h⟩ := norm_iterated_sub_one_le hs w hw
  refine squeeze_zero_norm' ?_ (tendsto_endpoint_log_bound n C)
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [iterated_one_singleton hs ⟨hx0, hx.2⟩, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)]
  calc
    _ ≤ |Real.log (1 - x)| ^ n * (C * (1 - x) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (h x ⟨hx.1.le, hx.2⟩) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by ring

/-- Substituting convergent endpoint values into the shuffle polynomial changes a
word by a function tending to zero at the endpoint. -/
theorem tendsto_iterated_sub_endpointPolynomial {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    Tendsto (fun x => iterated s w x -
      evalEndpointTerms (iterated s [.one] x) (fun u => iterated s u 1) (endpointTerms w))
      (𝓝[<] 1) (𝓝 0) := by
  have hL : ∀ (L : List EndpointTerm), (∀ p ∈ L, ∀ u, p.2.2 ≠ .one :: u) →
      Tendsto (fun x =>
        evalEndpointTerms (iterated s [.one] x) (fun u => iterated s u x) L -
        evalEndpointTerms (iterated s [.one] x) (fun u => iterated s u 1) L)
        (𝓝[<] 1) (𝓝 0) := by
    intro L
    induction L with
    | nil =>
      intro _
      change Tendsto (fun _ : ℝ => (0 : ℂ) - 0) (𝓝[<] 1) (𝓝 0)
      rw [sub_self]
      exact tendsto_const_nhds
    | cons p L ih =>
      intro h
      have hp := tendsto_iterated_log_pow_mul_sub_one hs p.2.2
        (h p (List.mem_cons_self ..)) p.1
      have ht := (hp.const_mul (p.2.1 : ℂ)).add
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
      rw [mul_zero, add_zero] at ht
      apply ht.congr'
      filter_upwards [] with x
      simp only [evalEndpointTerms, List.map_cons, List.sum_cons]
      ring
  apply (hL (endpointTerms w) (fun p hp => endpointTerms_convergent w hp)).congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [evalEndpointTerms_endpointTerms w hs hx]

end QED.ThreeLoopD.I5C2Pole
