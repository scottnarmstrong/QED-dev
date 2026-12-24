/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPolylog
import QED.ThreeLoopE.SetEMastersI4P1OuterInversion
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteDilog
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteTrilog
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues
import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import QED.ThreeLoopE.SetEMastersI4P1OuterLogFinite

/-!
# Set (e), master I₄: the real trilogarithm on the whole line

Above one the real part of the trilogarithm is given by inversion. With
this convention the scale integrals have one formula in all four outer
sectors. The finite parts at the start of an interval are recorded for
an argument `t ^ n * U t` with `U` differentiable and nonzero at zero.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.TwoLoop.UnitXClose QED.Polylog

namespace QED.ThreeLoopE

/-- The real part of the trilogarithm, with inversion for arguments above one. -/
noncomputable def i4RealTrilog (x : ℝ) : ℝ :=
  if x ≤ 1 then i4Trilog x else i4Trilog (1 / x) - log x ^ 3 / 6 + π ^ 2 / 3 * log x

theorem i4_hasDerivAt_real_trilog {x : ℝ} (h1 : x ≠ 1) (h0 : x ≠ 0) :
    HasDerivAt i4RealTrilog (i4RealDilog x / x) x := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [i4RealDilog, ite_eq_left h]
    refine (i4_hasDerivAt_trilog_of_ne h h0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [i4RealTrilog, ite_eq_left (mem_Iio.mp ht).le]
  · have hx : 0 < x := zero_lt_one.trans h
    have hi : 1 / x < 1 := (div_lt_one hx).2 h
    have hi0 : 1 / x ≠ 0 := (div_pos zero_lt_one hx).ne'
    have hD := (i4_hasDerivAt_trilog_of_ne hi hi0).comp x
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) h0)
    have hl := hasDerivAt_log h0
    have H := (hD.sub ((hl.pow 3).div_const 6)).add (hl.const_mul (π ^ 2 / 3))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have hv := i4_outer_dilog_inv_pos h
      rw [show i4RealDilog (1 / x) = dilogI (1 / x) by rw [i4RealDilog, ite_eq_left hi]] at hv
      rw [eq_sub_of_add_eq hv]
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds h] with t ht
      rw [i4RealTrilog, ite_eq_right (not_le.mpr (mem_Ioi.mp ht))]
      rfl

theorem i4_real_trilog_zero : i4RealTrilog 0 = 0 := by
  rw [i4RealTrilog, ite_eq_left zero_le_one, i4Trilog_zero]

theorem i4_real_trilog_one : i4RealTrilog 1 = zeta3 := by
  rw [i4RealTrilog, ite_eq_left le_rfl, i4_outer_trilog_at_one]

theorem i4_real_trilog_neg_one : i4RealTrilog (-1) = -(3 / 4) * zeta3 := by
  rw [i4RealTrilog, ite_eq_left (by norm_num), i4_outer_trilog_at_neg_one]

/-- Finite part of the dilogarithm of an argument of order `n` and leading unit `v`. -/
noncomputable def i4P2DilogFinite (n : ℤ) (v : ℝ) : ℝ :=
  if n < 0 then (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) - log v ^ 2 / 2
  else i4RealDilog (0 ^ n * v)

/-- Finite part of the real trilogarithm of an argument of order `n` and leading unit `v`. -/
noncomputable def i4P2TrilogFinite (n : ℤ) (v : ℝ) : ℝ :=
  if n < 0 then (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) * log v - log v ^ 3 / 6
  else i4RealTrilog (0 ^ n * v)

section Expansion

variable {n : ℤ} {U : ℝ → ℝ} (h0 : U 0 ≠ 0) (hd : DifferentiableAt ℝ U 0)

private theorem i4_p2_factor_regular (hn : 0 ≤ n) (hu : DifferentiableAt ℝ U 0) :
    DifferentiableAt ℝ (fun t => t ^ n * U t) 0 :=
  (differentiableAt_zpow.mpr (Or.inr hn)).mul hu

private theorem i4_p2_factor_reciprocal (hn : n < 0) (h0 : U 0 ≠ 0)
    (hu : DifferentiableAt ℝ U 0) :
    DifferentiableAt ℝ (fun t => t ^ (-n) / U t) 0 ∧ (0 : ℝ) ^ (-n) / U 0 = 0 := by
  refine ⟨(differentiableAt_zpow.mpr (Or.inr (neg_nonneg.mpr hn.le))).div hu h0, ?_⟩
  rw [zero_zpow _ (neg_ne_zero.mpr hn.ne), zero_div]

private theorem i4_p2_factor_inv (n : ℤ) (U : ℝ → ℝ) (t : ℝ) :
    t ^ (-n) / U t = 1 / (t ^ n * U t) := by
  rw [zpow_neg, div_eq_mul_inv, one_div, mul_inv_rev, mul_comm]

include h0 hd

theorem i4_p2_log_unit_expansion :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => log (t ^ n * U t)) (C (log (U 0)) + C (n : ℝ) * X) := by
  have H := i4_outer_log_expansion_add (i4_outer_log_expansion_of_differentiable (hd.log h0))
    (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_log (𝓝[>] 0)) (n : ℝ))
  refine i4_outer_log_expansion_congr H ?_
  have hU : ∀ᶠ t in 𝓝[>] 0, U t ≠ 0 :=
    (hd.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hU] with t (ht : 0 < t) hUt
  rw [log_mul (zpow_ne_zero _ ht.ne') hUt, log_zpow, add_comm]

omit h0 in
private theorem i4_p2_factor_sign_pos (hp : 0 < U 0) : ∀ᶠ t in 𝓝[>] 0, 0 < U t :=
  (hd.continuousAt.eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds

omit h0 in
private theorem i4_p2_factor_sign_neg (hp : U 0 < 0) : ∀ᶠ t in 𝓝[>] 0, U t < 0 :=
  (hd.continuousAt.eventually (Iio_mem_nhds hp)).filter_mono nhdsWithin_le_nhds

private theorem i4_p2_factor_large (hn : n < 0) (hp : 0 < U 0) :
    ∀ᶠ t in 𝓝[>] 0, 1 < t ^ n * U t := by
  obtain ⟨hg, hg0⟩ := i4_p2_factor_reciprocal hn h0 hd
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-n) / U t < 1 :=
    (hg.continuousAt.eventually (Iio_mem_nhds (show (0 : ℝ) ^ (-n) / U 0 < 1 by
      rw [hg0]; norm_num))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, i4_p2_factor_sign_pos hd hp, hv] with t (ht : 0 < t) hU h
  have hq : 0 < t ^ n * U t := mul_pos (zpow_pos ht _) hU
  rw [i4_p2_factor_inv, div_lt_one hq] at h
  exact h

theorem i4_p2_dilog_unit_expansion {P : Polynomial ℝ}
    (hL : I4OuterLogExpansion (𝓝[>] 0) (fun t => log (1 - t ^ n * U t)) P) :
    ∃ Q : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealDilog (t ^ n * U t)) Q ∧
      Q.coeff 0 = i4P2DilogFinite n (U 0) := by
  have hlog := i4_p2_log_unit_expansion (n := n) h0 hd
  by_cases hn : n < 0
  · obtain ⟨hg, hg0⟩ := i4_p2_factor_reciprocal hn h0 hd
    rw [i4P2DilogFinite, ite_eq_left hn]
    by_cases hpos : 0 < U 0
    · refine ⟨_, i4_outer_dilog_expansion_large_pos hg hg0 ?_ hlog, ?_⟩
      · filter_upwards [i4_p2_factor_large h0 hd hn hpos] with t ht
        exact ⟨ht, i4_p2_factor_inv n U t⟩
      · rw [ite_eq_left hpos]
        simp [i4_outer_pow_coeff_zero, mul_coeff_zero]
        ring
    · have hneg := lt_of_le_of_ne (not_lt.mp hpos) h0
      refine ⟨_, i4_outer_dilog_expansion_large_neg hg hg0 ?_ hlog, ?_⟩
      · filter_upwards [self_mem_nhdsWithin, i4_p2_factor_sign_neg hd hneg]
          with t (ht : 0 < t) hU
        exact ⟨mul_neg_of_pos_of_neg (zpow_pos ht _) hU, i4_p2_factor_inv n U t⟩
      · rw [ite_eq_right hpos]
        simp [i4_outer_pow_coeff_zero, mul_coeff_zero]
        ring
  · have hg := i4_p2_factor_regular (not_lt.mp hn) hd
    rw [i4P2DilogFinite, ite_eq_right hn]
    by_cases h1 : (0 : ℝ) ^ n * U 0 = 1
    · refine ⟨_, i4_outer_dilog_expansion_one hg h1 hL, ?_⟩
      rw [h1, i4_outer_real_dilog_at_one, coeff_C_zero]
    · exact ⟨_, i4_outer_dilog_expansion_regular hg h1, coeff_C_zero⟩

private theorem i4_p2_trilog_below (hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * U t < 1) :
    ∃ Q : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealTrilog (t ^ n * U t)) Q ∧
      Q.coeff 0 = i4P2TrilogFinite n (U 0) := by
  have hlog := i4_p2_log_unit_expansion (n := n) h0 hd
  have he : (fun t => i4Trilog (t ^ n * U t)) =ᶠ[𝓝[>] 0]
      fun t => i4RealTrilog (t ^ n * U t) := by
    filter_upwards [hlt] with t ht
    rw [i4RealTrilog, ite_eq_left ht.le]
  by_cases hn : n < 0
  · obtain ⟨hg, hg0⟩ := i4_p2_factor_reciprocal hn h0 hd
    have hpos : ¬0 < U 0 := by
      intro hp
      obtain ⟨t, ht, ht'⟩ := (hlt.and (i4_p2_factor_large h0 hd hn hp)).exists
      exact (ht.trans ht').false
    have hneg := lt_of_le_of_ne (not_lt.mp hpos) h0
    refine ⟨_, i4_outer_log_expansion_congr
      (i4_outer_trilog_expansion_large_neg hg hg0 ?_ hlog) he, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, i4_p2_factor_sign_neg hd hneg]
        with t (ht : 0 < t) hU
      exact ⟨mul_neg_of_pos_of_neg (zpow_pos ht _) hU, i4_p2_factor_inv n U t⟩
    · rw [i4P2TrilogFinite, ite_eq_left hn, ite_eq_right hpos]
      simp [i4_outer_pow_coeff_zero, mul_coeff_zero]
      ring
  · have hg := i4_p2_factor_regular (not_lt.mp hn) hd
    rw [i4P2TrilogFinite, ite_eq_right hn]
    by_cases h1 : (0 : ℝ) ^ n * U 0 = 1
    · refine ⟨_, i4_outer_log_expansion_congr (i4_outer_trilog_expansion_one hg h1 hlt) he, ?_⟩
      rw [h1, i4_real_trilog_one, coeff_C_zero]
    · have hle : (0 : ℝ) ^ n * U 0 ≤ 1 :=
        le_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hlt.mono fun _ h => h.le)
      refine ⟨_, i4_outer_log_expansion_congr
        (i4_outer_trilog_expansion_regular hg (lt_of_le_of_ne hle h1)) he, ?_⟩
      rw [i4RealTrilog, ite_eq_left hle, coeff_C_zero]

private theorem i4_p2_trilog_above (hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < t ^ n * U t) :
    ∃ Q : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealTrilog (t ^ n * U t)) Q ∧
      Q.coeff 0 = i4P2TrilogFinite n (U 0) := by
  have hlog := i4_p2_log_unit_expansion (n := n) h0 hd
  have hn : n ≤ 0 := by
    by_contra! hn
    have hg := i4_p2_factor_regular hn.le hd
    have h := ge_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hgt.mono fun _ h => h.le)
    rw [zero_zpow _ hn.ne', zero_mul] at h
    exact absurd h (by norm_num)
  have hpos : 0 < U 0 := by
    by_contra! hp
    have hU := i4_p2_factor_sign_neg hd (lt_of_le_of_ne hp h0)
    have ht0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hUt, htg⟩ := (ht0.and (hU.and hgt)).exists
    linarith [mul_neg_of_pos_of_neg (zpow_pos ht n) hUt]
  have hdi : DifferentiableAt ℝ (fun t => (U t)⁻¹) 0 := hd.inv h0
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-n) * (U t)⁻¹ < 1 := by
    filter_upwards [hgt] with t ht
    rw [← div_eq_mul_inv, i4_p2_factor_inv]
    exact (div_lt_one (zero_lt_one.trans ht)).2 ht
  obtain ⟨Q, hQ, hQ0⟩ := i4_p2_trilog_below (n := -n) (U := fun t => (U t)⁻¹)
    (inv_ne_zero h0) hdi hlt
  refine ⟨Q - C (1 / 6) * (C (log (U 0)) + C (n : ℝ) * X) ^ 3 +
    C (π ^ 2 / 3) * (C (log (U 0)) + C (n : ℝ) * X), ?_, ?_⟩
  · refine i4_outer_log_expansion_congr (i4_outer_log_expansion_add (i4_outer_log_expansion_sub hQ
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hlog 3) (1 / 6)))
      (i4_outer_log_expansion_mul_const hlog (π ^ 2 / 3))) ?_
    filter_upwards [hgt, hlt] with t ht hi
    rw [show i4RealTrilog (t ^ n * U t) = _ from ite_eq_right (not_le.mpr ht),
      show i4RealTrilog (t ^ (-n) * (U t)⁻¹) = _ from ite_eq_left hi.le, ← div_eq_mul_inv,
      i4_p2_factor_inv]
    ring
  · have hc : (Q - C (1 / 6) * (C (log (U 0)) + C (n : ℝ) * X) ^ 3 +
        C (π ^ 2 / 3) * (C (log (U 0)) + C (n : ℝ) * X)).coeff 0 =
        i4P2TrilogFinite (-n) (U 0)⁻¹ - log (U 0) ^ 3 / 6 + π ^ 2 / 3 * log (U 0) := by
      simp [i4_outer_pow_coeff_zero, mul_coeff_zero, hQ0]
      ring
    rw [hc, i4P2TrilogFinite, ite_eq_right (by omega), i4P2TrilogFinite]
    rcases lt_or_eq_of_le hn with h | h
    · rw [ite_eq_left h, ite_eq_left hpos, zero_zpow _ (by omega), zero_mul, i4_real_trilog_zero]
      ring
    · subst h
      have hge : 1 ≤ U 0 := by
        refine ge_of_tendsto (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hgt.mono fun _ h => ?_)
        simpa only [zpow_zero, one_mul] using h.le
      simp only [neg_zero, zpow_zero, one_mul, lt_irrefl, ite_false]
      rcases hge.eq_or_lt with h | h
      · rw [← h]
        simp
      · rw [show i4RealTrilog (U 0) = _ from ite_eq_right (not_le.mpr h),
          show i4RealTrilog (U 0)⁻¹ = _ from ite_eq_left (inv_le_one_of_one_le₀ hge), one_div]

theorem i4_p2_trilog_unit_expansion
    (hs : (∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * U t < 1) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < t ^ n * U t) :
    ∃ Q : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealTrilog (t ^ n * U t)) Q ∧
      Q.coeff 0 = i4P2TrilogFinite n (U 0) :=
  hs.elim (i4_p2_trilog_below h0 hd) (i4_p2_trilog_above h0 hd)

end Expansion

end QED.ThreeLoopE

end
