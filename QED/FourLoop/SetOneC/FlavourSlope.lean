/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.FlavourSum

/-!
# Group I(c): regularity of the two-loop density at fixed fermion regulators

`slopeStatement_of` proves that `FlavourStatement` and `UnitBoundStatement` imply
`SlopeStatement`; `slopeStatement_of_unitBound` uses the proved `flavourStatement`.

By `FlavourStatement` the density at the regulators is `piece 1 + c₁ piece x + c₂ piece y`, where
`piece x` is `unitDensity` rescaled to the squared mass `x`, plus the mismatch of the mass
counterterms: the copies carry the counterterm of the electron and not their own. The rescaled part
is estimated by integrating the bounds of `UnitBoundStatement` in `s`, and the mismatch by a direct
estimate of `massShare`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.ChainProof.SetAKS QED.WickModel QED.OrderNine

namespace QED.FourLoop.DressedLoop.Flavour

noncomputable section

/-! ### Integrals with a parameter -/

/-- An integral over `[0, 1]` of a continuous function is continuous in the parameters. -/
theorem continuousOn_param {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {S : Set Y}
    {φ : Y → ℝ → ℝ} (h : ContinuousOn (Function.uncurry φ) (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun p => ∫ t in (0 : ℝ)..1, φ p t) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (Function.uncurry fun (p : S) (t : ℝ) =>
      φ p (projIcc (0 : ℝ) 1 zero_le_one t)) :=
    h.comp_continuous (f := fun q : S × ℝ => ((q.1 : Y), (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ)))
      (by fun_prop) fun q => ⟨q.1.2, (projIcc (0 : ℝ) 1 zero_le_one q.2).2⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hc 0 1).congr fun p => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [projIcc_of_mem zero_le_one ht]

/-! ### The mass counterterm -/

/-- The derivative of `massShare`. -/
def shareSlope (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * u) ^ 2

variable {u s t x : ℝ}

theorem share_denom_ge {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmu : m ≤ u) (ht : t ∈ Icc (0 : ℝ) 1) :
    m / 2 ≤ t ^ 2 + (1 - t) * u := by
  have h1 : (1 - t) * m ≤ (1 - t) * u := mul_le_mul_of_nonneg_left hmu (by linarith [ht.2])
  have h2 : t ^ 2 * m ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) hm1
  nlinarith [mul_nonneg hm0 (sq_nonneg (t - 1 / 2))]

theorem share_denom_pos (hu : 0 < u) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < t ^ 2 + (1 - t) * u := by
  have h := share_denom_ge (m := min 1 u) (by positivity) (min_le_left _ _) (min_le_right _ _) ht
  have : 0 < min 1 u := lt_min one_pos hu
  linarith

theorem continuousOn_shareSlope : ContinuousOn shareSlope (Ioi 0) := by
  refine continuousOn_param (φ := fun u t =>
    -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * u) ^ 2) ?_
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
    (pow_pos (share_denom_pos hp.1 hp.2) 2).ne'

theorem share_int (hu : 0 < u) :
    IntervalIntegrable (fun t => (1 - t ^ 2) / (t ^ 2 + (1 - t) * u)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (share_denom_pos hu ht).ne'

theorem shareSlope_int (hu : 0 < u) : IntervalIntegrable
    (fun t => -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * u) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht =>
    (pow_pos (share_denom_pos hu ht) 2).ne'

theorem hasDerivAt_massShare (hu : 0 < u) : HasDerivAt massShare (shareSlope u) u := by
  set m := min 1 (u / 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hball : ∀ v ∈ Metric.ball u (u / 2), m ≤ v ∧ 0 < v := by
    intro v hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    have : m ≤ u / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v t => (1 - t ^ 2) / (t ^ 2 + (1 - t) * v))
    (F' := fun v t => -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * v) ^ 2)
    (bound := fun _ => 1 / (m / 2) ^ 2) (Metric.ball_mem_nhds u (half_pos hu)) ?_
    (share_int hu) ?_ ?_ (by simp) ?_).2
  · filter_upwards [lt_mem_nhds hu] with v hv
    exact (share_int hv).def'.aestronglyMeasurable
  · exact (shareSlope_int hu).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht v hv => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hd := share_denom_ge hm0.le (min_le_left _ _) (hball v hv).1 ht'
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg h2 h1),
      abs_of_nonneg (sq_nonneg _)]
    refine div_le_div₀ zero_le_one ?_ (by positivity) (by gcongr)
    exact (mul_le_mul (by nlinarith) (by linarith [ht.1]) h1 zero_le_one).trans_eq (one_mul 1)
  · refine Eventually.of_forall fun t ht v hv => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hd := share_denom_pos (hball v hv).2 ⟨ht.1.le, ht.2⟩
    have h1 : HasDerivAt (fun v : ℝ => t ^ 2 + (1 - t) * v) (1 - t) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - t)).const_add (t ^ 2)
    convert (hasDerivAt_const v (1 - t ^ 2)).div h1 hd.ne' using 1
    ring

theorem massShare_tendsto : Tendsto massShare atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ => 2 / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with u hu
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 / u)
    (f := fun t => (1 - t ^ 2) / (t ^ 2 + (1 - t) * u)) fun t ht => ?_
  · simpa [massShare] using h
  · rw [uIoc_of_le zero_le_one] at ht
    have hd := share_denom_pos hu ⟨ht.1.le, ht.2⟩
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ hd hu]
    have h3 : 0 ≤ (1 - t) * u * (1 - t) := by positivity
    nlinarith [sq_nonneg t]

/-! ### The mismatch of the mass counterterms -/

/-- The mass counterterm of a copy of squared mass `x`, minus the one of the electron. -/
def mismatch (x u : ℝ) : ℝ := massShare (u / x) / x - massShare u

/-- The derivative of `mismatch` in `u`. -/
def mismatchSlope (x u : ℝ) : ℝ := shareSlope (u / x) / x ^ 2 - shareSlope u

theorem hasDerivAt_mismatch (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (mismatch x) (mismatchSlope x u) u := by
  have h1 : HasDerivAt (fun v : ℝ => v / x) (1 / x) u := (hasDerivAt_id u).div_const x
  have h2 := ((hasDerivAt_massShare (div_pos hu hx)).comp u h1).div_const x
  refine (h2.sub (hasDerivAt_massShare hu)).congr_deriv ?_
  rw [mismatchSlope]
  ring

theorem mismatch_tendsto (hx : 0 < x) : Tendsto (mismatch x) atTop (𝓝 0) := by
  have h := ((massShare_tendsto.comp (tendsto_id.atTop_div_const hx)).div_const x).sub
    massShare_tendsto
  have e : mismatch x = fun u => massShare (u / x) / x - massShare u := rfl
  rw [e]
  simpa [Function.comp_def] using h

theorem continuousOn_mismatchSlope (hx : 0 < x) : ContinuousOn (mismatchSlope x) (Ioi 0) := by
  refine ContinuousOn.sub (ContinuousOn.div_const (continuousOn_shareSlope.comp
    (by fun_prop) fun v hv => div_pos hv hx) _) continuousOn_shareSlope

theorem mismatch_point {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 1 ≤ x) (hu : 0 < u)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |-((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * (u / x)) ^ 2 / x ^ 2 -
      -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * u) ^ 2| ≤
      4 * (x - 1) * u ^ (-2 - β) * (1 - t) ^ (-β) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hx0 : 0 < x := by linarith
  set w := 1 - t with hw
  have hw0 : 0 < w := by linarith
  set Q := t ^ 2 + w * u with hQ
  set P := x * t ^ 2 + w * u with hP
  have hwu : 0 < w * u := by positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have hQ0 : 0 < Q := by positivity
  have hPQ : Q ≤ P := by rw [hQ, hP]; nlinarith
  have hP0 : 0 < P := hQ0.trans_le hPQ
  have hN : 1 - t ^ 2 = w * (1 + t) := by rw [hw]; ring
  have e : -((1 - t ^ 2) * w) / (t ^ 2 + w * (u / x)) ^ 2 / x ^ 2 -
      -((1 - t ^ 2) * w) / Q ^ 2 =
      w ^ 2 * (1 + t) * ((x - 1) * t ^ 2) * ((P + Q) / (P ^ 2 * Q ^ 2)) := by
    have h1 : t ^ 2 + w * (u / x) = P / x := by rw [hP]; field_simp
    have h2 : (x - 1) * t ^ 2 = P - Q := by rw [hP, hQ]; ring
    rw [h1, h2, hN]
    field_simp
    ring
  have h3 : (P + Q) / (P ^ 2 * Q ^ 2) ≤ 2 / Q ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : P * Q ^ 3 ≤ P ^ 2 * Q ^ 2 := by
      have := mul_le_mul_of_nonneg_left hPQ (by positivity : 0 ≤ P * Q ^ 2)
      nlinarith
    have a2 : Q * Q ^ 3 ≤ P ^ 2 * Q ^ 2 := by
      have := pow_le_pow_left₀ hQ0.le hPQ 2
      calc Q * Q ^ 3 = Q ^ 2 * Q ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have h4 : (w * u) ^ (2 + β) * t ^ 2 ≤ Q ^ 3 := by
    have b1 : (w * u) ^ (2 + β) ≤ Q ^ (2 + β) :=
      Real.rpow_le_rpow hwu.le (by linarith) (by linarith)
    have b2 : t ^ 2 ≤ Q ^ (1 - β) := by
      calc t ^ 2 ≤ (t ^ 2) ^ (1 - β) := by
            have := Real.rpow_le_rpow_of_exponent_ge ht2 (pow_le_one₀ ht0.le ht1.le)
              (by linarith : 1 - β ≤ 1)
            rwa [Real.rpow_one] at this
        _ ≤ _ := Real.rpow_le_rpow ht2.le (by linarith) (by linarith)
    calc _ ≤ Q ^ (2 + β) * Q ^ (1 - β) := by gcongr
      _ = Q ^ (3 : ℝ) := by rw [← Real.rpow_add hQ0]; congr 1; ring
      _ = Q ^ 3 := by exact_mod_cast Real.rpow_natCast Q 3
  have h5 : w ^ 2 * t ^ 2 * (2 / Q ^ 3) ≤ 2 * (u ^ (-2 - β) * w ^ (-β)) := by
    have c1 : 0 < (w * u) ^ (2 + β) := Real.rpow_pos_of_pos hwu _
    have c2 : u ^ (-2 - β) * w ^ (-β) = w ^ 2 / (w * u) ^ (2 + β) := by
      rw [eq_div_iff c1.ne', Real.mul_rpow hw0.le hu.le]
      calc _ = (w ^ (-β) * w ^ (2 + β)) * (u ^ (-2 - β) * u ^ (2 + β)) := by ring
        _ = w ^ (2 : ℝ) * u ^ (0 : ℝ) := by
          rw [← Real.rpow_add hw0, ← Real.rpow_add hu]
          congr 2 <;> ring
        _ = w ^ 2 := by rw [Real.rpow_zero, mul_one]; exact_mod_cast Real.rpow_natCast w 2
    rw [c2, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) c1]
    calc w ^ 2 * t ^ 2 * 2 * (w * u) ^ (2 + β) = 2 * w ^ 2 * ((w * u) ^ (2 + β) * t ^ 2) := by ring
      _ ≤ 2 * w ^ 2 * Q ^ 3 := by gcongr
  have hx1 : 0 ≤ x - 1 := by linarith
  rw [e, abs_of_nonneg (by positivity)]
  calc _ ≤ w ^ 2 * 2 * ((x - 1) * t ^ 2) * (2 / Q ^ 3) := by
        gcongr
        linarith
    _ = 2 * (x - 1) * (w ^ 2 * t ^ 2 * (2 / Q ^ 3)) := by ring
    _ ≤ 2 * (x - 1) * (2 * (u ^ (-2 - β) * w ^ (-β))) := by gcongr
    _ = _ := by ring

theorem edge_rpow_int {β : ℝ} (hβ1 : β < 1) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-β)) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (by linarith : -1 < -β)).comp_sub_left 1
  simpa using h

/-- **The mismatch of the mass counterterms** falls off faster than each of them. -/
theorem mismatchSlope_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 1 ≤ x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 < u → |mismatchSlope x u| ≤ K * u ^ (-2 - β) := by
  have hJ : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ (-β) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      Real.rpow_nonneg (by linarith [ht.2]) _
  have hx1 : 0 ≤ x - 1 := by linarith
  refine ⟨4 * (x - 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (-β), by positivity, fun u hu => ?_⟩
  have hux : 0 < u / x := div_pos hu (by linarith)
  rw [mismatchSlope, shareSlope, shareSlope, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub ((shareSlope_int hux).div_const _) (shareSlope_int hu)]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (f := fun t : ℝ =>
    -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * (u / x)) ^ 2 / x ^ 2 -
      -((1 - t ^ 2) * (1 - t)) / (t ^ 2 + (1 - t) * u) ^ 2) (g := fun t =>
    4 * (x - 1) * u ^ (-2 - β) * (1 - t) ^ (-β)) ?_ ((edge_rpow_int hβ1).const_mul _)).trans ?_
  · have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with t h1 ht
    exact mismatch_point hβ0 hβ1 hx hu ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
  · rw [intervalIntegral.integral_const_mul]
    exact le_of_eq (by ring)

/-! ### The mass derivative of the bubble -/

theorem ksDm_le (hs : 0 ≤ s) : |ksDm s| ≤ 4 * s := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := s)
    (f := ksDmKer s) fun t ht => ?_
  · rw [ksDm, abs_mul]
    have h4 : |(-4 : ℝ)| = 4 := by norm_num
    rw [h4]
    simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
    linarith
  · rw [uIoc_of_le zero_le_one] at ht
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h0 := ht.1.le
    have hp : 0 ≤ t * (1 - t) * s := by positivity
    rw [Real.norm_eq_abs, ksDmKer, abs_of_nonneg (by positivity)]
    have h2 : t ^ 2 * (1 - t) ^ 2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ h0 ht.2) (pow_le_one₀ h1 (by linarith)) (by positivity)
        zero_le_one).trans_eq (one_mul 1)
    have h3 : s / (1 + t * (1 - t) * s) ≤ s := div_le_self hs (by linarith)
    calc _ ≤ 1 * s := by gcongr
      _ = s := one_mul s

theorem continuousOn_ksDm : ContinuousOn ksDm (Ici 0) := by
  refine ContinuousOn.mul continuousOn_const (continuousOn_param (φ := ksDmKer) ?_)
  have : ∀ p ∈ (Ici (0 : ℝ)) ×ˢ Icc (0 : ℝ) 1, 1 + p.2 * (1 - p.2) * p.1 ≠ 0 := fun p hp => by
    have h1 : 0 ≤ 1 - p.2 := by linarith [hp.2.2]
    have h2 : 0 ≤ p.2 * (1 - p.2) * p.1 := mul_nonneg (mul_nonneg hp.2.1 h1) hp.1
    linarith
  simp only [Function.uncurry_def, ksDmKer]
  exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) this)

/-! ### Integration in the momentum -/

/-- The integral in the momentum from `0` to `s`. -/
def primitive (h : ℝ → ℝ → ℝ) (s u : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, h t u

section Primitive

variable {g h : ℝ → ℝ → ℝ}

theorem slice_continuousOn (hh : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0)) (hu : 0 < u) :
    ContinuousOn (fun t => h t u) (Ici 0) :=
  hh.comp (f := fun t : ℝ => (t, u)) (by fun_prop) fun _ ht => ⟨ht, hu⟩

theorem slice_int (hh : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0)) (hu : 0 < u)
    (hs : 0 ≤ s) : IntervalIntegrable (fun t => h t u) volume 0 s := by
  refine ((slice_continuousOn hh hu).mono ?_).intervalIntegrable
  rw [uIcc_of_le hs]
  exact Icc_subset_Ici_self

theorem continuousOn_primitive (hh : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0)) :
    ContinuousOn (fun p : ℝ × ℝ => primitive h p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  have e : (fun p : ℝ × ℝ => primitive h p.1 p.2) =
      fun p => p.1 * ∫ t in (0 : ℝ)..1, h (p.1 * t) p.2 := by
    funext p
    rw [primitive, intervalIntegral.mul_integral_comp_mul_left (f := fun t => h t p.2)]
    simp
  rw [e]
  refine continuousOn_fst.mul (continuousOn_param (φ := fun (p : ℝ × ℝ) t => h (p.1 * t) p.2) ?_)
  exact hh.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.2, q.1.2)) (by fun_prop) fun q hq =>
    ⟨mul_nonneg hq.1.1 hq.2.1, hq.1.2⟩

theorem primitive_le {C : ℝ} (hs : 0 ≤ s) (hC : ∀ t, 0 ≤ t → |h t u| ≤ C) :
    |primitive h s u| ≤ C * s := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := C)
    (f := fun t => h t u) fun t ht => hC t (by rw [uIoc_of_le hs] at ht; exact ht.1.le)
  rwa [sub_zero, abs_of_nonneg hs] at this

theorem unitDensity_zero (u : ℝ) : unitDensity 0 u = 0 := by
  simp [unitDensity, unitClasses, unitNestA, unitNestB, ksDm_zero]

theorem unitDensity_eq (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0)) (hu : 0 < u)
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => unitDensity s u) (g s u) (Ici 0) s)
    (hs : 0 ≤ s) : unitDensity s u = primitive g s u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    (f := fun s => unitDensity s u) (f' := fun t => g t u)
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1.le).mono fun v hv => ht.1.le.trans (le_of_lt hv))
    (slice_int hg hu hs)
  rw [primitive, h, unitDensity_zero, sub_zero]

theorem hasDerivAt_primitive {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0))
    (hh : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0))
    (hd : ∀ s u, 0 ≤ s → 0 < u → HasDerivAt (g s) (h s u) u)
    (hb : ∀ s u, 0 ≤ s → 0 < u → |h s u| ≤ C * u ^ (-2 - β)) (hs : 0 ≤ s) (hu : 0 < u) :
    HasDerivAt (primitive g s) (primitive h s u) u := by
  have hball : ∀ v ∈ Metric.ball u (u / 2), u / 2 ≤ v := by
    intro v hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    linarith
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v t => g t v) (F' := fun v t => h t v)
    (bound := fun _ => C * (u / 2) ^ (-2 - β)) (Metric.ball_mem_nhds u (half_pos hu)) ?_
    (slice_int hg hu hs) (slice_int hh hu hs).def'.aestronglyMeasurable ?_ (by simp) ?_).2
  · filter_upwards [lt_mem_nhds hu] with v hv
    exact (slice_int hg hv hs).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht v hv => ?_
    rw [uIoc_of_le hs] at ht
    have h1 := hball v hv
    have h2 : 0 < u / 2 := by positivity
    refine (hb t v ht.1.le (h2.trans_le h1)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)) hC
  · refine Eventually.of_forall fun t ht v hv => ?_
    rw [uIoc_of_le hs] at ht
    exact hd t v ht.1.le ((by positivity : 0 < u / 2).trans_le (hball v hv))

end Primitive

/-! ### One flavour at the electron's mass counterterm -/

/-- The contribution of one flavour of squared mass `x`, with the mass counterterm of the
electron. -/
def piece (x s u : ℝ) : ℝ :=
  unitDensity (s / x) (u / x) / x + ksDm (s / x) * mismatch x u / 2

/-- The derivative of `piece` in `u`, where `h` is the mixed derivative of `unitDensity`. -/
def pieceSlope (h : ℝ → ℝ → ℝ) (x s u : ℝ) : ℝ :=
  primitive h (s / x) (u / x) / x ^ 2 + ksDm (s / x) * mismatchSlope x u / 2

theorem twoLoopDensity_eq (hF : FlavourStatement) {X : Params} (hX : Regulated X) (hs : 0 ≤ s)
    (hu : 0 < u) :
    twoLoopDensity X s u = piece 1 s u + X.c₁ * piece (X.M₁ ^ 2 / X.m ^ 2) s u +
      X.c₂ * piece (X.M₂ ^ 2 / X.m ^ 2) s u := by
  have h := hF X hX s u hs hu
  dsimp only at h
  rw [h]
  simp only [piece, mismatch, unitDensity, div_one]
  ring

/-- **One flavour**: derivative, decay, continuity and bound. -/
theorem piece_props {C β : ℝ} {g h : ℝ → ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0))
    (hh : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0))
    (H : ∀ s u, 0 ≤ s → 0 < u →
      HasDerivWithinAt (fun s => unitDensity s u) (g s u) (Ici 0) s ∧
      HasDerivAt (g s) (h s u) u ∧
      |g s u| ≤ C * u ^ (-1 - β) ∧ |h s u| ≤ C * u ^ (-2 - β)) (hx : 1 ≤ x) :
    ContinuousOn (fun p : ℝ × ℝ => pieceSlope h x p.1 p.2) (Ici 0 ×ˢ Ioi 0) ∧
    (∀ s u, 0 ≤ s → 0 < u → HasDerivAt (piece x s) (pieceSlope h x s u) u) ∧
    (∀ s, 0 ≤ s → Tendsto (piece x s) atTop (𝓝 0)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s u, 0 ≤ s → 0 < u → |pieceSlope h x s u| ≤ K * s * u ^ (-2 - β) := by
  have hx0 : 0 < x := by linarith
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (H 0 1 le_rfl one_pos).2.2.1
    simpa using this
  have hU : ∀ s u, 0 ≤ s → 0 < u → unitDensity s u = primitive g s u := fun s u hs hu =>
    unitDensity_eq hg hu (fun t ht => (H t u ht hu).1) hs
  refine ⟨?_, fun s u hs hu => ?_, fun s hs => ?_, ?_⟩
  · refine ContinuousOn.add (ContinuousOn.div_const ?_ _) (ContinuousOn.div_const
      (ContinuousOn.mul ?_ ?_) _)
    · exact (continuousOn_primitive hh).comp (f := fun p : ℝ × ℝ => (p.1 / x, p.2 / x))
        (by fun_prop) fun p hp => ⟨div_nonneg hp.1 hx0.le, div_pos hp.2 hx0⟩
    · exact continuousOn_ksDm.comp (f := fun p : ℝ × ℝ => p.1 / x) (by fun_prop)
        fun p hp => div_nonneg hp.1 hx0.le
    · exact (continuousOn_mismatchSlope hx0).comp (f := fun p : ℝ × ℝ => p.2) (by fun_prop)
        fun p hp => hp.2
  · have hsx : 0 ≤ s / x := by positivity
    have hux : 0 < u / x := by positivity
    have h1 : HasDerivAt (unitDensity (s / x)) (primitive h (s / x) (u / x)) (u / x) := by
      refine (hasDerivAt_primitive hC hβ0 hg hh (fun s u hs hu => (H s u hs hu).2.1)
        (fun s u hs hu => (H s u hs hu).2.2.2) hsx hux).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hux] with v hv
      exact hU _ v hsx hv
    have h2 : HasDerivAt (fun v : ℝ => v / x) (1 / x) u := (hasDerivAt_id u).div_const x
    refine (((h1.comp u h2).div_const x).add
      (((hasDerivAt_mismatch hx0 hu).const_mul (ksDm (s / x))).div_const 2)).congr_deriv ?_
    rw [pieceSlope]
    ring
  · have hsx : 0 ≤ s / x := by positivity
    have h1 : Tendsto (unitDensity (s / x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => C * u ^ (-(1 + β)) * (s / x)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + β)).const_mul C).mul_const
          (s / x)
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_gt_atTop 0] with u hu
      rw [hU _ u hsx hu, Real.norm_eq_abs]
      refine primitive_le hsx fun t ht => ?_
      have := (H t u ht hu).2.2.1
      rwa [show -(1 + β) = -1 - β by ring]
    have h := ((h1.comp (tendsto_id.atTop_div_const hx0)).div_const x).add
      (((mismatch_tendsto hx0).const_mul (ksDm (s / x))).div_const 2)
    have e : piece x s = fun u =>
        unitDensity (s / x) (u / x) / x + ksDm (s / x) * mismatch x u / 2 := rfl
    rw [e]
    simpa [Function.comp_def] using h
  · obtain ⟨K, hK, hKu⟩ := mismatchSlope_le hβ0 hβ1 hx
    have hxp : 0 ≤ x ^ (2 + β) := Real.rpow_nonneg hx0.le _
    refine ⟨C * x ^ (2 + β) + 2 * K, by positivity, fun s u hs hu => ?_⟩
    have hsx : 0 ≤ s / x := by positivity
    have hux : 0 < u / x := by positivity
    have hsx' : s / x ≤ s := div_le_self hs hx
    have hup : 0 ≤ u ^ (-2 - β) := Real.rpow_nonneg hu.le _
    have e : (u / x) ^ (-2 - β) = x ^ (2 + β) * u ^ (-2 - β) := by
      rw [Real.div_rpow hu.le hx0.le, show -2 - β = -(2 + β) by ring, Real.rpow_neg hx0.le,
        div_inv_eq_mul, mul_comm]
    have h1 : |primitive h (s / x) (u / x) / x ^ 2| ≤ C * (x ^ (2 + β) * u ^ (-2 - β)) * s := by
      rw [abs_div, abs_of_pos (pow_pos hx0 2)]
      refine (div_le_self (abs_nonneg _) (one_le_pow₀ hx)).trans ?_
      refine (primitive_le hsx fun t ht => (H t _ ht hux).2.2.2).trans ?_
      rw [e]
      gcongr
    have h2 : |ksDm (s / x) * mismatchSlope x u / 2| ≤ 4 * s * (K * u ^ (-2 - β)) / 2 := by
      rw [abs_div, abs_mul, abs_two]
      gcongr
      · exact (ksDm_le hsx).trans (by gcongr)
      · exact hKu u hu
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by ring

/-! ### The statement -/

theorem ratio_ge {m M : ℝ} (hm : 0 < m) (h : m < M) : 1 ≤ M ^ 2 / m ^ 2 := by
  rw [one_le_div (by positivity)]
  gcongr

/-- **`SlopeStatement` from `FlavourStatement` and `UnitBoundStatement`.** -/
theorem slopeStatement_of (hF : FlavourStatement) (hG : UnitBoundStatement) : SlopeStatement := by
  intro X hX
  obtain ⟨C, β, hβ0, hβ1, g, h, hg, hh, H⟩ := hG
  obtain ⟨a1, a2, a3, K0, hK0, a4⟩ := piece_props hβ0 hβ1 hg hh H le_rfl
  obtain ⟨b1, b2, b3, K1, hK1, b4⟩ := piece_props hβ0 hβ1 hg hh H (ratio_ge hX.hm hX.h₁)
  obtain ⟨c1, c2, c3, K2, hK2, c4⟩ := piece_props hβ0 hβ1 hg hh H (ratio_ge hX.hm hX.h₂)
  set x := X.M₁ ^ 2 / X.m ^ 2
  set y := X.M₂ ^ 2 / X.m ^ 2
  have hd : ∀ s u, 0 ≤ s → 0 < u → HasDerivAt (twoLoopDensity X s)
      (pieceSlope h 1 s u + X.c₁ * pieceSlope h x s u + X.c₂ * pieceSlope h y s u) u := by
    intro s u hs hu
    refine (((a2 s u hs hu).add ((b2 s u hs hu).const_mul X.c₁)).add
      ((c2 s u hs hu).const_mul X.c₂)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with v hv
    exact twoLoopDensity_eq hF hX hs hv
  have hs' : ∀ s u, 0 ≤ s → 0 < u → densitySlope X s u =
      pieceSlope h 1 s u + X.c₁ * pieceSlope h x s u + X.c₂ * pieceSlope h y s u :=
    fun s u hs hu => (hd s u hs hu).deriv
  refine ⟨?_, fun s hs => ⟨fun u hu => (hd s u hs hu).differentiableAt, ?_⟩,
    K0 + |X.c₁| * K1 + |X.c₂| * K2, 1, β, by positivity, by norm_num, hβ0, hβ1,
    fun s u hs hu => ?_⟩
  · exact ((a1.add (b1.const_mul X.c₁)).add (c1.const_mul X.c₂)).congr fun p hp =>
      hs' p.1 p.2 hp.1 hp.2
  · have h0 := ((a3 s hs).add ((b3 s hs).const_mul X.c₁)).add ((c3 s hs).const_mul X.c₂)
    simp only [mul_zero, add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    exact (twoLoopDensity_eq hF hX hs hu).symm
  · have hup : 0 ≤ u ^ (-2 - β) := Real.rpow_nonneg hu.le _
    rw [hs' s u hs hu, Real.rpow_one]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ K0 * s * u ^ (-2 - β) + |X.c₁| * (K1 * s * u ^ (-2 - β)) +
          |X.c₂| * (K2 * s * u ^ (-2 - β)) := by
          gcongr
          · exact a4 s u hs hu
          · exact b4 s u hs hu
          · exact c4 s u hs hu
      _ = (K0 + |X.c₁| * K1 + |X.c₂| * K2) * s * u ^ (-2 - β) := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- **`SlopeStatement` from `UnitBoundStatement`**, with `FlavourStatement` proved. -/
theorem slopeStatement_of_unitBound (hG : UnitBoundStatement) : SlopeStatement :=
  slopeStatement_of flavourStatement hG

end

end QED.FourLoop.DressedLoop.Flavour

end
