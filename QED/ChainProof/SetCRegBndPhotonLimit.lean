/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndDeriv
public import QED.ChainProof.SetCRegDispLim

/-!
# Mass scaling and the fixed-spectral-mass photon limit

The mass-unit change in the tail and the positive-momentum limits use the
dressed propagator of `QED/ChainProof/SetCRegDispShellKer.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitVPLink (photonD)

/-- The dressed propagator in electron-mass units. -/
theorem vpPhotonT_scale {m p q T s : ℝ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hT : 0 < T) (hs : 0 ≤ s) :
    m ^ 2 * vpPhotonT m p q T (m ^ 2 * s) = vpPhotonT 1 (p / m) (q / m) T s := by
  have hd (r : ℝ) (hr : 0 < r) : 1 / (s + (r / m) ^ 2) =
      m ^ 2 * (1 / (m ^ 2 * s + r ^ 2)) := by
    have hL : 0 < s + (r / m) ^ 2 := add_pos_of_nonneg_of_pos hs (sq_pos_of_pos (div_pos hr hm))
    have hR : 0 < m ^ 2 * s + r ^ 2 := by positivity
    rw [div_pow] at hL ⊢
    field_simp [hm.ne', hL.ne', hR.ne']
  have hD : photonD (p / m) (q / m) s = m ^ 2 * photonD p q (m ^ 2 * s) := by
    unfold photonD
    rw [hd p hp, hd q hq, mul_sub]
  rw [vpPhotonT, vpPhotonT, hD, one_pow, mul_one]
  have h₁ : 0 < s + T := by positivity
  have hsT : m ^ 2 * s + T * m ^ 2 = m ^ 2 * (s + T) := by ring
  rw [hsT]
  field_simp [hm.ne', h₁.ne']

/-- The zero tail in the bound for the physical kernel is invariant under
the change to dimensionless regulators. -/
theorem photonTail_vpPhotonT_scale_zero {m p q T : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) :
    photonTail (vpPhotonT m p q T) 0 =
      photonTail (vpPhotonT 1 (p / m) (q / m) T) 0 := by
  let R := vpPhotonT m p q T
  rw [photonTail_eq_Ioi, photonTail_eq_Ioi]
  calc
    _ = m ^ 2 * ∫ s in Ioi (0 : ℝ), R (m ^ 2 * s) := by
      rw [← smul_eq_mul, integral_comp_mul_left_Ioi' R 0 (sq_pos_of_pos hm), mul_zero]
    _ = _ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
        vpPhotonT_scale hm hp hq hT (le_of_lt hs)

/-- At fixed positive spectral mass the dressed propagator tends to the
single spectral pole, also at positive moving evaluation points. -/
theorem tendsto_vpPhotonT_regulators {m T s₀ : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hs₀ : 0 < s₀) {s : ℝ × ℝ → ℝ}
    (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) (𝓝 s₀)) :
    Tendsto (fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / (s₀ + T))) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have hl : Tendsto (fun p : ℝ × ℝ => p.1 / m) F (𝓝 0) := by
    have hp : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa only [zero_div] using hp.div_const m
  have hh : Tendsto (fun p : ℝ × ℝ => p.2 / m) F atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
  have hsp : ∀ᶠ p in F, 0 < s p := hs (Ioi_mem_nhds hs₀)
  have hL := hs.add (hl.pow 2)
  simp only [zero_pow two_ne_zero, add_zero] at hL
  have hA : Tendsto (fun p : ℝ × ℝ => 1 / (s p + (p.1 / m) ^ 2)) F (𝓝 (1 / s₀)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hL hs₀.ne'
  have hH : Tendsto (fun p : ℝ × ℝ => s p + (p.2 / m) ^ 2) F atTop :=
    tendsto_atTop_mono' F (hsp.mono fun p hp => le_add_of_nonneg_left hp.le)
      ((tendsto_pow_atTop two_ne_zero).comp hh)
  have hB : Tendsto (fun p : ℝ × ℝ => 1 / (s p + (p.2 / m) ^ 2)) F (𝓝 0) := by
    have h := hH.inv_tendsto_atTop
    change Tendsto (fun p : ℝ × ℝ => (s p + (p.2 / m) ^ 2)⁻¹) F (𝓝 0) at h
    simpa only [one_div] using h
  have hd : Tendsto (fun p => s p ^ 2 / (s p + T)) F (𝓝 (s₀ ^ 2 / (s₀ + T))) :=
    (hs.pow 2).div (hs.add_const T) (add_pos hs₀ hT).ne'
  have h := hd.mul ((hA.sub hB).pow 2)
  have e : s₀ ^ 2 / (s₀ + T) * (1 / s₀ - 0) ^ 2 = 1 / (s₀ + T) := by
    simp only [sub_zero]
    field_simp [hs₀.ne', (add_pos hs₀ hT).ne']
  simpa only [vpPhotonT, photonD, one_pow, mul_one, e] using h

/-- The finite part of the dressed tail at a fixed nonnegative normalized
cutoff converges along the joint limit of the physical photon regulators. -/
theorem tendsto_vpPhotonTail_diff_regulators {m T a : ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 ≤ a) :
    Tendsto (fun p : ℝ × ℝ =>
      photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) 0 -
        photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) a)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.log (1 + a / T))) := by
  let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
  have e : (∫ s in (0 : ℝ)..a, 1 / (s + T)) = Real.log (1 + a / T) := by
    rw [intervalIntegral.integral_comp_add_right (fun s : ℝ => 1 / s), zero_add,
      integral_one_div_of_pos hT (add_pos_of_nonneg_of_pos ha hT)]
    congr 1
    field_simp [hT.ne']
    ring
  rw [← e]
  have hreg := eventually_regRange one_pos 1
  have hI : Tendsto (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..a, R p s)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ s in (0 : ℝ)..a, 1 / (s + T))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
    · exact ((measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [hreg] with p hp
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ha] at hs
      have hp' := div_pos hp.1 hm
      have hq' := div_pos (one_pos.trans hp.2.2) hm
      have hpq := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
      rw [Real.norm_of_nonneg (vpPhotonT_nonneg hp' hq' hT one_pos hs.1.le)]
      have h := vpPhotonT_le_single one_pos hp' hpq hT hs.1.le
      rw [one_pow, mul_one] at h
      exact h.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.1.le))
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ha] at hs
      exact tendsto_vpPhotonT_regulators hm hT hs.1 tendsto_const_nhds
  refine hI.congr' ?_
  filter_upwards [hreg] with p hp
  simp only [photonTail_eq_Ioi]
  have hi : IntegrableOn (R p) (Ioi 0) := by
    simpa only [zero_add] using integrableOn_vpPhotonT_shift (div_pos hp.1 hm)
      (div_pos (one_pos.trans hp.2.2) hm) hT one_pos (a := 0) le_rfl
  exact intervalIntegral.integral_Ioi_sub_Ioi hi ha |>.symm

/-- The derivative also has its single-pole limit at positive moving arguments. -/
theorem tendsto_deriv_vpPhotonT_regulators {m T s₀ : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hs₀ : 0 < s₀) {s : ℝ × ℝ → ℝ}
    (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) (𝓝 s₀)) :
    Tendsto (fun p : ℝ × ℝ => deriv (vpPhotonT 1 (p.1 / m) (p.2 / m) T) (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-1 / (s₀ + T) ^ 2)) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  let a := fun p : ℝ × ℝ => (p.1 / m) ^ 2
  let b := fun p : ℝ × ℝ => (p.2 / m) ^ 2
  let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
  have ha0 : Tendsto (fun p : ℝ × ℝ => p.1 / m) F (𝓝 0) := by
    have hp : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa only [zero_div] using hp.div_const m
  have ha : Tendsto a F (𝓝 0) := by simpa only [zero_pow two_ne_zero] using ha0.pow 2
  have hb : Tendsto b F atTop := (tendsto_pow_atTop two_ne_zero).comp
    ((tendsto_div_const_atTop_of_pos hm).2 tendsto_snd)
  have hsp : ∀ᶠ p in F, 0 < s p := hs (Ioi_mem_nhds hs₀)
  have hL := hs.add ha
  simp only [add_zero] at hL
  have hA : Tendsto (fun p => a p / (s p + a p)) F (𝓝 0) := by
    have hh : Tendsto (fun p => a p / (s p + a p)) F (𝓝 (0 / s₀)) := ha.div hL hs₀.ne'
    rwa [zero_div] at hh
  have hH : Tendsto (fun p => s p + b p) F atTop :=
    tendsto_atTop_mono' F (hsp.mono fun p hp => le_add_of_nonneg_left hp.le) hb
  have hB : Tendsto (fun p => s p / (s p + b p)) F (𝓝 0) := hs.div_atTop hH
  have hS : Tendsto (fun p => s p / (s p + T)) F (𝓝 (s₀ / (s₀ + T))) :=
    hs.div (hs.add_const T) (add_pos hs₀ hT).ne'
  have hQ := ((hA.const_mul 2).sub (hB.const_mul 2)).sub hS
  simp only [mul_zero, sub_zero, zero_sub] at hQ
  have hD : Tendsto (fun p => R p (s p) *
      (2 * (a p / (s p + a p)) - 2 * (s p / (s p + b p)) - s p / (s p + T)) / s p)
      F (𝓝 ((1 / (s₀ + T)) * (-(s₀ / (s₀ + T))) / s₀)) :=
    ((tendsto_vpPhotonT_regulators hm hT hs₀ hs).mul hQ).div hs hs₀.ne'
  have e : (1 / (s₀ + T)) * (-(s₀ / (s₀ + T))) / s₀ = -1 / (s₀ + T) ^ 2 := by
    field_simp [hs₀.ne', (add_pos hs₀ hT).ne']
  rw [e] at hD
  refine hD.congr' ?_
  filter_upwards [eventually_regRange one_pos 1, hsp] with p hp hps
  have h := (hasDerivAt_vpPhotonT one_pos (div_pos hp.1 hm)
    (div_pos (one_pos.trans hp.2.2) hm) hT hps).deriv
  simpa only [R, a, b, one_pow, mul_one] using h.symm

end QED.ChainProof.SetCRegDisp

end
