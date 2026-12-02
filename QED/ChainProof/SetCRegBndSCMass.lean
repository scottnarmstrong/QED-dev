/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndLadderCt
public import QED.ChainProof.SetCRegDispCtLoBMatch
public import QED.TwoLoop.UnitSCLimitTotal
import QED.GradedProof.RPi4Counterterm
import QED.ChainProof.SetCRegBndDeriv

/-!
# The S/C mass subtraction in spectral variables

The fixed mass coefficient is the ordinary on-shell logarithm of
section 5.2 of `docs/TWO-LOOP-UNITS.md`. The accompanying one-loop
spectral derivative uses the same dressed propagator as the ladder.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace QED.ChainProof.SetCRegDisp

open QED.WickModel QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit
open QED.GradedProof.RPi4 (onShellL onShellδm_sub_onShellδ₂_eq_integral)

/-- The actual level-zero mass coefficient agrees with the normalized
on-shell logarithm for the ordinary self-energy and corner units. -/
theorem normalized_cb01B_eq_scMassCt {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    8 * π ^ 2 / P.e ^ 2 * cb01B P p q = scMassCt (p / P.m) (q / P.m) := by
  let a := p / P.m
  let b := q / P.m
  let L := fun x => Real.log (ladderInnerMass 1 b x / ladderInnerMass 1 a x)
  let N := lzParams P p q
  have eL : onShellL P.m p q = L := by
    funext x
    unfold L onShellL ladderInnerMass
    simp only [one_pow, mul_one]
    have e (m : ℝ) :
        x ^ 2 + (1 - x) * (m / P.m) ^ 2 =
          (x ^ 2 * P.m ^ 2 + (1 - x) * m ^ 2) / P.m ^ 2 := by
      field_simp [hm.ne']
    dsimp only [a, b]
    rw [e, e]
    congr 1
    rw [div_div_div_cancel_right₀ (pow_ne_zero _ hm.ne')]
  have eB : cb01B P p q =
      (P.e ^ 2 / (4 * π ^ 2)) * (∫ x in (0 : ℝ)..1, L x) -
        (P.e ^ 2 / (8 * π ^ 2)) * (∫ x in (0 : ℝ)..1, (1 - x) * L x) := by
    have h := onShellδm_sub_onShellδ₂_eq_integral N
    change onShellδm N - onShellδ₂ N =
      -(P.e ^ 2 / (4 * π ^ 2)) * (∫ x in (0 : ℝ)..1, onShellL P.m p q x) +
        P.e ^ 2 / (8 * π ^ 2) * ∫ x in (0 : ℝ)..1, (1 - x) * onShellL P.m p q x at h
    rw [eL] at h
    have e : cb01B P p q = -(onShellδm N - onShellδ₂ N) := by unfold cb01B N; ring
    rw [e, h]
    ring
  have hL : IntervalIntegrable L volume 0 1 := by
    have hc : ContinuousOn L (Icc 0 1) := by
      refine (ContinuousOn.div (continuousOn_ladderInnerMass b)
        (continuousOn_ladderInnerMass a) ?_).log ?_
      · exact fun x hx => (ladderInnerMass_pos one_pos (div_pos hp hm) hx).ne'
      · exact fun x hx => (div_pos (ladderInnerMass_pos one_pos (div_pos hq hm) hx)
          (ladderInnerMass_pos one_pos (div_pos hp hm) hx)).ne'
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hL' : IntervalIntegrable (fun x => (1 - x) * L x) volume 0 1 :=
    hL.continuousOn_mul (by fun_prop)
  rw [eB, show scMassCt a b = ∫ x in (0 : ℝ)..1, 2 * L x - (1 - x) * L x by
    unfold scMassCt L
    congr 1
    funext x
    ring]
  rw [intervalIntegral.integral_sub (hL.const_mul 2) hL', intervalIntegral.integral_const_mul]
  field_simp [he, Real.pi_ne_zero]
  ring

/-- The fixed mass derivative is an integral of the derivative of
`s ↦ s * R(s)` in the shell argument. -/
theorem vpInsertW_eq_dressed_deriv {p q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) :
    vpInsertW T (p ^ 2) (q ^ 2) =
      ∫ x in (0 : ℝ)..1, x * deriv (fun s => s * vpPhotonT 1 p q T s) (shellArg 1 x) := by
  rw [QED.ChainProof.CtLoB.vpInsertW_eq_deriv (sq_pos_of_pos hp) (sq_pos_of_pos hq) hT]
  have e : (fun s => s ^ 3 * (1 / (s + p ^ 2) - 1 / (s + q ^ 2)) ^ 2 / (s + T)) =
      fun s => s * vpPhotonT 1 p q T s := by
    funext s
    unfold vpPhotonT QED.TwoLoop.UnitVPLink.photonD
    rw [one_pow, mul_one]
    ring
  simp only [e, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]

/-- The normalized derivative used in the fixed mass subtraction has a
uniform bound independent of the photon regulators. -/
theorem abs_vpInsertW_le_four {p q T : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    |vpInsertW T (p ^ 2) (q ^ 2)| ≤ 4 / T := by
  let R := vpPhotonT 1 p q T
  let h := fun x => x * deriv (fun s => s * R s) (shellArg 1 x)
  rw [vpInsertW_eq_dressed_deriv hp (hp.trans_le hpq) hT]
  change |∫ x in (0 : ℝ)..1, h x| ≤ _
  rw [← Real.norm_eq_abs]
  suffices hh : ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 → ‖h x‖ ≤ 4 / T by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const_ae hh
  filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
  rw [uIoc_of_le zero_le_one] at hx
  let s := shellArg 1 x
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
  have hdR := hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hpq) hT hs
  have hd := (hasDerivAt_id s).mul (hdR.congr_deriv hdR.deriv.symm)
  change HasDerivAt (fun t => t * R t) (1 * R s + s * deriv R s) s at hd
  have hR := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  change 0 ≤ R s at hR
  have hR' := vpPhotonT_le_single one_pos hp hpq hT hs.le
  have hD := mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs
  rw [one_pow, mul_one] at hR' hD
  change ‖x * deriv (fun t => t * R t) s‖ ≤ _
  rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, one_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans
  calc
    _ ≤ R s + s * |deriv R s| := by
      simpa only [abs_of_nonneg hR, abs_mul, abs_of_pos hs] using
        abs_add_le (R s) (s * deriv R s)
    _ ≤ 1 / (s + T) + 3 / (s + T) := add_le_add hR' hD
    _ = 4 / (s + T) := by ring
    _ ≤ 4 / T := div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left hs.le)

private theorem tendsto_wKerK_regulators {m T K : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun p : ℝ × ℝ => wKerK T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2) K)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (T / (K + T) ^ 2)) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have ha : Tendsto (fun p : ℝ × ℝ => p.1 / m) F (𝓝 0) := by
    have h : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa only [zero_div] using h.div_const m
  have hb : Tendsto (fun p : ℝ × ℝ => p.2 / m) F atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
  have haK := (ha.pow 2).const_add K
  simp only [zero_pow two_ne_zero, add_zero] at haK
  have hA : Tendsto (fun p : ℝ × ℝ => 1 / (K + (p.1 / m) ^ 2)) F (𝓝 (1 / K)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div haK hK.ne'
  have hbK : Tendsto (fun p : ℝ × ℝ => K + (p.2 / m) ^ 2) F atTop :=
    tendsto_atTop_add_const_left _ K ((tendsto_pow_atTop two_ne_zero).comp hb)
  have hB : Tendsto (fun p : ℝ × ℝ => 1 / (K + (p.2 / m) ^ 2)) F (𝓝 0) := by
    have h := hbK.inv_tendsto_atTop
    change Tendsto (fun p : ℝ × ℝ => (K + (p.2 / m) ^ 2)⁻¹) F (𝓝 0) at h
    simpa only [one_div] using h
  have hd := hA.sub hB
  have hd' := (hB.pow 2).sub (hA.pow 2)
  simp only [sub_zero, zero_pow two_ne_zero, zero_sub] at hd hd'
  have e : ((3 * K ^ 2 * (1 / K) ^ 2 + 2 * K ^ 3 * (1 / K) * (-(1 / K) ^ 2)) / (K + T) -
        K ^ 3 * (1 / K) ^ 2 / (K + T) ^ 2) = T / (K + T) ^ 2 := by
    have hn := (add_pos hK hT).ne'
    field_simp [hK.ne', hn]
    ring
  have ePow (u : ℝ) : (1 / u) ^ 2 = 1 / u ^ 2 := by rw [div_pow, one_pow]
  have h := ((((hd.pow 2).const_mul (3 * K ^ 2)).add
    ((hd.const_mul (2 * K ^ 3)).mul hd')).div_const (K + T)).sub
      (((hd.pow 2).const_mul (K ^ 3)).div_const ((K + T) ^ 2))
  rw [e] at h
  simpa only [wKerK, ePow] using h

/-- At a fixed spectral mass, the mass derivative converges along the
simultaneous physical regulator limit. -/
theorem tendsto_vpInsertW_regulators {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ => vpInsertW T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ x in (0 : ℝ)..1, x * (T / (shellArg 1 x + T) ^ 2))) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have hreg : ∀ᶠ p : ℝ × ℝ in F, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ici 1 := by
    have h₁ : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    exact prod_mem_prod h₁ (Ici_mem_atTop 1)
  unfold vpInsertW
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 6 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · have hM : Measurable (wKer T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2)) := by
      unfold wKer wKerK
      fun_prop
    exact hM.aestronglyMeasurable
  · filter_upwards [hreg] with p hp
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs]
    exact abs_wKer_le (sq_pos_of_pos (div_pos hp.1.1 hm))
      (pow_le_pow_left₀ (div_nonneg hp.1.1.le hm.le)
        (div_le_div_of_nonneg_right (hp.1.2.le.trans hp.2) hm.le) 2) hT ⟨hx.1.le, hx.2⟩
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁)
    have hK := div_pos (sq_pos_of_pos hx.1) hx'
    simpa only [wKer, shellArg, one_pow, one_mul, QED.TwoLoop.UnitVPLink.photonVar] using
      (tendsto_wKerK_regulators hm hT hK).const_mul x

private theorem tendsto_scMass_heavy :
    Tendsto (fun q : ℝ => ∫ y in (0 : ℝ)..1, (1 + y) * Real.log (1 - y + y ^ 2 / q ^ 2))
      atTop (𝓝 (∫ y in (0 : ℝ)..1, (1 + y) * Real.log (1 - y))) := by
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hi : IntervalIntegrable (fun y : ℝ => Real.log (1 - y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left (1 : ℝ)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y => -(2 * Real.log (1 - y)))
      (Eventually.of_forall fun q => (show Measurable fun y : ℝ =>
        (1 + y) * Real.log (1 - y + y ^ 2 / q ^ 2) by fun_prop).aestronglyMeasurable)
      ?_ (hi.const_mul 2).neg ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with y hy₁ hy
    rw [uIoc_of_le zero_le_one] at hy
    have hd := sub_pos.mpr (lt_of_le_of_ne hy.2 hy₁)
    have hY : y ^ 2 ≤ y := by
      rw [pow_two]
      exact mul_le_of_le_one_right hy.1.le hy.2
    have hQ : 1 ≤ q ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hq 2
    have hn : 0 < 1 - y + y ^ 2 / q ^ 2 := add_pos_of_pos_of_nonneg hd (by positivity)
    have hn' : 1 - y + y ^ 2 / q ^ 2 ≤ 1 := by
      have h := (div_le_self (sq_nonneg y) hQ).trans hY
      linarith only [h]
    have hl := Real.log_le_log hd
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg y) (sq_nonneg q)))
    have ho := Real.log_nonpos hn.le hn'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith only [hy.1] : 0 ≤ 1 + y),
      abs_of_nonpos ho]
    have h := mul_le_mul_of_nonneg_left (neg_le_neg hl)
      (show 0 ≤ 1 + y by linarith only [hy.1])
    have h' := mul_le_mul_of_nonneg_right (show 1 + y ≤ 2 by linarith only [hy.2])
      (neg_nonneg.mpr (hl.trans ho))
    linarith only [h, h']
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with y hy₁ hy
    rw [uIoc_of_le zero_le_one] at hy
    have hd := sub_pos.mpr (lt_of_le_of_ne hy.2 hy₁)
    have h := (tendsto_const_nhds (x := y ^ 2)).div_atTop (tendsto_pow_atTop two_ne_zero)
    have h₁ := h.const_add (1 - y)
    simp only [add_zero] at h₁
    exact (h₁.log hd.ne').const_mul (1 + y)

/-- The on-shell mass coefficient after subtraction of its heavy logarithm
has a finite joint regulator limit in physical mass coordinates. -/
theorem tendsto_scMassCt_sub_log {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => scMassCt (p.1 / m) (p.2 / m) - 3 * Real.log (p.2 / m))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 ((∫ y in (0 : ℝ)..1, (1 + y) * Real.log (1 - y)) + 5 / 2)) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have ha₀ : Tendsto (fun x : ℝ => x / m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [id_eq, zero_div] using
        (((continuous_id.div_const m).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact div_pos hx hm
  have ha : Tendsto (fun p : ℝ × ℝ => p.1 / m) F (𝓝[>] 0) := ha₀.comp tendsto_fst
  have hb : Tendsto (fun p : ℝ × ℝ => p.2 / m) F atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
  have h := (tendsto_scMass_heavy.comp hb).sub (tendsto_integral_one_add_mul_log.comp ha)
  rw [neg_div, sub_neg_eq_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  let a := p.1 / m
  let b := p.2 / m
  have ha₁ : 0 < a := div_pos hp.1 hm
  have hb₁ : 0 < b := div_pos (one_pos.trans hp.2.2) hm
  let g := fun y : ℝ => (1 + y) * Real.log (1 - y + y ^ 2 / b ^ 2)
  let d := fun y : ℝ => (1 + y) * (2 * Real.log b)
  have hg : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hc : Continuous (fun y : ℝ => 1 - y + y ^ 2 / b ^ 2) := by fun_prop
    refine (show Continuous (fun y : ℝ => 1 + y) from by fun_prop).continuousOn.mul
      (hc.continuousOn.log fun y hy => ?_)
    rcases eq_or_ne y 0 with rfl | h
    · simp
    · have h' : 0 < y ^ 2 / b ^ 2 := div_pos (sq_pos_of_ne_zero h) (sq_pos_of_pos hb₁)
      exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hy.2) h').ne'
  have hd : IntervalIntegrable d volume 0 1 :=
    (show Continuous d by unfold d; fun_prop).intervalIntegrable _ _
  have e : (∫ y in (0 : ℝ)..1, (1 + 1 * y) * Real.log (ladderInnerMass 1 b y)) =
      (∫ y in (0 : ℝ)..1, d y) + ∫ y in (0 : ℝ)..1, g y := by
    rw [← intervalIntegral.integral_add hd hg]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    change (1 + 1 * y) * Real.log (ladderInnerMass 1 b y) = d y + g y
    rw [log_mass_eq hb₁ hy]
    unfold d g
    ring
  have ed : (∫ y in (0 : ℝ)..1, d y) = 3 * Real.log b := by
    have hy : IntervalIntegrable (fun y : ℝ => y) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    have he : (∫ y in (0 : ℝ)..1, 1 + y) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) + ∫ y in (0 : ℝ)..1, y :=
      intervalIntegral.integral_add intervalIntegrable_const hy
    unfold d
    rw [intervalIntegral.integral_mul_const, he, intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  change (∫ y in (0 : ℝ)..1, g y) -
    (∫ y in (0 : ℝ)..1, (1 + 1 * y) * Real.log (ladderInnerMass 1 a y)) =
      scMassCt a b - 3 * Real.log b
  rw [scMassCt_eq ha₁ hb₁, e, ed]
  ring

private theorem integral_scMass_heavy :
    (∫ y in (0 : ℝ)..1, (1 + y) * Real.log (1 - y)) = -(7 / 4) := by
  have hf : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hg : IntervalIntegrable (fun y : ℝ => Real.log (1 - y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hf.symm.comp_sub_left 1
  have hh : IntervalIntegrable (fun y : ℝ => (1 - 2 * y) * Real.log (1 - y)) volume 0 1 :=
    hg.continuousOn_mul (by fun_prop)
  have e : (∫ y in (0 : ℝ)..1, Real.log (1 - y)) = -1 := by
    rw [intervalIntegral.integral_comp_sub_left Real.log 1, sub_self, sub_zero, integral_log]
    simp
  calc
    _ = ∫ y in (0 : ℝ)..1, (3 / 2) * Real.log (1 - y) -
        (1 / 2) * ((1 - 2 * y) * Real.log (1 - y)) := by
      exact intervalIntegral.integral_congr fun y _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hg.const_mul _) (hh.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        e, integral_one_sub_two_mul_log_one_sub]
      norm_num

/-- The actual mass subtraction at fixed spectral mass after separating
the heavy logarithm from its on-shell coefficient. -/
theorem tendsto_cb01B_centered_mul_vpInsertW {P : Params} (he : P.e ≠ 0)
    (hm : 0 < P.m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ =>
      -(8 * π ^ 2 / P.e ^ 2 * cb01B P p.1 p.2 - 3 * Real.log (p.2 / P.m)) *
        vpInsertW T ((p.1 / P.m) ^ 2) ((p.2 / P.m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (-(3 / 4) * ∫ x in (0 : ℝ)..1, x * (T / (shellArg 1 x + T) ^ 2))) := by
  have hc := tendsto_scMassCt_sub_log hm
  rw [integral_scMass_heavy] at hc
  have e : -(7 / 4 : ℝ) + 5 / 2 = 3 / 4 := by norm_num
  rw [e] at hc
  refine (hc.neg.mul (tendsto_vpInsertW_regulators hm hT)).congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  rw [normalized_cb01B_eq_scMassCt he hm hp.1 (one_pos.trans hp.2.2)]

end QED.ChainProof.SetCRegDisp

end
