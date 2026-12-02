/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCKRegSOut
public import QED.ChainProof.SetCRegBndCornerRadial
public import QED.TwoLoop.UnitLCloseMasters
import QED.ChainProof.SetCRegBndCornerInner
import QED.ChainProof.SetCKAXPos
import QED.TwoLoop.UnitSCCornerErrCoeff
import QED.TwoLoop.UnitSCLimitTotal

/-!
# Affine masters for the outer self-energy and corner limit

The shifted corner denominator is positive on the radial cut. The master
integrations below apply on this domain for either sign of its constant
term. The scalar identities identify the remaining mass-counterterm moment.
-/

public section

open Real Set Filter Topology MeasureTheory
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainProof.SetCK

namespace QED.ChainProof.SetCRegDisp

private theorem scOut_affine_pos {M h c a : ℝ} (hh : 0 < h) (hD : 0 < M + c * h)
    (ha : a ∈ Ici c) : 0 < M + a * h :=
  hD.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right ha hh.le) _)
private theorem scOut_affine_log_limit (M : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun a => log a - log (M + a * h)) atTop (𝓝 (-log h)) := by
  have h0 : Tendsto (fun a : ℝ => M / a) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := M)).div_atTop tendsto_id
  have h1 : Tendsto (fun a : ℝ => h + M / a) atTop (𝓝 h) := by
    simpa only [add_zero] using h0.const_add h
  refine (((continuousAt_log hh.ne').tendsto.comp h1).neg).congr' ?_
  filter_upwards [eventually_gt_atTop 0, h1 (Ioi_mem_nhds hh)] with a ha hp
  have e : M + a * h = a * (h + M / a) := by field_simp [ha.ne']; ring
  change -log (h + M / a) = _
  rw [e, log_mul ha.ne' (show 0 < h + M / a from hp).ne']
  ring
private theorem scOut_affine_master1 {M N h c : ℝ} (hh : 0 < h)
    (hM : 0 < M + c * h) (hN : 0 < N + c * h) :
    HasIoiInt (fun z => 1 / (M + (z + c) * h) - 1 / (N + (z + c) * h))
      ((log (N + c * h) - log (M + c * h)) / h) := by
  have hd : ∀ a ∈ Ici c, HasDerivAt (fun a => (log (M + a * h) - log (N + a * h)) / h)
      (1 / (M + a * h) - 1 / (N + a * h)) a := fun a ha => by
    have hm := scOut_affine_pos hh hM ha
    have hn := scOut_affine_pos hh hN ha
    exact (((QED.TwoLoop.UnitLLink.hasDerivAt_log_add hm).sub
      (QED.TwoLoop.UnitLLink.hasDerivAt_log_add hn)).div_const h)
      |>.congr_deriv
      (by field_simp [hh.ne', hm.ne', hn.ne'])
  have hk : (∀ a ∈ Ioi c, 0 ≤ 1 / (M + a * h) - 1 / (N + a * h)) ∨
      (∀ a ∈ Ioi c, 1 / (M + a * h) - 1 / (N + a * h) ≤ 0) := by
    rcases le_total M N with h | h
    · exact Or.inl fun a ha => sub_nonneg.mpr (one_div_le_one_div_of_le
        (scOut_affine_pos hh hM (le_of_lt ha)) (add_le_add_left h _))
    · exact Or.inr fun a ha => sub_nonpos.mpr (one_div_le_one_div_of_le
        (scOut_affine_pos hh hN (le_of_lt ha)) (add_le_add_left h _))
  have hl := ((scOut_affine_log_limit N hh).sub (scOut_affine_log_limit M hh)).div_const h
  simp only [sub_self, zero_div] at hl
  have hl' : Tendsto (fun a => (log (M + a * h) - log (N + a * h)) / h) atTop (𝓝 0) :=
    hl.congr fun a => by ring
  exact (hasIoiInt_shift hd hk hl').congr (fun _ _ => rfl) (by ring)
private theorem scOut_affine_master2 {M h c : ℝ} (hM : M ≠ 0) (hh : 0 < h)
    (hc : 0 < c) (hD : 0 < M + c * h) :
    HasIoiInt (fun z => masterK2 M h (z + c)) (log (1 + M / (c * h)) / M) := by
  have hd : ∀ a ∈ Ici c, HasDerivAt (fun a => (log a - log (M + a * h)) / M)
      (masterK2 M h a) a := fun a ha => by
    have ha' := hc.trans_le ha
    have hd := scOut_affine_pos hh hD ha
    refine ((((hasDerivAt_id a).log ha'.ne').sub (hasDerivAt_log_add hd)).div_const M)
      |>.congr_deriv ?_
    dsimp only [masterK2, id_eq]
    field_simp [hM, ha'.ne', hd.ne']
    ring
  have hk : (∀ a ∈ Ioi c, 0 ≤ masterK2 M h a) ∨ (∀ a ∈ Ioi c, masterK2 M h a ≤ 0) :=
    Or.inl fun a ha => by
      unfold masterK2
      exact one_div_nonneg.mpr (mul_nonneg (hc.trans ha).le (scOut_affine_pos hh hD ha.le).le)
  refine (hasIoiInt_shift hd hk ((scOut_affine_log_limit M hh).div_const M)).congr
    (fun _ _ => rfl) ?_
  have hch := mul_pos hc hh
  have e : 1 + M / (c * h) = (M + c * h) / (c * h) := by field_simp [hch.ne']; ring
  rw [e, log_div hD.ne' hch.ne', log_mul hc.ne' hh.ne']
  ring
private theorem scOut_affine_master4 {M h c : ℝ} (hh : 0 < h) (hD : 0 < M + c * h) :
    HasIoiInt (fun z => masterK4 M h (z + c)) (1 / (h * (M + c * h))) := by
  have hd : ∀ a ∈ Ici c, HasDerivAt (fun a => -(1 / (M + a * h) / h))
      (masterK4 M h a) a := fun a ha => by
    have hd := scOut_affine_pos hh hD ha
    have h := ((((hasDerivAt_id a).mul_const h).const_add M).inv hd.ne').div_const h
    convert h.neg using 1
    · ext u
      simp [one_div]
    · simp only [masterK4, id_eq, one_mul, neg_div, neg_neg]
      field_simp [hh.ne', hd.ne']
  have hk : (∀ a ∈ Ioi c, 0 ≤ masterK4 M h a) ∨ (∀ a ∈ Ioi c, masterK4 M h a ≤ 0) :=
    Or.inl fun a _ => by unfold masterK4; positivity
  refine (hasIoiInt_shift hd hk (((tendsto_inv_add_atTop (M := M) hh).div_const h).neg)).congr
    (fun _ _ => rfl) ?_
  simp only [zero_div, neg_zero, zero_sub, neg_neg, div_div, mul_comm h]
theorem scOut_affine_power {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 1 < n) :
    HasIoiInt (fun z => 1 / (z + c) ^ n) (1 / ((n - 1 : ℝ) * c ^ (n - 1))) := by
  have hn' : (- (n : ℝ)) < -1 := by exact_mod_cast (show (-(n : ℤ)) < -1 by omega)
  let f := fun t : ℝ => t ^ (-(n : ℝ))
  have ef (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : 1 / (z + c) ^ n = f (z + c) := by
    simp only [f, Real.rpow_neg (add_pos hz hc).le, Real.rpow_natCast, one_div]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_congr_fun ef measurableSet_Ioi, ← integrableOn_Ioi_shift_iff]
    exact integrableOn_Ioi_rpow_of_lt hn' hc
  · rw [setIntegral_congr_fun measurableSet_Ioi ef, ← integral_Ioi_shift]
    change (∫ a in Ioi c, a ^ (-(n : ℝ))) = _
    rw [integral_Ioi_rpow_of_lt hn' hc]
    have hn1 : (- (n : ℝ)) + 1 = -((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      ring
    rw [hn1, Real.rpow_neg hc.le, Real.rpow_natCast, neg_div_neg_eq,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]
theorem scOut_corner_bare_master {la lb₁ lb₂ y3 y4 x : ℝ} (h3 : 0 < y3)
    (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) (hh : 0 < ladderInnerMass 1 la x / x)
    (hm₁ : cornerMass la lb₁ y3 y4 ≠ 0) (hm₂ : cornerMass la lb₂ y3 y4 ≠ 0)
    (hD₁ : 0 < cornerMass la lb₁ y3 y4 + cornerLower y3 y4 x * (ladderInnerMass 1 la x / x))
    (hD₂ : 0 < cornerMass la lb₂ y3 y4 + cornerLower y3 y4 x * (ladderInnerMass 1 la x / x)) :
    HasIoiInt (fun z => cornerAX la lb₁ y3 y4 x (z + cornerLower y3 y4 x) -
        cornerAX la lb₂ y3 y4 x (z + cornerLower y3 y4 x))
      (cornerGm la lb₁ y3 y4 x - cornerGm la lb₂ y3 y4 x) := by
  let c := cornerLower y3 y4 x
  let h := ladderInnerMass 1 la x / x
  let M := cornerMass la lb₁ y3 y4
  let N := cornerMass la lb₂ y3 y4
  have hc : 0 < c :=
    (QED.TwoLoop.UnitSCCorner.cornerG_pos (y4 := y4) h3 hY).trans_le (le_max_left _ _)
  let F := fun m A => cornerA0 x y3 y4 * (1 / (h * (m + c * h))) +
    cornerA1 x y3 y4 * (A / m ^ 2 - 1 / (m * (m + c * h))) +
    cornerA2 x y3 y4 * (1 / (m ^ 2 * c) - 2 * h * A / m ^ 3 + h / (m ^ 2 * (m + c * h))) +
    cornerC1 x y3 y4 * (A / m) + cornerC2 x y3 y4 * (1 / (m * c) - h * A / m ^ 2) +
    cornerC3 x y3 y4 * (1 / (2 * m * c ^ 2) - h / (m ^ 2 * c) + h ^ 2 * A / m ^ 3)
  let f := fun m w => cornerA0 x y3 y4 * masterK4 m h w + cornerA1 x y3 y4 * masterK5 m h w +
    cornerA2 x y3 y4 * masterK6 m h w + cornerC1 x y3 y4 * masterK2 m h w +
    cornerC2 x y3 y4 * masterK3 m h w + cornerC3 x y3 y4 * masterK7 m h w
  have hi (m : ℝ) (hm : m ≠ 0) (hD : 0 < m + c * h) :
      HasIoiInt (fun z => f m (z + c)) (F m (log (1 + m / (c * h)))) := by
    have hh' : 0 < h := hh
    let A := log (1 + m / (c * h))
    have i2 := scOut_affine_master2 hm hh' hc hD
    have i4 := scOut_affine_master4 hh' hD
    have ip2 : HasIoiInt (fun z => 1 / (z + c) ^ 2) (1 / c) := by
      convert scOut_affine_power hc 2 (by decide) using 1
      norm_num
    have ip3 : HasIoiInt (fun z => 1 / (z + c) ^ 3) (1 / (2 * c ^ 2)) := by
      convert scOut_affine_power hc 3 (by decide) using 1
      norm_num
    have i3 : HasIoiInt (fun z => masterK3 m h (z + c)) (1 / (m * c) - h * A / m ^ 2) := by
      refine ((ip2.sub (i2.const_mul h)).const_mul m⁻¹).congr (fun z hz => ?_) ?_
      · unfold masterK2 masterK3
        have ha : 0 < z + c := add_pos hz hc
        have hd : 0 < m + (z + c) * h := scOut_affine_pos hh hD (le_add_of_nonneg_left hz.le)
        field_simp [hm, ha.ne', hd.ne']
        ring
      · change m⁻¹ * (1 / c - h * (A / m)) = _
        ring
    have i5 : HasIoiInt (fun z => masterK5 m h (z + c)) (A / m ^ 2 - 1 / (m * (m + c * h))) := by
      refine ((i2.sub (i4.const_mul h)).const_mul m⁻¹).congr (fun z hz => ?_) ?_
      · unfold masterK2 masterK4 masterK5
        have ha : 0 < z + c := add_pos hz hc
        have hd : 0 < m + (z + c) * h := scOut_affine_pos hh hD (le_add_of_nonneg_left hz.le)
        field_simp [hm, ha.ne', hd.ne']
        ring
      · change m⁻¹ * (A / m - h * (1 / (h * (m + c * h)))) = _
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hh'.ne', one_mul,
          div_eq_mul_inv 1 (m * (m + c * h)), mul_inv, one_mul]
        ring
    have i6 : HasIoiInt (fun z => masterK6 m h (z + c))
        (1 / (m ^ 2 * c) - 2 * h * A / m ^ 3 + h / (m ^ 2 * (m + c * h))) := by
      refine ((i3.sub (i5.const_mul h)).const_mul m⁻¹).congr (fun z hz => ?_) ?_
      · unfold masterK3 masterK5 masterK6
        have ha : 0 < z + c := add_pos hz hc
        have hd : 0 < m + (z + c) * h := scOut_affine_pos hh hD (le_add_of_nonneg_left hz.le)
        field_simp [hm, ha.ne', hd.ne']
        ring
      · field_simp [hm, hc.ne', hD.ne']
        ring
    have i7 : HasIoiInt (fun z => masterK7 m h (z + c))
        (1 / (2 * m * c ^ 2) - h / (m ^ 2 * c) + h ^ 2 * A / m ^ 3) := by
      refine ((ip3.sub (i3.const_mul h)).const_mul m⁻¹).congr (fun z hz => ?_) (by ring)
      unfold masterK3 masterK7
      have ha : 0 < z + c := add_pos hz hc
      have hd : 0 < m + (z + c) * h := scOut_affine_pos hh hD (le_add_of_nonneg_left hz.le)
      field_simp [hm, ha.ne', hd.ne']
      ring
    exact (((((i4.const_mul _).add (i5.const_mul _)).add (i6.const_mul _)).add
      (i2.const_mul _)).add (i3.const_mul _)).add (i7.const_mul _)
  have I := ((scOut_affine_master1 hh hD₁ hD₂).const_mul (cornerC0 x)).add
    ((hi M hm₁ hD₁).sub (hi N hm₂ hD₂))
  refine I.congr (fun z hz => ?_) ?_
  · have hc' : c ≤ z + c := le_add_of_nonneg_left hz.le
    change cornerC0 x * _ + (f M (z + c) - f N (z + c)) = _
    rw [cornerAX_eq_of_pos hx hh (add_pos hz hc) (scOut_affine_pos hh hD₁ hc'),
      cornerAX_eq_of_pos hx hh (add_pos hz hc) (scOut_affine_pos hh hD₂ hc')]
    dsimp only [f]
    ring
  · have ec : betaG (cornerG y3 y4) (y3 * y4) x = c := rfl
    simp only [cornerGm, cForm, F, ec]
    ring
theorem scOut_mass_moment {T : ℝ} (hT : 0 < T) :
    (∫ x in (0 : ℝ)..1, x * (T / (shellArg 1 x + T) ^ 2)) = selfVm (√T) := by
  let M := massIn T
  let f := fun x : ℝ => x * T * (1 - x) ^ 2 / M x ^ 2
  let G := fun x : ℝ => x ^ 2 * (1 - x) ^ 2 / (2 * M x)
  let v := vmIntegrand (√T)
  have he (x : ℝ) : M x = x ^ 2 + (1 - x) * T := by
    simp [M, massIn, ladderInnerMass, sq_sqrt hT.le]
  have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < M x :=
    ladderInnerMass_pos one_pos (sqrt_pos.2 hT) hx
  have hc : Continuous M := by unfold M massIn ladderInnerMass; fun_prop
  have hGc : ContinuousOn G (Icc 0 1) :=
    (show Continuous (fun x : ℝ => x ^ 2 * (1 - x) ^ 2) by fun_prop).continuousOn.div
      (hc.continuousOn.const_mul _) (fun x hx => (mul_pos two_pos (hm x hx)).ne')
  have hf : IntervalIntegrable f volume 0 1 :=
    ((show Continuous (fun x : ℝ => x * T * (1 - x) ^ 2) by fun_prop).continuousOn.div
      (hc.continuousOn.pow _) (fun x hx => pow_ne_zero _ (hm x hx).ne')).intervalIntegrable_of_Icc
        zero_le_one
  have hv : IntervalIntegrable v volume 0 1 := intervalIntegrable_vmIntegrand (sqrt_pos.2 hT)
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (f x - v x) x := by
    have hm' := hm x (Ioo_subset_Icc_self hx)
    have h1 := (hasDerivAt_id x).const_sub 1
    have h2 := hasDerivAt_pow 2 x
    have h3 : HasDerivAt M (2 * x - T) x := by
      rw [show M = (fun u => u ^ 2 + (1 - u) * T) from funext he]
      exact (h2.add (h1.mul_const T)).congr_deriv (by simp; ring)
    refine ((h2.mul (h1.pow 2)).div (h3.const_mul 2) (mul_pos two_pos hm').ne').congr_deriv ?_
    simp only [f, v, vmIntegrand, sq_sqrt hT.le, Pi.mul_apply, Pi.pow_apply, id_eq]
    change _ = _ - x ^ 2 * (1 - x) * (2 * x ^ 2 + 3 * T * (1 - x)) / (2 * M x ^ 2)
    field_simp [hm'.ne']
    rw [he x]
    ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc hd (hf.sub hv)
  rw [intervalIntegral.integral_sub hf hv] at hz
  have hG : G 1 - G 0 = 0 := by simp [G]
  rw [hG, sub_eq_zero] at hz
  change _ = ∫ x in (0 : ℝ)..1, v x
  rw [← hz]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx hmem
  rw [uIoc_of_le zero_le_one] at hmem
  have hm' := hm x (Ioc_subset_Icc_self hmem)
  have hdx : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have eq : shellArg 1 x + T = M x / (1 - x) := by
    rw [he x, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
    field_simp [hdx]
  rw [eq]
  unfold f
  field_simp [hdx, hm'.ne']
private theorem scOut_ct_node_integral {l : ℝ} (hl : 0 < l) :
    (∫ Y in (0 : ℝ)..1, ((1 - 2 * Y) / 2 * log (ladderInnerMass 1 l Y) +
      Y ^ 2 * (2 - Y) / (2 * ladderInnerMass 1 l Y))) = 1 / 4 := by
  let M := ladderInnerMass 1 l
  let G := fun x : ℝ => x * (1 - x) * log (M x) / 2
  let f := fun x : ℝ => (1 - 2 * x) / 2 * log (M x) + x ^ 2 * (2 - x) / (2 * M x)
  have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < M x := ladderInnerMass_pos one_pos hl hx
  have hG : ContinuousOn G (Icc 0 1) :=
    ((show Continuous (fun x : ℝ => x * (1 - x)) by fun_prop).continuousOn.mul
      (continuousOn_logMass hl)).div_const _
  have hf : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact ((show Continuous (fun x : ℝ => (1 - 2 * x) / 2) by fun_prop).continuousOn.mul
      (continuousOn_logMass hl)).add
        ((show Continuous (fun x : ℝ => x ^ 2 * (2 - x)) by fun_prop).continuousOn.div
          (by unfold M ladderInnerMass; fun_prop) (fun x hx => (mul_pos two_pos (hm x hx)).ne'))
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (f x - x / 2) x := by
    have hM := hm x (Ioo_subset_Icc_self hx)
    have h1 := (hasDerivAt_id x).const_sub 1
    have hM' : HasDerivAt M (2 * x - l ^ 2) x := by
      unfold M ladderInnerMass
      simp only [one_pow, mul_one]
      exact ((hasDerivAt_pow 2 x).add (h1.mul_const (l ^ 2))).congr_deriv (by simp; ring)
    refine (((hasDerivAt_id x).mul h1).mul (hM'.log hM.ne')).div_const 2 |>.congr_deriv ?_
    simp only [f, id_eq, one_mul, Pi.mul_apply]
    generalize log (M x) = L
    field_simp [hM.ne']
    unfold M ladderInnerMass
    ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG hd
    (hf.sub (intervalIntegral.intervalIntegrable_id.div_const 2))
  rw [intervalIntegral.integral_sub hf (intervalIntegral.intervalIntegrable_id.div_const 2),
    intervalIntegral.integral_div, integral_id] at hz
  have hG' : G 1 - G 0 = 0 := by simp [G]
  rw [hG'] at hz
  linarith only [hz]
theorem scOut_ct_bracket {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    (∫ Y in (0 : ℝ)..1, regOutCtF a b (ladderInnerMass 1 l Y) Y) =
      (a + b) / 4 + b / 2 * (∫ Y in (0 : ℝ)..1, (1 + Y) * log (ladderInnerMass 1 l Y)) := by
  let M := ladderInnerMass 1 l
  let f := fun x : ℝ => (1 - 2 * x) / 2 * log (M x) + x ^ 2 * (2 - x) / (2 * M x)
  let g := fun x : ℝ => (1 + x) * log (M x)
  have hf : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact ((show Continuous (fun x : ℝ => (1 - 2 * x) / 2) by fun_prop).continuousOn.mul
      (continuousOn_logMass hl)).add
        ((show Continuous (fun x : ℝ => x ^ 2 * (2 - x)) by fun_prop).continuousOn.div
          (by unfold M ladderInnerMass; fun_prop)
          (fun x hx => (mul_pos two_pos (ladderInnerMass_pos one_pos hl hx)).ne'))
  have hg : IntervalIntegrable g volume 0 1 := intervalIntegrable_mul_logMass hl (by fun_prop)
  have e : (∫ Y in (0 : ℝ)..1, regOutCtF a b (M Y) Y) =
      ∫ Y in (0 : ℝ)..1, (a + b) * f Y + b / 2 * g Y := by
    exact intervalIntegral.integral_congr fun Y _ => by unfold regOutCtF f g; ring
  rw [e, intervalIntegral.integral_add (hf.const_mul _) (hg.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    scOut_ct_node_integral hl]
  ring

end QED.ChainProof.SetCRegDisp

end
