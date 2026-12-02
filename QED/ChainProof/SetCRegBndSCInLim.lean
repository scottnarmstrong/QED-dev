/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCKSelfIn
public import QED.ChainProof.SetCKCornIn
import QED.ChainProof.SetCRegBndSelfInner
import QED.ChainProof.SetCRegBndCornerInner
import QED.ChainProof.SetCRegBndLadderLimIn
import QED.ChainProof.SetCRegBndShareLim
import QED.ChainProof.SetCKRegSIn
import QED.ChainProof.SetCKRegCIn
import QED.TwoLoop.UnitSCLimitTotal
import QED.ChainProof.SetCRegXFixedT
import QED.TwoLoop.UnitSCCornerMainBound
import QED.TwoLoop.UnitSCCornerErr
import QED.TwoLoop.UnitSCGraphCpMain
import QED.TwoLoop.UnitXCloseYXi
import QED.TwoLoop.UnitSCLimitCSwap
/-!
# The fixed spectral limit of the inner self-energy and corner placements

The common radial tail cancels the leading shell share. The finite tail
difference and the integrable radial corrections have single-pole limits.
-/

public section
open Real Set Filter Topology MeasureTheory
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain QED.ChainProof.SetCK
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitSCReduce QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegX
open QED.TwoLoop.UnitSCGraph
namespace QED.ChainProof.SetCRegDisp
private abbrev scInFilter : Filter (ℝ × ℝ) := 𝓝[>] 0 ×ˢ atTop
private theorem scIn_light (m : ℝ) :
    Tendsto (fun p : ℝ × ℝ => p.1 / m) scInFilter (𝓝 0) := by
  have hp : Tendsto (fun p : ℝ × ℝ => p.1) scInFilter (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [zero_div] using hp.div_const m
private theorem scIn_heavy {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => p.2 / m) scInFilter atTop :=
  (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
private theorem scIn_width_limit (m : ℝ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Tendsto (fun p : ℝ × ℝ => ladderInnerMass 1 (p.1 / m) x / x) scInFilter (𝓝 x) ∧
    Tendsto (fun p : ℝ × ℝ => ladderInnerMass 1 (p.2 / m) x / x) scInFilter atTop := by
  have eh (l : ℝ) : ladderInnerMass 1 l x / x = x + l ^ 2 * ((1 - x) / x) := by
    unfold ladderInnerMass
    field_simp [hx.1.ne']
  simp_rw [eh]
  have h₁ := scIn_light m
  have h₂ := scIn_heavy hm
  constructor
  · have h := ((h₁.pow 2).mul_const ((1 - x) / x)).const_add x
    simpa only [Function.comp_def, zero_pow two_ne_zero, zero_mul, add_zero] using h
  · exact tendsto_atTop_add_const_left _ x
      (((tendsto_pow_atTop two_ne_zero).comp h₂).atTop_mul_const
        (div_pos (sub_pos.mpr hx.2) hx.1))
private theorem scIn_affine_arg_light (m : ℝ)
    (u v d : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (u + v * (p.1 / m) ^ 2) / d) scInFilter (𝓝 (u / d)) := by
  have h := scIn_light m
  simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
    ((h.pow 2).const_mul v |>.const_add u).div_const d
private theorem scIn_affine_arg_heavy (m : ℝ) (hm : 0 < m) (u : ℝ) {v d : ℝ}
    (hv : 0 < v) (hd : 0 < d) :
    Tendsto (fun p : ℝ × ℝ => (u + v * (p.2 / m) ^ 2) / d) scInFilter atTop := by
  have h := scIn_heavy hm
  exact (tendsto_div_const_atTop_of_pos hd).2
    (tendsto_atTop_add_const_left _ u
      ((tendsto_const_mul_atTop_of_pos hv).2 ((tendsto_pow_atTop two_ne_zero).comp h)))
private theorem scIn_bare_deriv {T s : ℝ} (hs : 0 < s) (hT : 0 < T) :
    deriv (fun u : ℝ => 1 / (u + T)) s = -(1 / (s + T) ^ 2) := by
  have h := (((hasDerivAt_id s).add_const T).inv (add_pos hs hT).ne').deriv
  convert h using 1
  · congr 1
    ext u
    simp [one_div]
  · simp [id_eq, one_div, neg_div]
private theorem scIn_self_width_le (la : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  apply (le_div_iff₀ hx.1).2
  unfold ladderInnerMass
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg la)]
private theorem scIn_self_coeff_le {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfK1 Y x| ≤ 2 * x ∧ |selfK2 Y x| ≤ x ^ 2 := by
  have hd : 0 ≤ 1 - Y := sub_nonneg.mpr hY.2.le
  have hd₁ : 1 - Y ≤ 1 := sub_le_self _ hY.1.le
  have he : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have he₁ : 1 - x ≤ 1 := sub_le_self _ hx.1.le
  have hd₀ := mul_nonneg he hd
  have hd₂ := mul_le_of_le_one_left hd he₁
  have e₁ : selfK1 Y x = x * ((1 - x) * ((3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)) := by
    unfold selfK1
    ring
  have e₂ : selfK2 Y x = -(x ^ 2 * ((1 - x) * ((2 + (1 - x) * (1 - Y)) / 4))) := by
    unfold selfK2
    ring
  have hY₀ := hY.1.le
  have hx₀ := hx.1.le
  have hA : 0 ≤ (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 := by positivity
  have hB : 0 ≤ (2 + (1 - x) * (1 - Y)) / 4 := by positivity
  rw [e₁, e₂, abs_neg, abs_of_nonneg (mul_nonneg hx₀ (mul_nonneg he hA)),
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg he hB))]
  constructor
  · rw [mul_comm 2 x]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hA he₁).trans (by linarith only [hd₂, hY.2])) hx₀
  · calc
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hB he₁).trans (by linarith only [hd₂, hd₁])) (sq_nonneg _)
      _ = _ := mul_one _
private theorem scIn_self_weight_le (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfInnerTailWeight la Y x| ≤ 3 := by
  let h := ladderInnerMass 1 la x / x
  have hhx : x ≤ h := scIn_self_width_le la hx
  have hh := hx.1.trans_le hhx
  obtain ⟨h₁, h₂⟩ := scIn_self_coeff_le hY hx
  have h₂' : |selfK2 Y x| / h ≤ x :=
    (div_le_iff₀ hh).2 (h₂.trans (by
      simpa only [sq] using mul_le_mul_of_nonneg_left hhx hx.1.le))
  change |(selfK1 Y x + selfK2 Y x / h) / h| ≤ 3
  rw [abs_div, abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hh]
  linarith only [h₁, h₂', hhx]
private theorem scIn_tail_heavy {m T u v d : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d)
    {H : ℝ × ℝ → ℝ} (hH : Tendsto H scInFilter atTop) :
    Tendsto (fun p =>
      (photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) ((u + v * H p) / d) -
        photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) 0) / H p)
      scInFilter (𝓝 0) := by
  let G := fun p => (2 * √((u + v) / (d * T))) / √(H p)
  have hg : Tendsto G scInFilter (𝓝 0) := by
    simpa [G, div_eq_mul_inv] using
      ((tendsto_sqrt_atTop.comp hH).inv_tendsto_atTop).const_mul (2 * √((u + v) / (d * T)))
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_regRange one_pos 1, hH (eventually_ge_atTop 1)] with p hp hHp
  have hh : 0 < H p := zero_lt_one.trans_le hHp
  have hA : 0 ≤ (u + v * H p) / d := by positivity
  obtain ⟨h0, hb⟩ := photonTail_sub_le_log one_pos (div_pos hp.1 hm)
    (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT hA
  rw [one_pow, mul_one] at hb
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, abs_sub_comm, abs_of_nonneg h0]
  have hLe : (u + v * H p) / d / T ≤ (u + v) / (d * T) * H p := by
    rw [div_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hHp hu])
      (mul_nonneg hd.le hT.le)
  calc
    _ ≤ (2 * √((u + v) / (d * T) * H p)) / H p :=
      div_le_div_of_nonneg_right (hb.trans ((log_one_add_le_two_sqrt (div_nonneg hA hT.le)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLe) (by norm_num)))) hh.le
    _ = G p := by
      rw [Real.sqrt_mul (by positivity)]
      dsimp only [G]
      field_simp [hh.ne', (Real.sqrt_pos.2 hh).ne']
      rw [Real.sq_sqrt hh.le]
private theorem scIn_self_shift_eq {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (l z : ℝ) :
    selfInnerTailShift l Y x + ladderInnerMass 1 l x / x / (1 - Y) * z =
      ((Y ^ 2 + (z + Y * (1 - Y)) * x) +
        ((z + Y * (1 - Y)) * ((1 - x) / x)) * l ^ 2) / (1 - Y) := by
  unfold selfInnerTailShift ladderInnerMass
  field_simp [hx.1.ne', (sub_pos.mpr hY.2).ne']
  ring
private theorem scIn_self_photon_limits {m T Y x z : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 ≤ z) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    let s := fun l => selfInnerTailShift l Y x + ladderInnerMass 1 l x / x / (1 - Y) * z
    (Tendsto (fun p : ℝ × ℝ => R p (s (p.1 / m))) scInFilter (𝓝 (1 / (s 0 + T))) ∧
     Tendsto (fun p : ℝ × ℝ => deriv (R p) (s (p.1 / m))) scInFilter
        (𝓝 (-(1 / (s 0 + T) ^ 2)))) ∧
    (Tendsto (fun p : ℝ × ℝ => R p (s (p.2 / m))) scInFilter (𝓝 0) ∧
     Tendsto (fun p : ℝ × ℝ => deriv (R p) (s (p.2 / m))) scInFilter (𝓝 0)) := by
  intro R s
  have hd := sub_pos.mpr hY.2
  have hc := mul_pos hY.1 hd
  have hz' := add_pos_of_nonneg_of_pos hz hc
  have hn : 0 < (z + Y * (1 - Y)) * ((1 - x) / x) :=
    mul_pos hz' (div_pos (sub_pos.mpr hx.2) hx.1)
  have e (l : ℝ) := scIn_self_shift_eq hY hx l z
  have hs : 0 < s 0 := by
    dsimp only [s]
    rw [e]
    simp only [zero_pow two_ne_zero, mul_zero, add_zero]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hz' hx.1)) hd
  have hl : Tendsto (fun p : ℝ × ℝ => s (p.1 / m)) scInFilter (𝓝 (s 0)) := by
    dsimp only [s]
    simp_rw [e]
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      scIn_affine_arg_light m (Y ^ 2 + (z + Y * (1 - Y)) * x)
        ((z + Y * (1 - Y)) * ((1 - x) / x)) (1 - Y)
  have hh : Tendsto (fun p : ℝ × ℝ => s (p.2 / m)) scInFilter atTop := by
    dsimp only [s]
    simp_rw [e]
    exact scIn_affine_arg_heavy m hm _ hn hd
  exact ⟨⟨tendsto_vpPhotonT_regulators hm hT hs hl,
    by simpa only [neg_div] using tendsto_deriv_vpPhotonT_regulators hm hT hs hl⟩,
    tendsto_vpPhotonT_and_deriv_atTop hm hT hh⟩
private theorem scIn_self_corr_dom {p q T Y x z : ℝ} (l : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    let c := Y * (1 - Y)
    |selfInnerRadialCorrection (vpPhotonT 1 p q T) l Y x z| ≤ 10 * c / (z + c) ^ 2 := by
  intro c
  let d := 1 - Y
  let h := ladderInnerMass 1 l x / x
  let a := z + c
  let R := vpPhotonT 1 p q T
  let s := selfInnerTailShift l Y x + h / d * z
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have ha : 0 < a := add_pos hz hc
  have hhx : x ≤ h := scIn_self_width_le l hx
  have hh := hx.1.trans_le hhx
  have hlow : a * h / d ≤ s := by
    have es : s = (Y ^ 2 + a * h) / d := by
      dsimp only [s, selfInnerTailShift, a, c, d, h]
      ring
    rw [es]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hd.le
  have hs := (div_pos (mul_pos ha hh) hd).trans_le hlow
  have hx0 := hx.1.le
  have hcA : c / a ≤ 1 := (div_le_one ha).2 (le_add_of_nonneg_left hz.le)
  have hcA₀ : 0 ≤ c / a := div_nonneg hc.le ha.le
  have hratio : |(1 - c / a) ^ 2 - 1| ≤ 2 * (c / a) := by
    refine abs_le.2 ⟨by nlinarith only [sq_nonneg (c / a)], ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hcA hcA₀, hcA₀]
  have hR₀ := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  have hR₁ : R s ≤ 1 / (s + T) := by
    simpa only [one_pow, mul_one] using vpPhotonT_le_single one_pos hp hpq hT hs.le
  have hD₁ : a * h / d * |deriv R s| ≤ 3 / (s + T) := by
    refine (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans ?_
    simpa only [one_pow, mul_one] using mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs
  obtain ⟨h₁, h₂⟩ := scIn_self_coeff_le hY hx
  have h₂' : |selfK2 Y x| / h ≤ x :=
    (div_le_iff₀ hh).2 (h₂.trans (by
      simpa only [sq] using mul_le_mul_of_nonneg_left hhx hx.1.le))
  have hhead : |selfInnerRadialHead R l Y x z| ≤ 5 * x / d * (1 / (s + T)) := by
    have e : |selfK2 Y x| / d ^ 2 * (a * |deriv R s|) =
        |selfK2 Y x| / h / d * (a * h / d * |deriv R s|) := by
      field_simp [hh.ne', hd.ne']
    change |selfK1 Y x / d * R s - selfK2 Y x / d ^ 2 * (a * deriv R s)| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg hR₀, abs_mul, abs_div,
      abs_of_pos (pow_pos hd 2), abs_mul, abs_of_pos ha, e]
    calc
      _ ≤ ((2 * x) / d * (1 / (s + T))) + (x / d * (3 / (s + T))) :=
        add_le_add
          (mul_le_mul (div_le_div_of_nonneg_right h₁ hd.le) hR₁ hR₀ (by positivity))
          (mul_le_mul (div_le_div_of_nonneg_right h₂' hd.le) hD₁ (by positivity)
            (by positivity))
      _ = _ := by ring
  change |((1 - c / a) ^ 2 - 1) * selfInnerRadialHead R l Y x z| ≤ _
  rw [abs_mul]
  have hlow' : a * x / d ≤ s + T :=
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhx ha.le) hd.le).trans hlow).trans
      (le_add_of_nonneg_right hT.le)
  calc
    _ ≤ 2 * (c / a) * (5 * x / d * (1 / (s + T))) :=
      mul_le_mul hratio hhead (abs_nonneg _) (by positivity)
    _ ≤ 2 * (c / a) * (5 * x / d * (1 / (a * x / d))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (div_pos (mul_pos ha hx.1) hd) hlow') (by positivity))
        (by positivity)
    _ = _ := by change _ = 10 * c / a ^ 2; field_simp [ha.ne', hd.ne', hx.1.ne']; norm_num
private theorem scIn_self_corr_kernel {T Y x : ℝ} (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) {z : ℝ} (hz : 0 ≤ z)
    (m : ℝ) (hm : 0 < m) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    let B := fun u : ℝ => 1 / (u + T)
    Tendsto (fun p => selfInnerRadialCorrection (R p) (p.1 / m) Y x z)
      scInFilter (𝓝 (selfInnerRadialCorrection B 0 Y x z)) ∧
    Tendsto (fun p => selfInnerRadialCorrection (R p) (p.2 / m) Y x z)
      scInFilter (𝓝 0) := by
  intro R B
  let c := Y * (1 - Y)
  let d := 1 - Y
  let k := (1 - c / (z + c)) ^ 2 - 1
  let s := selfInnerTailShift 0 Y x + ladderInnerMass 1 0 x / x / d * z
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hh := hx.1.trans_le (scIn_self_width_le 0 hx)
  have hs : 0 < s :=
    add_pos_of_pos_of_nonneg (div_pos (by positivity) hd) (by positivity)
  have e := scIn_bare_deriv hs hT
  obtain ⟨⟨hR, hD⟩, hR', hD'⟩ := scIn_self_photon_limits hm hT hY hx hz
  constructor
  · have H := ((hR.const_mul (selfK1 Y x / d)).sub
        ((hD.const_mul (z + c)).const_mul (selfK2 Y x / d ^ 2))).const_mul k
    simpa only [selfInnerRadialCorrection, selfInnerRadialHead, R, B, k, c, d, ← e, s] using H
  · have H := ((hR'.const_mul (selfK1 Y x / d)).sub
        ((hD'.const_mul (z + c)).const_mul (selfK2 Y x / d ^ 2))).const_mul k
    simpa only [selfInnerRadialCorrection, selfInnerRadialHead, R, k, c, d, mul_zero, sub_zero]
      using H
private theorem scIn_self_corr_dom_integral {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ => 10 * c / (z + c) ^ 2) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), 10 * c / (z + c) ^ 2) = 10 := by
  let g := fun t : ℝ => (10 * c) * t ^ (-2 : ℝ)
  have he (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : 10 * c / (z + c) ^ 2 = g (z + c) := by
    dsimp only [g]
    simp only [Real.rpow_neg (show 0 ≤ z + c from (add_pos hz hc).le)]
    rw [Real.rpow_two, div_eq_mul_inv]
  have hg : IntegrableOn g (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  refine ⟨?_, ?_⟩
  · rw [integrableOn_congr_fun he measurableSet_Ioi, ← integrableOn_Ioi_shift_iff g c]
    exact hg
  · rw [setIntegral_congr_fun measurableSet_Ioi he, ← integral_Ioi_shift g c, integral_const_mul]
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp [hc.ne']
private theorem scIn_self_correction_limits {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    let B := fun u : ℝ => 1 / (u + T)
    (Tendsto (fun p => ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection (R p) (p.1 / m) Y x z)
       scInFilter (𝓝 (∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection B 0 Y x z))) ∧
    (Tendsto (fun p => ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection (R p) (p.2 / m) Y x z)
       scInFilter (𝓝 0)) := by
  intro R B
  let c := Y * (1 - Y)
  let D := fun z : ℝ => 10 * c / (z + c) ^ 2
  have hD := (scIn_self_corr_dom_integral (mul_pos hY.1 (sub_pos.mpr hY.2))).1
  have hM (p : ℝ × ℝ) (l : ℝ) : Measurable (selfInnerRadialCorrection (R p) l Y x) := by
    have hR : Measurable (R p) := (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
      (measurable_const.prodMk measurable_id)
    have hderiv := measurable_deriv (R p)
    unfold selfInnerRadialCorrection selfInnerRadialHead
    fun_prop
  have hb (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (l : ℝ) :
      ∀ᵐ z ∂volume.restrict (Ioi 0), ‖selfInnerRadialCorrection (R p) l Y x z‖ ≤ D z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact scIn_self_corr_dom l (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT hY hx hz
  constructor
  · refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun p => (hM p _).aestronglyMeasurable) ?_ hD ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp using hb p hp _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (scIn_self_corr_kernel hT hY hx (le_of_lt hz) m hm).1
  · have H := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := scInFilter) (F := fun p z => selfInnerRadialCorrection (R p) (p.2 / m) Y x z)
      (f := fun _ => (0 : ℝ)) D
      (.of_forall fun p => (hM p _).aestronglyMeasurable)
      (by filter_upwards [eventually_regRange one_pos 1] with p hp using hb p hp _) hD
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact (scIn_self_corr_kernel hT hY hx (le_of_lt hz) m hm).2)
    simpa only [integral_zero] using H
private noncomputable def scInSelfSlice (R : ℝ → ℝ) (l Y x : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), selfDressedRadial R false (l ^ 2) Y x z) -
    selfInnerTailWeight l Y x * photonTail R 0
private noncomputable def scInSelfBare (T Y x : ℝ) : ℝ :=
  let B := fun u : ℝ => 1 / (u + T)
  selfInnerTailWeight 0 Y x * (-log (1 + selfInnerTailShift 0 Y x / T)) +
    selfInnerEndpoint B 0 Y x + (∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection B 0 Y x z)
private theorem scIn_self_slice_limits {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    Tendsto (fun p => scInSelfSlice (R p) (p.1 / m) Y x) scInFilter (𝓝 (scInSelfBare T Y x)) ∧
    Tendsto (fun p => scInSelfSlice (R p) (p.2 / m) Y x) scInFilter (𝓝 0) := by
  intro R
  let H := fun l => ladderInnerMass 1 l x / x
  let A := fun l => selfInnerTailShift l Y x
  let F := fun l => selfInnerTailWeight l Y x
  let d := 1 - Y
  let c := Y * d
  let B := fun u : ℝ => 1 / (u + T)
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hH (l : ℝ) : 0 < H l := hx.1.trans_le (scIn_self_width_le l hx)
  have hA (l : ℝ) : 0 ≤ A l := by
    change 0 ≤ (Y ^ 2 + c * H l) / d
    have := hH l
    positivity
  have hAc : Continuous A := by unfold A selfInnerTailShift ladderInnerMass; fun_prop
  have hFc : ContinuousAt F 0 := by
    have hHc : Continuous H := by unfold H ladderInnerMass; fun_prop
    exact (continuousAt_const.add (continuousAt_const.div hHc.continuousAt (hH 0).ne')).div
      hHc.continuousAt (hH 0).ne'
  have ha := scIn_light m
  have hA₁ := hAc.continuousAt.tendsto.comp ha
  have hF₁ := hFc.tendsto.comp ha
  have htail := tendsto_vpPhotonTail_diff_moving hm hT (hA 0) hA₁ (.of_forall fun p => hA _)
  have htail₁ := hF₁.mul htail.neg
  obtain ⟨⟨hR, _⟩, hR', _⟩ := scIn_self_photon_limits hm hT hY hx (z := 0) le_rfl
  simp only [mul_zero, add_zero] at hR hR'
  have hcoef₁ := ((tendsto_const_nhds (x := selfK2 Y x)).div
    ((show Continuous H by unfold H ladderInnerMass; fun_prop).continuousAt.tendsto.comp ha)
    (hH 0).ne').mul_const Y
  have hh : Tendsto (fun p : ℝ × ℝ => H (p.2 / m)) scInFilter atTop :=
    (scIn_width_limit m hm hx).2
  have hcoef₂ := ((tendsto_const_nhds (x := selfK2 Y x)).div_atTop hh).mul_const Y
  have hhead := scIn_tail_heavy hm hT (sq_nonneg Y) hc.le hd hh
  have htail₂ := ((tendsto_const_nhds (x := selfK1 Y x)).add
    ((tendsto_const_nhds (x := selfK2 Y x)).div_atTop hh)).mul hhead
  obtain ⟨hcor₁, hcor₂⟩ := scIn_self_correction_limits hm hT hY hx
  have he (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (l : ℝ) :
      scInSelfSlice (R p) l Y x =
        F l * (photonTail (R p) (A l) - photonTail (R p) 0) + selfInnerEndpoint (R p) l Y x +
          ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection (R p) l Y x z := by
    unfold scInSelfSlice
    rw [(integral_selfInner_radial_eq l (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le)
      hT hY hx).2]
    change F l * photonTail (R p) (A l) + _ + _ - F l * photonTail (R p) 0 = _
    ring
  constructor
  · have hh₁ := (htail₁.add (hcoef₁.mul hR)).add hcor₁
    change Tendsto _ scInFilter (𝓝 (F 0 * -log (1 + A 0 / T) +
      selfK2 Y x / H 0 * Y * B (A 0) +
        ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection B 0 Y x z))
    refine hh₁.congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    rw [he p hp]
    simp only [Function.comp_apply, Pi.div_apply, selfInnerEndpoint, A, H, R]
    ring
  · have hh₂ := (htail₂.add (hcoef₂.mul hR')).add hcor₂
    simp only [mul_zero, add_zero] at hh₂
    refine hh₂.congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    rw [he p hp]
    simp only [F, A, H, c, d, selfInnerTailWeight, selfInnerTailShift, selfInnerEndpoint, R]
    ring
private theorem scIn_self_slice_measurable (R : ℝ → ℝ) (hR : Measurable R) (l : ℝ) :
    Measurable (Function.uncurry (scInSelfSlice R l)) := by
  have hD' := measurable_deriv R
  have hrad : Measurable fun u : (ℝ × ℝ) × ℝ =>
      selfDressedRadial R false (l ^ 2) u.1.1 u.1.2 u.2 := by
    unfold selfDressedRadial selfDocDressed selfDocA1 selfDocA2
    simp only [Bool.false_eq_true, ite_false]
    fun_prop
  have hJ := (hrad.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))).measurable
  have hW : Measurable fun u : ℝ × ℝ => selfInnerTailWeight l u.1 u.2 := by
    unfold selfInnerTailWeight ladderInnerMass selfK1 selfK2
    fun_prop
  exact hJ.sub (hW.mul_const _)
private theorem scIn_self_slice_bound {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (l : ℝ) {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |scInSelfSlice (vpPhotonT 1 a b T) l Y x| ≤ 14 / (√(1 - Y) * √T) + (1 / T + 10) := by
  let R := vpPhotonT 1 a b T
  let h := ladderInnerMass 1 l x / x
  let c := Y * (1 - Y)
  have hc := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hhx : x ≤ h := scIn_self_width_le l hx
  have hh := hx.1.trans_le hhx
  have hA : 0 ≤ selfInnerTailShift l Y x :=
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hc.le hh.le)) (sub_pos.mpr hY.2).le
  have hRb := vpPhotonT_le_single one_pos ha hab hT hA
  rw [one_pow, mul_one] at hRb
  have hRb' : R (selfInnerTailShift l Y x) ≤ 1 / T :=
    hRb.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hA))
  have hR₀ := vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hA
  have hk : |selfK2 Y x| / h ≤ x :=
    (div_le_iff₀ hh).2 ((scIn_self_coeff_le hY hx).2.trans
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hhx hx.1.le))
  have hEnd : |selfInnerEndpoint R l Y x| ≤ 1 / T := by
    unfold selfInnerEndpoint
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hh, abs_of_pos hY.1, abs_of_nonneg hR₀]
    refine (mul_le_of_le_one_left hR₀ ?_).trans hRb'
    exact (mul_le_mul_of_nonneg_right hk hY.1.le).trans
      ((mul_le_of_le_one_left hY.1.le hx.2.le).trans hY.2.le)
  have hCor : |∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection R l Y x z| ≤ 10 := by
    obtain ⟨hi, he⟩ := scIn_self_corr_dom_integral hc
    rw [← Real.norm_eq_abs, ← he]
    exact norm_integral_le_of_norm_le hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_eq_abs]
      exact scIn_self_corr_dom l ha hab hT hY hx hz)
  unfold scInSelfSlice
  rw [(integral_selfInner_radial_eq l ha hab hT hY hx).2]
  have hTail := abs_self_radial_tail_sub_le l ha hab hT hY hx
  let W := selfInnerTailWeight l Y x
  let A := selfInnerTailShift l Y x
  let b := selfInnerEndpoint R l Y x
  let e := ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection R l Y x z
  change |W * photonTail R A + b + e - W * photonTail R 0| ≤ _
  rw [show W * photonTail R A + b + e - W * photonTail R 0 =
    W * (photonTail R A - photonTail R 0) + (b + e) by ring]
  exact (abs_add_le ..).trans (add_le_add hTail ((abs_add_le ..).trans (add_le_add hEnd hCor)))
private theorem scIn_self_integral {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    Tendsto (fun p => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      scInSelfSlice (R p) (p.1 / m) Y x - scInSelfSlice (R p) (p.2 / m) Y x)
      scInFilter (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scInSelfBare T Y x)) := by
  intro R
  let D := fun Y : ℝ => 28 / (√(1 - Y) * √T)
  have hD : IntegrableOn D (Ioo 0 1) := by
    refine IntegrableOn.congr_fun
      (QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt_one_sub.const_mul (28 / √T))
      (fun Y _ => ?_) measurableSet_Ioo
    unfold D
    ring
  have hMeas (p : ℝ × ℝ) (l : ℝ) := scIn_self_slice_measurable (R p)
    ((measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
      (measurable_const.prodMk measurable_id)) l
  refine tendsto_setC_iterated_unit_integral (E := fun _ => 2 * (1 / T + 10)) hD
    (integrableOn_const (by simp)) (.of_forall fun p => (hMeas p _).sub (hMeas p _)) ?_ ?_
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    intro Y hY x hx
    rw [Real.norm_eq_abs]
    have hb (l : ℝ) := scIn_self_slice_bound (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT l hY hx
    refine (abs_sub ..).trans ((add_le_add (hb _) (hb _)).trans ?_)
    dsimp only [D]
    apply le_of_eq
    ring
  · intro Y hY x hx
    obtain ⟨ha, hb⟩ := scIn_self_slice_limits hm hT hY hx
    simpa only [sub_zero] using ha.sub hb
private noncomputable def scInCornerArg (l y3 y4 x r : ℝ) : ℝ :=
  ((y3 + y4) ^ 2 + r * x + l ^ 2 * (r * (1 - x) / x - y3 * y4)) / (1 - (y3 + y4))
private noncomputable def scInCornerErr (R : ℝ → ℝ) (l y3 y4 x r : ℝ) : ℝ :=
  let d := 1 - (y3 + y4)
  (- (cornerRadialCoeff2 y3 y4 x r / d ^ 2)) * deriv R (scInCornerArg l y3 y4 x r) +
    (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d * R (scInCornerArg l y3 y4 x r)
private noncomputable def scInCornerSlice (R : ℝ → ℝ) (l y3 y4 x : ℝ) : ℝ :=
  (∫ r in Ioi (cornerLower y3 y4 x), cornerDressedRadial R false (l ^ 2) y3 y4 x r) -
    cornerC0 x / (ladderInnerMass 1 l x / x) * photonTail R 0
private noncomputable def scInCornerBare (T y3 y4 x : ℝ) : ℝ :=
  let β := cornerLower y3 y4 x
  cornerC0 x / x * (-log (1 + scInCornerArg 0 y3 y4 x β / T)) +
    (∫ r in Ioi β, scInCornerErr (fun u => 1 / (u + T)) 0 y3 y4 x r)
private noncomputable def scInCornerWeight (y : ℝ × ℝ) : ℝ :=
  (√(1 - (y.1 + y.2)) * √y.1 * √y.2)⁻¹
private theorem scIn_corner_weight :
    IntegrableOn scInCornerWeight innerTriangle := by
  let f := fun Y : ℝ => (√(1 - Y))⁻¹
  let g := fun ξ : ℝ => (√ξ * √(1 - ξ))⁻¹
  have hi : IntegrableOn (fun q : ℝ × ℝ => f q.1 * g q.2) unitSquare := by
    rw [unitSquare, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integrableOn_inv_sqrt_one_sub.mul_prod integrableOn_inv_sqrt_mul
  have e (Y ξ : ℝ) (hY : Y ∈ Ioo 0 1) (hξ : ξ ∈ Ioo 0 1) :
      Y * scInCornerWeight (Y * ξ, Y * (1 - ξ)) = f Y * g ξ := by
    have eY : Y * ξ + Y * (1 - ξ) = Y := by ring
    simp only [scInCornerWeight, f, g, eY, sqrt_mul hY.1.le]
    have ha := sqrt_pos.2 hY.1
    have hb := sqrt_pos.2 hξ.1
    have hc := sqrt_pos.2 (sub_pos.mpr hY.2)
    have hd := sqrt_pos.2 (sub_pos.mpr hξ.2)
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
    exact (sq_sqrt hY.1.le).symm
  apply (integrableOn_triangle_iff _).2
  refine hi.congr_fun (fun q hq => ?_) measurableSet_unitSquare
  obtain ⟨hq1, hq2⟩ := hq
  have ee : q.1 - q.1 * q.2 = q.1 * (1 - q.2) := by ring
  rw [yxiMap, ee, e _ _ hq1 hq2]
private theorem scIn_corner_slice_data {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {y3 y4 x : ℝ} (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := vpPhotonT 1 p q T
    let W := cornerC0 x / (ladderInnerMass 1 la x / x)
    let f := cornerDressedRadial R false (la ^ 2) y3 y4 x
    let β := cornerLower y3 y4 x
    IntegrableOn f (Ioi β) ∧
      (∫ r in Ioi β, f r) =
        W * photonTail R (scInCornerArg la y3 y4 x β) +
          (∫ r in Ioi β, scInCornerErr R la y3 y4 x r) ∧
      (let Y := y3 + y4
       let d := 1 - Y
       let D := fun r => (3 * x / (4 * √T * √d)) * (1 / ((Y ^ 2 + x * r) * √(Y ^ 2 + x * r))) +
          (9 * x / (16 * √T * √d * √x)) * (1 / (r * √r))
       IntegrableOn D (Ioi β) ∧ ∀ r ∈ Ioi β, |scInCornerErr R la y3 y4 x r| ≤ D r) ∧
      |(∫ r in Ioi β, f r) - W * photonTail R 0| ≤ 3 * scInCornerWeight (y3, y4) / √T := by
  intro R W f β
  let Y := y3 + y4
  let d := 1 - Y
  let h := ladderInnerMass 1 la x / x
  let M := cornerMass la 0 y3 y4
  let A := (M + β * h) / d
  let K := √T
  let a := fun r => r * (1 - x) / x - y3 * y4
  let s := scInCornerArg la y3 y4 x
  let l := fun r => cornerC0 x / d * R (s r)
  let err := scInCornerErr R la y3 y4 x
  let cube := fun v : ℝ => 1 / (v * √v)
  let D1 := fun r => (3 * x / (4 * K * √d)) * cube (Y ^ 2 + x * r)
  let D2 := fun r => (9 * x / (16 * K * √d * √x)) * cube r
  have hx0 := hx.1
  have hd : 0 < d := sub_pos.mpr hY
  have hY0 : 0 < Y := add_pos h3 h4
  have hK : 0 < K := sqrt_pos.2 hT
  have hRd : 0 < √d := sqrt_pos.2 hd
  have hRx : 0 < √x := sqrt_pos.2 hx.1
  have hh : 0 < h := hx.1.trans_le (scIn_self_width_le la hx)
  have hβ : 0 < β := (cornerG_pos h3 hY).trans_le (le_max_left _ _)
  have hA : 0 ≤ A := div_nonneg (corner_radial_endpoint_nonneg h3 h4 hY hx) hd.le
  have eA : M / d + h / d * β = A := by dsimp only [A]; ring
  have eS (r : ℝ) : s r = M / d + h / d * r := by
    dsimp only [s, scInCornerArg, M, h, Y, d, a, cornerMass, ladderInnerMass]
    field_simp [hx.1.ne', hd.ne']
    ring
  have hLi : IntegrableOn l (Ioi β) := by
    dsimp only [l]
    simp_rw [eS]
    refine Integrable.const_mul ((corner_affine_Ioi (div_pos hh hd) R).1.mpr ?_) _
    rw [eA, integrableOn_Ioi_shift_iff R A]
    simpa only [add_comm A] using integrableOn_vpPhotonT_shift hp (hp.trans_le hpq) hT one_pos hA
  have eL : (∫ r in Ioi β, l r) = W * photonTail R A := by
    dsimp only [l]
    simp_rw [eS]
    rw [integral_const_mul, (corner_affine_Ioi (div_pos hh hd) R).2, eA,
      integral_Ioi_shift R A, photonTail]
    dsimp only [W]
    change _ = _ / h * _
    field_simp [hd.ne', hh.ne']
    simp only [add_comm A]
  have hYβ : 0 < Y ^ 2 + x * β := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hx0 hβ)
  have hi1 := corner_inv_cube_integral hYβ
  have hi2 := corner_inv_cube_integral hβ
  have hiD1 : IntegrableOn D1 (Ioi β) :=
    ((corner_affine_Ioi hx.1 cube).1.mpr hi1.1).const_mul _
  have hiD2 : IntegrableOn D2 (Ioi β) := hi2.1.const_mul _
  have hdom (r : ℝ) (hr : r ∈ Ioi β) : |err r| ≤ D1 r + D2 r := by
    let u := Y ^ 2 + x * r
    obtain ⟨hr', -, ha⟩ := corner_radial_widths h3 hY hx hr
    have hu : 0 < u := by dsimp only [u]; positivity
    have hs0 : u / d ≤ s r := by
      change u / d ≤ (Y ^ 2 + r * x + la ^ 2 * a r) / d
      apply div_le_div_of_nonneg_right _ hd.le
      linarith only [mul_nonneg (sq_nonneg la) ha.le, mul_comm x r]
    have hs := (div_pos hu hd).trans_le hs0
    have hxr : 0 < x * r := mul_pos hx.1 hr'
    have hsu : x*r/d ≤ s r :=
      (div_le_div_of_nonneg_right (by dsimp only [u]; linarith only [sq_nonneg Y]) hd.le).trans hs0
    obtain ⟨hR, hD⟩ := cornerPhoton_sqrt_bounds hp hpq hT hs
    have hR0 : 0 ≤ R (s r) := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
    have hR' : R (s r) ≤ 1 / (2 * K * √(x * r / d)) :=
      hR.trans (one_div_le_one_div_of_le (by positivity)
        (by gcongr))
    have hD' : |deriv R (s r)| ≤ 3 / (2 * K * (u / d * √(u / d))) := hD.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr))
    obtain ⟨hc2, hc1⟩ := abs_cornerRadial_coefficients_le h3 h4 hY hx hr
    have h1 : |-(cornerRadialCoeff2 y3 y4 x r / d ^ 2) * deriv R (s r)| ≤ D1 r := by
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg d)]
      calc
        _ ≤ (x / 2 / d ^ 2) * (3 / (2 * K * (u / d * √(u / d)))) :=
          mul_le_mul (div_le_div_of_nonneg_right hc2 (sq_nonneg d)) hD' (abs_nonneg _)
            (by positivity)
        _ = D1 r := by
          dsimp only [D1, cube]
          change _ = _ * (1 / (u * √u))
          rw [sqrt_div hu.le]
          field_simp [hd.ne', hRd.ne', hu.ne', (sqrt_pos.2 hu).ne', hK.ne']
          rw [sq_sqrt hd.le]
          ring
    have h2 : |(cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d * R (s r)| ≤ D2 r := by
      rw [abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg hR0]
      calc
        _ ≤ (9 * x / (8 * r) / d) * (1 / (2 * K * √(x * r / d))) :=
          mul_le_mul (div_le_div_of_nonneg_right hc1 hd.le) hR' hR0 (by positivity)
        _ = D2 r := by
          dsimp only [D2, cube]
          rw [sqrt_div hxr.le, sqrt_mul hx.1.le]
          field_simp [hd.ne', hRd.ne', hRx.ne', hr'.ne', (sqrt_pos.2 hr').ne', hK.ne']
          rw [sq_sqrt hd.le]
          ring
    exact (abs_add_le ..).trans (add_le_add h1 h2)
  have hRFun : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hErr : IntegrableOn err (Ioi β) := by
    refine (hiD1.add hiD2).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold err scInCornerErr scInCornerArg cornerRadialCoeff2 cornerRadialCoeff1
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.norm_eq_abs (err r) ▸ hdom r hr
  have ef (r : ℝ) (hr : r ∈ Ioi β) : f r = l r + err r := by
    dsimp only [f]
    rw [cornerDressedRadial_eq_coefficients R false _ h3 hY hx hr]
    have ed : 1 - y3 - y4 = d := by dsimp only [d, Y]; ring
    simp only [Bool.false_eq_true, ite_false, ed]
    change _ = l r + err r
    dsimp only [l, err, scInCornerErr, s, scInCornerArg, Y, a, d]
    ring
  have hInt : IntegrableOn f (Ioi β) :=
    (hLi.add hErr).congr_fun (fun r hr => (ef r hr).symm) measurableSet_Ioi
  have eI : (∫ r in Ioi β, f r) = W * photonTail R A + ∫ r in Ioi β, err r := by
    rw [setIntegral_congr_fun measurableSet_Ioi ef, integral_add hLi hErr, eL]

  refine ⟨hInt, ?_, ⟨hiD1.add hiD2, hdom⟩, ?_⟩
  · change _ = W * photonTail R (s β) + (∫ r in Ioi β, err r)
    rw [eI, eS β, eA]
  let V := scInCornerWeight (y3, y4)
  have h3' := sqrt_pos.2 h3
  have h4' := sqrt_pos.2 h4
  have h34 : √y3 * √y4 ≤ Y / 2 := by
    dsimp only [Y]
    nlinarith only [sq_nonneg (√y3 - √y4), sq_sqrt h3.le, sq_sqrt h4.le]
  have h34' : √y3 * √y4 ≤ 1 / 2 := h34.trans (by linarith only [hY])
  have hV : 0 ≤ V := by unfold V scInCornerWeight; positivity
  have hVd : 2 / (√d * K) ≤ V / K := by
    dsimp only [V, scInCornerWeight, d, Y]
    rw [inv_eq_one_div, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h := mul_le_mul_of_nonneg_left h34' (show 0 ≤ √d * K by positivity)
    dsimp only [d, Y] at h
    linarith only [show 2 * (√(1 - (y3 + y4)) * √y3 * √y4 * K) ≤
      √(1 - (y3 + y4)) * K by nlinarith only [h]]
  have hTail :
      |W * (photonTail R A - photonTail R 0)| ≤ V / K :=
    (abs_corner_radial_tail_sub_le la hp hpq hT h3 h4 hY hx).trans hVd
  have hYroot : Y ≤ √(Y^2 + x*β) := by
    have h := sqrt_le_sqrt (le_add_of_nonneg_right (a := Y ^ 2)
      (mul_nonneg hx0.le hβ.le))
    rwa [sqrt_sq hY0.le] at h
  have hβroot : √x * √y3 * √y4 ≤ √β := by
    have hβe : y3*y4*x/(1-x) ≤ β := le_max_right _ _
    have hl : x*y3*y4 ≤ β := by
      refine le_trans ?_ hβe
      apply (le_div_iff₀ (sub_pos.mpr hx.2)).2
      have hh := mul_le_mul_of_nonneg_left (show 1-x ≤ 1 by linarith only [hx.1])
        (show 0 ≤ x*y3*y4 by positivity)
      nlinarith only [hh]
    simpa only [sqrt_mul (mul_nonneg hx.1.le h3.le), sqrt_mul hx.1.le] using sqrt_le_sqrt hl
  have hI1 : (∫ r in Ioi β, D1 r) ≤ (3 / 4) * (V / K) := by
    dsimp only [D1]
    rw [integral_const_mul, (corner_affine_Ioi (A := Y^2) (β := β) hx.1 cube).2, hi1.2]
    calc
      _ = 3 / (2 * K * √d * √(Y ^ 2 + x * β)) := by
        field_simp [hK.ne', hRd.ne', hx.1.ne',
          (sqrt_pos.2 hYβ).ne']
        norm_num
      _ ≤ 3 / (2 * K * √d * Y) := by gcongr
      _ ≤ (3 / 4) * (V / K) := by
        dsimp only [V, scInCornerWeight, d, Y]
        rw [inv_eq_one_div, div_div, ← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_le_mul_of_nonneg_left h34 (show 0 ≤ K * √d by positivity)
        dsimp only [d, Y] at h
        nlinarith only [h]
  have hI2 : (∫ r in Ioi β, D2 r) ≤ (9 / 8) * (V / K) := by
    dsimp only [D2]
    rw [integral_const_mul, hi2.2]
    dsimp only [V, scInCornerWeight, d, Y]
    rw [inv_eq_one_div, div_div, ← mul_div_assoc]
    have hβ' := sqrt_pos.2 hβ
    have hx2 := sq_sqrt hx.1.le
    calc
      _ = (9 / 8) * √x / (K * √(1 - (y3+y4)) * √β) := by
        change _ = _ / (K * √d * √β)
        field_simp [hK.ne', hRd.ne', hRx.ne', hβ'.ne']
        change x * 2 * 8 * √d = 16 * √d * √x ^ 2
        have hh := congrArg (fun t => t * √d * 16) hx2
        nlinarith only [hh]
      _ ≤ _ := by
        rw [show (9 / 8 : ℝ) * (1 / (√(1 - (y3 + y4)) * √y3 * √y4 * K)) =
          (9 / 8) / (√(1 - (y3 + y4)) * √y3 * √y4 * K) by ring]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_le_mul_of_nonneg_left hβroot (show 0 ≤ (9 / 8) * K * √d by positivity)
        dsimp only [d, Y] at h
        nlinarith only [h]
  have hn := norm_integral_le_of_norm_le (hiD1.add hiD2) (f := err) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hdom r hr)
  change ‖∫ r in Ioi β, err r‖ ≤ ∫ r in Ioi β, D1 r + D2 r at hn
  rw [Real.norm_eq_abs, integral_add hiD1 hiD2] at hn
  rw [eI, show W * photonTail R A + (∫ r in Ioi β, err r) - W * photonTail R 0 =
    W * (photonTail R A - photonTail R 0) + ∫ r in Ioi β, err r by ring]
  apply (abs_add_le ..).trans
  change _ ≤ 3 * V / K
  rw [mul_div_assoc]
  linarith only [hTail, hn, hI1, hI2, div_nonneg hV hK.le]
private theorem scIn_corner_slice_limits {m T y3 y4 x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    Tendsto (fun p => scInCornerSlice (R p) (p.1 / m) y3 y4 x)
      scInFilter (𝓝 (scInCornerBare T y3 y4 x)) ∧
    Tendsto (fun p => scInCornerSlice (R p) (p.2 / m) y3 y4 x) scInFilter (𝓝 0) := by
  intro R
  let B := fun u : ℝ => 1 / (u + T)
  let Y := y3 + y4
  let d := 1 - Y
  let β := cornerLower y3 y4 x
  let H := fun l => ladderInnerMass 1 l x / x
  let A := fun l => scInCornerArg l y3 y4 x β
  let s := fun l => scInCornerArg l y3 y4 x
  let v := fun r => r * (1 - x) / x - y3 * y4
  let D := fun r => (3 * x / (4 * √T * √d)) * (1 / ((Y ^ 2 + x * r) * √(Y ^ 2 + x * r))) +
    (9 * x / (16 * √T * √d * √x)) * (1 / (r * √r))
  have hd : 0 < d := sub_pos.mpr hY
  have hβ : 0 < β := (cornerG_pos h3 hY).trans_le (le_max_left _ _)
  have he (l r : ℝ) : s l r = (Y ^ 2 + r * x + v r * l ^ 2) / d := by
    unfold s scInCornerArg
    ring
  have hA (l : ℝ) : 0 ≤ A l := by
    have e : s l β = (cornerMass l 0 y3 y4 + β * H l) / d := by
      rw [he]
      unfold cornerMass H ladderInnerMass v
      field_simp [hx.1.ne', hd.ne']
      ring
    change 0 ≤ s l β
    rw [e]
    exact div_nonneg (corner_radial_endpoint_nonneg h3 h4 hY hx) hd.le
  have hs₀ (r : ℝ) (hr : 0 < r) : 0 < s 0 r := by
    rw [he, zero_pow two_ne_zero, mul_zero, add_zero]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr hx.1)) hd
  have hsl (r : ℝ) : Tendsto (fun p : ℝ × ℝ => s (p.1 / m) r) scInFilter (𝓝 (s 0 r)) := by
    simp_rw [he]
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      scIn_affine_arg_light m (Y ^ 2 + r * x) (v r) d
  have hsh (r : ℝ) (hr : β < r) :
      Tendsto (fun p : ℝ × ℝ => s (p.2 / m) r) scInFilter atTop := by
    simp_rw [he]
    exact scIn_affine_arg_heavy m hm _ (corner_radial_widths h3 hY hx hr).2.2 hd
  have hMeas (p : ℝ × ℝ) (l : ℝ) : Measurable (scInCornerErr (R p) l y3 y4 x) := by
    have hR : Measurable (R p) := (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
      (measurable_const.prodMk measurable_id)
    have hDeriv := measurable_deriv (R p)
    unfold scInCornerErr scInCornerArg cornerRadialCoeff2 cornerRadialCoeff1
    fun_prop
  have hb (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (l : ℝ) :
      ∀ᵐ r ∂volume.restrict (Ioi β), ‖scInCornerErr (R p) l y3 y4 x r‖ ≤ D r := by
    have hi := scIn_corner_slice_data l (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT h3 h4 hY hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact hi.2.2.1.2 r hr
  have hDi : IntegrableOn D (Ioi β) :=
    (scIn_corner_slice_data 0 one_pos le_rfl hT h3 h4 hY hx).2.2.1.1
  have hi₁ : Tendsto (fun p => ∫ r in Ioi β, scInCornerErr (R p) (p.1 / m) y3 y4 x r)
      scInFilter (𝓝 (∫ r in Ioi β, scInCornerErr B 0 y3 y4 x r)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun p => (hMeas p _).aestronglyMeasurable)
      (by filter_upwards [eventually_regRange one_pos 1] with p hp using hb p hp _) hDi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hs := hs₀ r (hβ.trans hr)
    have hR := tendsto_vpPhotonT_regulators hm hT hs (hsl r)
    have hD := tendsto_deriv_vpPhotonT_regulators hm hT hs (hsl r)
    have H := (hD.const_mul (-(cornerRadialCoeff2 y3 y4 x r / d ^ 2))).add
      (hR.const_mul ((cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d))
    change Tendsto _ _ (𝓝 (-(cornerRadialCoeff2 y3 y4 x r / d ^ 2) * deriv B (s 0 r) +
      (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d * B (s 0 r)))
    have eB : deriv B (s 0 r) = -1 / (s 0 r + T) ^ 2 := by
      rw [neg_div]
      exact scIn_bare_deriv hs hT
    rw [eB]
    exact H
  have hi₂ : Tendsto (fun p => ∫ r in Ioi β, scInCornerErr (R p) (p.2 / m) y3 y4 x r)
      scInFilter (𝓝 0) := by
    have H := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := scInFilter) (F := fun p r => scInCornerErr (R p) (p.2 / m) y3 y4 x r)
      (f := fun _ => (0 : ℝ)) D (.of_forall fun p => (hMeas p _).aestronglyMeasurable)
      (by filter_upwards [eventually_regRange one_pos 1] with p hp using hb p hp _) hDi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        obtain ⟨hR, hD⟩ := tendsto_vpPhotonT_and_deriv_atTop hm hT (hsh r hr)
        simpa only [scInCornerErr, R, s, mul_zero, add_zero] using
          (hD.const_mul (-(cornerRadialCoeff2 y3 y4 x r / d ^ 2))).add
            (hR.const_mul ((cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d)))
    simpa only [integral_zero] using H
  have ha₁ := tendsto_vpPhotonTail_diff_moving hm hT (hA 0) (hsl β) (.of_forall fun p => hA _)
  have hW := (tendsto_const_nhds (x := cornerC0 x)).div (scIn_width_limit m hm hx).1 hx.1.ne'
  have eA (l : ℝ) : A l = ((Y ^ 2 + (y3 * y4 * x / (1 - x)) * x) +
        (β - y3 * y4 * x / (1 - x)) * H l) / d := by
    change s l β = _
    rw [he]
    unfold v H ladderInnerMass
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hd.ne']
    ring
  have htail₂ := scIn_tail_heavy hm hT
    (add_nonneg (sq_nonneg Y) (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg h3.le h4.le) hx.1.le) (sub_pos.mpr hx.2).le)
      hx.1.le))
    (sub_nonneg.mpr (le_max_right _ _ : y3 * y4 * x / (1 - x) ≤ β))
    hd (scIn_width_limit m hm hx).2
  have hsEq (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (l : ℝ) :
      scInCornerSlice (R p) l y3 y4 x =
        cornerC0 x / H l * (photonTail (R p) (A l) - photonTail (R p) 0) +
          ∫ r in Ioi β, scInCornerErr (R p) l y3 y4 x r := by
    unfold scInCornerSlice
    rw [(scIn_corner_slice_data l (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT h3 h4 hY hx).2.1]
    change cornerC0 x / H l * photonTail (R p) (A l) + _ - _ = _
    ring
  constructor
  · have H' := (hW.mul ha₁.neg).add hi₁
    change Tendsto _ scInFilter (𝓝 (cornerC0 x / x * (-log (1 + A 0 / T)) +
      ∫ r in Ioi β, scInCornerErr B 0 y3 y4 x r))
    refine H'.congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    rw [hsEq p hp]
    change cornerC0 x / H _ * -(photonTail (R p) 0 - photonTail (R p) (A _)) + _ = _
    ring
  · have H' := (htail₂.const_mul (cornerC0 x)).add hi₂
    simp only [mul_zero, add_zero] at H'
    refine H'.congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    rw [hsEq p hp]
    let L := p.2 / m
    let a := (Y ^ 2 + (y3 * y4 * x / (1 - x)) * x +
      (β - y3 * y4 * x / (1 - x)) * H L) / d
    change cornerC0 x * ((photonTail (R p) a - photonTail (R p) 0) / H L) + _ = _
    rw [← show A L = a from eA L]
    ring
private theorem scIn_corner_integral {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
    IntegrableOn (fun y : ℝ × ℝ =>
      ∫ x in Ioo (0 : ℝ) 1, scInCornerBare T y.1 y.2 x) innerTriangle ∧
    Tendsto (fun p => ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1,
      scInCornerSlice (R p) (p.1 / m) y.1 y.2 x - scInCornerSlice (R p) (p.2 / m) y.1 y.2 x)
      scInFilter (𝓝 (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scInCornerBare T y.1 y.2 x)) := by
  intro R
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let f := fun (p : ℝ × ℝ) (u : (ℝ × ℝ) × ℝ) =>
    scInCornerSlice (R p) (p.1 / m) u.1.1 u.1.2 u.2 -
      scInCornerSlice (R p) (p.2 / m) u.1.1 u.1.2 u.2
  let D := fun y => 6 / √T * scInCornerWeight y
  have hM (p : ℝ × ℝ) (l : ℝ) :
      Measurable fun u : (ℝ × ℝ) × ℝ => scInCornerSlice (R p) l u.1.1 u.1.2 u.2 := by
    have hR : Measurable (R p) := (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
      (measurable_const.prodMk measurable_id)
    have hD' := measurable_deriv (R p)
    have hRad : Measurable fun v : ((ℝ × ℝ) × ℝ) × ℝ =>
        cornerDressedRadial (R p) false (l ^ 2) v.1.1.1 v.1.1.2 v.1.2
          (v.2 + cornerLower v.1.1.1 v.1.1.2 v.1.2) := by
      simp only [cornerDressedRadial, cornerTermDressed, cornerLower, gCE, gCW, gCM1, gCM2,
        gCU, gCEn, cpM1pa, cpM1pb, cpM1pc, cpM1pd, cpM2pa, cpM2pb, cpM2pc, cpM2pd,
        Bool.false_eq_true, ite_false]
      fun_prop
    have hJ := (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
    have hW : Measurable fun u : (ℝ × ℝ) × ℝ => cornerC0 u.2 / (ladderInnerMass 1 l u.2 / u.2) :=
      by unfold cornerC0 ladderInnerMass; fun_prop
    have H := hJ.sub (hW.mul_const (photonTail (R p) 0))
    convert H using 1
    ext u
    unfold scInCornerSlice
    rw [integral_Ioi_shift]
    rfl
  have hm' (p : ℝ × ℝ) : Measurable (f p) := (hM p _).sub (hM p _)
  have hDi : IntegrableOn D innerTriangle := scIn_corner_weight.const_mul _
  have hb (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2)
      (y : ℝ × ℝ) (hy : y ∈ innerTriangle) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      ‖f p (y, x)‖ ≤ D y := by
    obtain ⟨h3, h4, hY⟩ := hy
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have h (l : ℝ) : |scInCornerSlice (R p) l y.1 y.2 x| ≤ 3 * scInCornerWeight y / √T :=
      (scIn_corner_slice_data l ha hab hT h3 h4 hY hx).2.2.2
    rw [Real.norm_eq_abs]
    exact (abs_sub ..).trans ((add_le_add (h _) (h _)).trans_eq (by unfold D; ring))
  let F := fun p y => ∫ x in Ioo (0 : ℝ) 1, f p (y, x)
  let L := fun y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1, scInCornerBare T y.1 y.2 x
  have hf (p : ℝ × ℝ) : AEStronglyMeasurable (F p) (volume.restrict innerTriangle) :=
    ((hm' p).stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
  have hB (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2)
      (y : ℝ × ℝ) (hy : y ∈ innerTriangle) : ‖F p y‖ ≤ D y := by
    have hi : Integrable (fun _ => D y) ν := integrableOn_const (by simp)
    have h := norm_integral_le_of_norm_le hi (f := fun x => f p (y, x)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hb p hp y hy x hx)
    simpa [ν] using h
  have hL : ∀ᵐ y ∂volume.restrict innerTriangle,
      Tendsto (fun p => F p y) scInFilter (𝓝 (L y)) := by
    filter_upwards [ae_restrict_mem measurableSet_innerTriangle] with y hy
    obtain ⟨h3, h4, hY⟩ := hy
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => D y)
      (.of_forall fun p => ((hm' p).comp measurable_prodMk_left).aestronglyMeasurable)
      ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hb p hp y ⟨h3, h4, hY⟩ x hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨ha, hb⟩ := scIn_corner_slice_limits hm hT h3 h4 hY hx
      simpa only [f, sub_zero] using ha.sub hb
  refine ⟨hDi.mono' (aestronglyMeasurable_of_tendsto_ae scInFilter hf hL) ?_,
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence D (.of_forall hf) ?_ hDi hL⟩
  · filter_upwards [hL, ae_restrict_mem measurableSet_innerTriangle] with y hy hym
    apply le_of_tendsto hy.norm
    filter_upwards [eventually_regRange one_pos 1] with p hp using hB p hp y hym
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_innerTriangle] with y hy using hB p hp y hy
private theorem scIn_zero_width {x : ℝ} (hx : 0 < x) :
    ladderInnerMass 1 0 x / x = x := by
  simp [ladderInnerMass, hx.ne', pow_two]
private theorem scIn_self_bare_eq {T Y x : ℝ} (hT : 0 < T)
    (hy : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    scInSelfBare T Y x = selfInRegS T 0 Y x + selfInnerTailWeight 0 Y x * log ((1 - Y) * T) := by
  let d := 1 - Y
  let c := Y * d
  let M := massIn T Y
  let K := selfK1 Y x
  let J := selfK2 Y x
  let W := selfInnerTailWeight 0 Y x
  let B := fun u : ℝ => 1 / (u + T)
  have hd : 0 < d := sub_pos.mpr hy.2
  have hc : 0 < c := mul_pos hy.1 hd
  have eM : M = Y ^ 2 + d * T := by
    simp [M, massIn, ladderInnerMass, d, Real.sq_sqrt hT.le]
  have hM : 0 < M := by rw [eM]; positivity
  have hMx : 0 < M + c * x := by positivity [hx.1]
  have ex := scIn_zero_width hx.1
  have hW : W = (K + J / x) / x := by simp only [W, selfInnerTailWeight, ex, K, J]
  have es (z : ℝ) :
      selfInnerTailShift 0 Y x + ladderInnerMass 1 0 x / x / d * z =
        (Y ^ 2 + (z + c) * x) / d := by
    simp only [selfInnerTailShift, ex, d, c]
    ring
  have eS (z : ℝ) :
      selfInnerTailShift 0 Y x + ladderInnerMass 1 0 x / x / d * z + T =
        (M + (z + c) * x) / d := by
    rw [es, eM]
    field_simp [hd.ne']
    ring
  have eA : 1 + selfInnerTailShift 0 Y x / T = (M + c * x) / (d * T) := by
    have H := congrArg (fun t : ℝ => t / T) (eS 0)
    simp only [mul_zero, add_zero, zero_add] at H
    rw [← div_div, ← H]
    field_simp [hT.ne']
    ring
  have eB : selfInnerEndpoint B 0 Y x = (J / x) * c / (M + c * x) := by
    have H := eS 0
    simp only [mul_zero, add_zero, zero_add] at H
    simp only [selfInnerEndpoint, ex, B, H, J]
    rw [one_div_div]
    unfold c
    ring
  have I := (((hasIoiInt_master4 hM hx.1 hc).const_mul (-2 * c * J)).add
    ((hasIoiInt_master5 hM hx.1 hc).const_mul (J * c ^ 2))).sub
      ((hasIoiInt_master2 hM hx.1 hc).const_mul (2 * c * K))
  have I' := I.add ((hasIoiInt_master3 hM hx.1 hc).const_mul (K * c ^ 2))
  have hI := I'.congr (g := selfInnerRadialCorrection B 0 Y x) (fun z hz => by
    let a := z + c
    have ha : 0 < a := add_pos hz hc
    have hD : 0 < M + a * x := by positivity [hx.1]
    have hs : 0 < selfInnerTailShift 0 Y x + ladderInnerMass 1 0 x / x / d * z := by
      rw [es]
      exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha hx.1)) hd
    unfold selfInnerRadialCorrection selfInnerRadialHead
    change _ = ((1 - c / a) ^ 2 - 1) * (K / d * B _ - J / d ^ 2 * (a * deriv B _))
    rw [scIn_bare_deriv hs hT]
    unfold B
    rw [eS]
    dsimp only [masterK4, masterK5, masterK2, masterK3]
    change -2 * c * J * (1 / (M + a * x) ^ 2) +
      J * c ^ 2 * (1 / (a * (M + a * x) ^ 2)) -
      2 * c * K * (1 / (a * (M + a * x))) + K * c ^ 2 * (1 / (a ^ 2 * (M + a * x))) =
      ((1 - c / a) ^ 2 - 1) *
        (K / d * (1 / ((M + a * x) / d)) - J / d ^ 2 * (a * -(1 / ((M + a * x) / d) ^ 2)))
    field_simp [ha.ne', hD.ne', hd.ne']
    ring) rfl
  unfold scInSelfBare
  change W * (-log (1 + selfInnerTailShift 0 Y x / T)) + selfInnerEndpoint B 0 Y x +
    (∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection B 0 Y x z) =
      selfInRegS T 0 Y x + W * log (d * T)
  rw [hI.2, eA, log_div hMx.ne' (mul_pos hd hT).ne', eB, hW, selfInS_zero hx]
  have eSub : selfInSub Y x = -J / x ^ 2 := by
    unfold selfInSub J selfK2
    field_simp [hx.1.ne']
    ring
  rw [eSub]
  have eG : selfGm 0 (√T) Y x =
      sForm K J c x M (log (M + c * x)) (log (1 + M / (c * x))) := by
    simp only [QED.TwoLoop.UnitSCLimit.selfGm, ex, K, J, c, d, M, massIn]
  rw [eG, sForm_eq_masters]
  generalize log (M + c * x) = A
  generalize log (1 + M / (c * x)) = L
  have hMx' : M + x * c ≠ 0 := by rw [mul_comm x c]; exact hMx.ne'
  field_simp [hx.1.ne', hc.ne', hM.ne', hMx.ne', hMx']
  ring
private theorem scIn_corner_bare_eq {T y3 y4 x : ℝ} (hT : 0 < T)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) :
    scInCornerBare T y3 y4 x = cornerGm 0 (√T) y3 y4 x +
      cornerC0 x / x * log ((1 - (y3 + y4)) * T) := by
  let Y := y3 + y4
  let d := 1 - Y
  let M := cornerMass 0 (√T) y3 y4
  let β := cornerLower y3 y4 x
  let B := fun u : ℝ => 1 / (u + T)
  let s := scInCornerArg 0 y3 y4 x
  have hd : 0 < d := sub_pos.mpr hY
  have hβ : 0 < β := (cornerG_pos h3 hY).trans_le (le_max_left _ _)
  have eM : M = Y ^ 2 + d * T := by simp [M, cornerMass, Y, d, Real.sq_sqrt hT.le]
  have hM : 0 < M := by rw [eM]; positivity
  have ex := scIn_zero_width hx.1
  have es (r : ℝ) : s r + T = (M + r * x) / d := by
    rw [eM]
    change (Y ^ 2 + r * x + 0 ^ 2 * _) / d + T = _
    simp only [zero_pow two_ne_zero, zero_mul, add_zero]
    field_simp [hd.ne']
    ring
  have hMB : 0 < M + β * x := by positivity [hx.1]
  have eA : 1 + s β / T = (M + β * x) / (d * T) := by
    have H := congrArg (fun t : ℝ => t / T) (es β)
    change (s β + T) / T = _ at H
    rw [← div_div, ← H]
    field_simp [hT.ne']
    ring
  have I4 := (hasIoiInt_master4 hM hx.1 hβ).const_mul (cornerA0 x y3 y4)
  have I5 := (hasIoiInt_master5 hM hx.1 hβ).const_mul (cornerA1 x y3 y4)
  have I6 := (hasIoiInt_master6 hM hx.1 hβ).const_mul (cornerA2 x y3 y4)
  have I2 := (hasIoiInt_master2 hM hx.1 hβ).const_mul (cornerC1 x y3 y4)
  have I3 := (hasIoiInt_master3 hM hx.1 hβ).const_mul (cornerC2 x y3 y4)
  have I7 := (hasIoiInt_master7 hM hx.1 hβ).const_mul (cornerC3 x y3 y4)
  have I := ((((I4.add I5).add I6).add I2).add I3).add I7
  have hI := I.congr (g := fun z => scInCornerErr B 0 y3 y4 x (z + β)) (fun z hz => by
    let r := z + β
    have hr : 0 < r := add_pos hz hβ
    have hD : 0 < M + r * x := by positivity [hx.1]
    have hs : 0 < s r := by
      simp only [s, scInCornerArg, zero_pow two_ne_zero, zero_mul, add_zero]
      exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr hx.1)) hd
    unfold scInCornerErr
    change cornerA0 x y3 y4 * masterK4 M x r + cornerA1 x y3 y4 * masterK5 M x r +
      cornerA2 x y3 y4 * masterK6 M x r + cornerC1 x y3 y4 * masterK2 M x r +
      cornerC2 x y3 y4 * masterK3 M x r + cornerC3 x y3 y4 * masterK7 M x r =
        -(cornerRadialCoeff2 y3 y4 x r / d ^ 2) * deriv B (s r) +
      (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d * B (s r)
    rw [scIn_bare_deriv hs hT]
    unfold B
    rw [es]
    dsimp only [masterK2, masterK3, masterK4, masterK5, masterK6, masterK7,
      cornerRadialCoeff1, cornerRadialCoeff2, cornerA0, cornerA1, cornerA2,
      cornerC0, cornerC1, cornerC2, cornerC3]
    field_simp [hr.ne', hd.ne', hD.ne']
    ring) rfl
  unfold scInCornerBare
  change cornerC0 x / x * (-log (1 + s β / T)) + (∫ r in Ioi β, scInCornerErr B 0 y3 y4 x r) = _
  rw [integral_Ioi_shift, hI.2, eA, log_div hMB.ne' (mul_pos hd hT).ne']
  have eβ : betaG (cornerG y3 y4) (y3 * y4) x = β := rfl
  simp only [QED.TwoLoop.UnitSCLimit.cornerGm, eβ, ex]
  change _ = cForm _ _ _ _ _ _ _ β x M (log (M + β * x)) (log (1 + M / (β * x))) + _
  unfold cForm
  ring
private theorem scIn_self_regroup (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    kerNorm P (uBDT P 7 p q T + uBDT P 11 p q T) =
      2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        scInSelfSlice R a Y x - scInSelfSlice R b Y x) +
      (-(oneLoopF2 1 a - oneLoopF2 1 b) / 2 + 3 * dVm P.m p q / 2) * photonTail R 0 := by
  intro a b R
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let W := fun l (u : ℝ × ℝ) => selfInnerTailWeight l u.1 u.2
  let E := fun l (u : ℝ × ℝ) => scInSelfSlice R l u.1 u.2
  let G := fun Y : ℝ => 14 / (√(1 - Y) * √T) + (1 / T + 10)
  let J := fun l (u : ℝ × ℝ) => ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R false (l ^ 2) u.1 u.2 z
  have ha := div_pos hp hm
  have hab := (div_lt_div_of_pos_right hpq hm).le
  have ht := ha.trans_le hab
  have hR : Measurable R := (measurable_vpPhotonT 1 a b).comp
    (measurable_const.prodMk measurable_id)
  have hmem : ∀ᵐ u ∂ν.prod ν, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hW (l : ℝ) : Integrable (W l) (ν.prod ν) := by
    have hM : Measurable (W l) := by
      unfold W selfInnerTailWeight ladderInnerMass selfK1 selfK2
      fun_prop
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 3) (by simp [ν])
      hM.aestronglyMeasurable ?_
    simpa only [Measure.restrict_univ, Real.norm_eq_abs] using hmem.mono fun u hu =>
      scIn_self_weight_le l hu.1 hu.2
  have hG : Integrable G ν := by
    refine ((QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt_one_sub.const_mul (14 / √T)).add
      (integrableOn_const (C := 1 / T + 10) (by simp))).congr ?_
    exact ae_of_all _ fun Y => by unfold G; simp only [Pi.add_apply]; ring
  have hE (l : ℝ) : Integrable (E l) (ν.prod ν) :=
    (hG.comp_fst ν).mono' (scIn_self_slice_measurable R hR l).aestronglyMeasurable
      (hmem.mono fun u hu => by
        rw [Real.norm_eq_abs]
        exact scIn_self_slice_bound ha hab hT l hu.1 hu.2)
  have hJ (l : ℝ) : Integrable (J l) (ν.prod ν) :=
    ((hE l).add ((hW l).mul_const (photonTail R 0))).congr
      (ae_of_all _ fun u => sub_add_cancel _ _)
  have ew (l : ℝ) (hl : 0 < l) :
      (∫ u, W l u ∂ν.prod ν) = (-oneLoopF2 1 l / 2 + 3 * selfVm l / 2) / 2 := by
    rw [← integral_prod_swap (W l), integral_prod (fun u => W l u.swap) (hW l).swap]
    have eh : (fun x Y => W l (Y, x)) = fun x Y =>
        selfK1 Y x * (x / ladderInnerMass 1 l x) +
          selfK2 Y x * (x / ladderInnerMass 1 l x) ^ 2 := by
      funext x Y
      simp only [W, selfInnerTailWeight, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    simp only [Prod.swap_prod_mk, ν, show ∀ x Y : ℝ, W l (Y, x) = _ from fun x Y =>
      congrFun (congrFun eh x) Y]
    have em := integral_selfTail_weight hl
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at em
    simp_rw [integral_const_mul] at em
    linarith only [em]
  have e : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      selfDressedRadial R false (a ^ 2) Y x z - selfDressedRadial R false (b ^ 2) Y x z) =
      ∫ u, J a u - J b u ∂ν.prod ν := by
    rw [integral_prod (fun u => J a u - J b u) ((hJ a).sub (hJ b))]
    refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact integral_sub (integral_selfInner_radial_eq a ha hab hT hY hx).1
      (integral_selfInner_radial_eq b ha hab hT hY hx).1
  have h₁ := uBDT_self_eq_integral_selfDressedRadial P he hm true false hp hpq hT hpT hqT
  have h₂ := uBDT_self_eq_integral_selfDressedRadial P he hm false false hp hpq hT hpT hqT
  change kerNorm P (uBDT P 7 p q T) = _ at h₁
  change kerNorm P (uBDT P 11 p q T) = _ at h₂
  rw [e] at h₁ h₂
  have hSum (l : ℝ) :
      (∫ u, J l u ∂ν.prod ν) = (∫ u, E l u ∂ν.prod ν) +
        (∫ u, W l u ∂ν.prod ν) * photonTail R 0 := by
    rw [← integral_mul_const, ← integral_add (hE l) ((hW l).mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun u => (sub_add_cancel _ _).symm)
  have hRhs : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      scInSelfSlice R a Y x - scInSelfSlice R b Y x) = ∫ u, E a u - E b u ∂ν.prod ν :=
    (integral_prod _ ((hE a).sub (hE b))).symm
  rw [show kerNorm P (uBDT P 7 p q T + uBDT P 11 p q T) =
    kerNorm P (uBDT P 7 p q T) + kerNorm P (uBDT P 11 p q T) by
      simp only [kerNorm, mul_add, Complex.add_re],
      h₁, h₂, hRhs, integral_sub (hJ a) (hJ b), integral_sub (hE a) (hE b),
      hSum a, hSum b, ew a ha, ew b ht, dVm]
  ring
private theorem scIn_corner_regroup (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    kerNorm P (uBDT P 5 p q T + uBDT P 8 p q T) =
      2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1,
        scInCornerSlice R a y.1 y.2 x - scInCornerSlice R b y.1 y.2 x) +
      (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0 := by
  intro a b R
  have ha := div_pos hp hm
  have hab := (div_lt_div_of_pos_right hpq hm).le
  have hb := ha.trans_le hab
  let G := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R false (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R false (b ^ 2) y.1 y.2 x r
  let C := fun x => (cornerC0 x / (ladderInnerMass 1 a x / x) -
    cornerC0 x / (ladderInnerMass 1 b x / x)) * photonTail R 0
  obtain ⟨hi, hI, e5⟩ := uBDT_corner_radial_integrable P he hm true false hp hpq hT hpT hqT
  have e8 := uBDT_corner_eq_integral_cornerDressedRadial P he hm false false hp hpq hT hpT hqT
  change kerNorm P (uBDT P 5 p q T) = ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e5
  change kerNorm P (uBDT P 8 p q T) = ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e8
  have hC : IntegrableOn C (Ioo (0 : ℝ) 1) :=
    ((integrableOn_cornerEll a).sub (integrableOn_cornerEll b)).mul_const _
  have eC : (∫ x in Ioo (0 : ℝ) 1, C x) =
      (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0 := by
    dsimp only [C]
    rw [integral_mul_const, integral_sub (integrableOn_cornerEll a) (integrableOn_cornerEll b),
      setIntegral_cornerEll ha, setIntegral_cornerEll hb]
    ring
  have hEq : (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1,
      scInCornerSlice R a y.1 y.2 x - scInCornerSlice R b y.1 y.2 x) =
      (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) -
        ((∫ x in Ioo (0 : ℝ) 1, C x) / 2) := by
    rw [← integral_corner_const_triangle, ← integral_sub hI
      (integrableOn_const (ne_of_lt QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top))]
    refine integral_congr_ae ?_
    filter_upwards [hi, ae_restrict_mem measurableSet_innerTriangle] with y hy hym
    rw [← integral_sub hy.2 hC]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    obtain ⟨h3, h4, hY⟩ := hym
    unfold scInCornerSlice C
    rw [integral_sub (scIn_corner_slice_data a ha hab hT h3 h4 hY hx).1
      (scIn_corner_slice_data b ha hab hT h3 h4 hY hx).1]
    ring
  rw [show kerNorm P (uBDT P 5 p q T + uBDT P 8 p q T) =
    kerNorm P (uBDT P 5 p q T) + kerNorm P (uBDT P 8 p q T) by
      simp only [kerNorm, mul_add, Complex.add_re], e5, e8, hEq, eC]
  ring
private theorem scIn_log_int {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun Y : ℝ => log ((1 - Y) * T)) volume 0 1 := by
  have h : IntervalIntegrable (fun Y : ℝ => log (1 - Y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).symm.comp_sub_left 1
  refine (h.add (intervalIntegrable_const (c := log T))).congr_ae ?_
  filter_upwards [ae_restrict_of_ae QED.TwoLoop.UnitVPLink.ae_ne_one] with Y hY
  rw [log_mul (sub_ne_zero.mpr hY.symm) hT.ne']
private theorem scIn_self_bare_integral {T : ℝ} (hT : 0 < T) :
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scInSelfBare T Y x) =
      (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, selfInRegS T 0 Y x) +
        ∫ Y in (0 : ℝ)..1, Y / 2 * log ((1 - Y) * T) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hw (Y : ℝ) : ∫ x in Ioo (0 : ℝ) 1, selfInnerTailWeight 0 Y x = Y / 2 := by
    let a := (3 * Y - 1) / 2
    let b := 3 * (1 - Y) / 4
    have e (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        selfInnerTailWeight 0 Y x = a * (1 - x) + b * (1 - x) ^ 2 := by
      rw [selfInnerTailWeight, scIn_zero_width hx.1]
      unfold a b selfK1 selfK2
      field_simp [hx.1.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous
      (fun x : ℝ => a * (1 - x))).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous (fun x : ℝ => b * (1 - x) ^ 2)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x),
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2)]
    norm_num [integral_id, integral_pow, a, b]
    ring
  have iS := intervalIntegrable_integral_selfInS (lam := 0) hT
  have iL := (scIn_log_int hT).continuousOn_mul
    (g := fun Y : ℝ => Y / 2) (by fun_prop)
  have iS' : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, selfInRegS T 0 Y x) (Ioo 0 1) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      using (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iS
  rw [← integral_add iS' ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iL)]
  refine setIntegral_congr_fun measurableSet_Ioo fun Y hy => ?_
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => scIn_self_bare_eq hT hy hx),
    integral_add ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_selfInS (lam := 0) hT hy).1) ?_, integral_mul_const, hw]
  have hc : Continuous (fun x : ℝ =>
    ((3 * Y - 1) / 2 * (1 - x) + 3 * (1 - Y) / 4 * (1 - x) ^ 2)) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    ((hc.intervalIntegrable (μ := volume) 0 1).mul_const (log ((1 - Y) * T)))
  exact IntegrableOn.congr_fun hi (fun x hx => by
    have H := hx.1
    simp only [selfInnerTailWeight, scIn_zero_width H, selfK1, selfK2]
    field_simp [H.ne']
    ring) measurableSet_Ioo
private theorem scIn_corner_bare_integral {T : ℝ} (hT : 0 < T)
    (hi : IntegrableOn (fun y : ℝ × ℝ =>
      ∫ x in Ioo (0 : ℝ) 1, scInCornerBare T y.1 y.2 x) innerTriangle) :
    (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scInCornerBare T y.1 y.2 x) =
      (∫ Y in (0 : ℝ)..1, regCInY T 0 Y) + ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T) := by
  rw [integral_triangle_eq_yxi hi]
  have iC := intervalIntegrable_regCInY (lam := 0) hT.le (by norm_num)
  have iL := (scIn_log_int hT).continuousOn_mul
    (g := fun Y : ℝ => Y / 4) (by fun_prop)
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← integral_add ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iC)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iL)]
  refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
  have eq (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
      Y * (∫ x in Ioo (0 : ℝ) 1, scInCornerBare T (Y * ξ) (Y * (1 - ξ)) x) =
        Y * regCInX T 0 Y (Y * ξ) + Y / 4 * log ((1 - Y) * T) := by
    have h3 := mul_pos hY.1 hξ.1
    have h4 := mul_pos hY.1 (sub_pos.mpr hξ.2)
    have eY : Y * ξ + Y * (1 - ξ) = Y := by ring
    have h3Y : Y * ξ < Y := mul_lt_of_lt_one_right hY.1 hξ.2
    have h4' : Y - Y * ξ = Y * (1 - ξ) := by ring
    have ec (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : cornerC0 x / x = (1 - x) / 2 := by
      unfold cornerC0
      field_simp [hx.1.ne']
    have ic := (intervalIntegrable_of_abs_le (measurable_regCornerGm 0 (√T) (Y * ξ)
      (Y - Y * ξ)) ((regIntervalIntegrable_inv_sqrt zero_le_one).const_mul
        ((regCInC + T) * regCInW Y (Y * ξ))) (fun x hx =>
        abs_regCInG_le hT.le (by norm_num) h3 h3Y hY.2 hx.1 hx.2)).1
    have ec' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
      scIn_corner_bare_eq hT h3 h4 (by rw [eY]; exact hY.2) hx
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => by
      rw [ec' x hx, ec x hx, eY, ← h4'])]
    have hc : Continuous (fun x : ℝ => (1 - x) / 2 * log ((1 - Y) * T)) := by fun_prop
    rw [integral_add ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 ic)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (hc.intervalIntegrable (μ := volume) 0 1)), integral_mul_const]
    have e : (∫ x in Ioo (0 : ℝ) 1, (1 - x) / 2) = 1 / 4 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
      norm_num
    rw [e, regCInX, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo eq, integral_add ?_ (integrableOn_const (by simp)),
    integral_const_mul, integral_const, regCInY_eq]
  · simp [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  · have i : IntervalIntegrable (regCInX T 0 Y) volume 0 Y := by
      refine (regIntervalIntegrable_bound (t := T) hY.1).mono_fun'
        (((measurable_regCInX T 0).comp measurable_prodMk_left).aestronglyMeasurable) ?_
      rw [uIoc_of_le hY.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume Y)] with y hy hn
      rw [Real.norm_eq_abs]
      exact abs_regCInX_le hT.le (by norm_num) hy.1 (lt_of_le_of_ne hy.2 hn) hY.2
    have i' := i.comp_mul_left (c := Y)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (by
      simpa only [zero_div, div_self hY.1.ne'] using i'.const_mul Y)
private theorem scIn_scalar {T : ℝ} (hT : 0 < T) :
    2 * (∫ Y in (0 : ℝ)..1, Y / 2 * log ((1 - Y) * T)) +
    2 * (∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T)) - shareValLim T / 2 =
      -(∫ Y in (0 : ℝ)..1, selfInD2 Y (massIn T Y)) -
        (∫ Y in (0 : ℝ)..1, selfInSigma Y (massIn T Y)) -
        ∫ Y in (0 : ℝ)..1, regCInCt T Y := by
  let M := massIn T
  let D := fun Y : ℝ => log ((1 - Y) * T)
  let A := fun Y : ℝ => (1 + Y) * log (1 + shellArg 1 Y / T)
  let G := fun Y : ℝ => Y * (1 - Y) * (log (M Y) - log T) - Y * ((1 - Y) * log (1 - Y))
  let C := fun Y => selfInD2 Y (M Y) + selfInSigma Y (M Y) + regCInCt T Y
  let H := fun Y => 3 * Y * D Y + A Y + 2 * C Y
  have ht := sqrt_pos.2 hT
  have eM (Y : ℝ) : M Y = Y ^ 2 + (1 - Y) * T := by
    simp [M, massIn, ladderInnerMass, sq_sqrt hT.le]
  have hM {Y : ℝ} (hY : Y ∈ Icc (0 : ℝ) 1) : 0 < M Y :=
    ladderInnerMass_pos one_pos ht hY
  have eA {Y : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) : A Y = (1 + Y) * (log (M Y) - D Y) := by
    have hd := sub_pos.mpr hY.2
    have e : 1 + shellArg 1 Y / T = M Y / ((1 - Y) * T) := by
      rw [eM]
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
      field_simp [hd.ne', hT.ne']
      ring
    simp only [A, D, e, log_div (hM (Ioo_subset_Icc_self hY)).ne' (mul_pos hd hT).ne']
  have iA : IntervalIntegrable A volume 0 1 := by
    refine (((continuousOn_logMass ht).intervalIntegrable_of_Icc zero_le_one).sub
      (scIn_log_int hT) |>.continuousOn_mul (g := fun Y : ℝ => 1 + Y) (by fun_prop)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae QED.TwoLoop.UnitVPLink.ae_ne_one,
      ae_restrict_mem (μ := volume) measurableSet_uIoc] with Y hY1 hY
    rw [uIoc_of_le zero_le_one] at hY
    exact (eA ⟨hY.1, lt_of_le_of_ne hY.2 hY1⟩).symm
  have iD (c : ℝ) : IntervalIntegrable (fun Y : ℝ => c * Y * D Y) volume 0 1 :=
    (scIn_log_int hT).continuousOn_mul (by fun_prop)
  have i1 := intervalIntegrable_selfInD2 hT
  have i2 := intervalIntegrable_selfInSigma hT
  have i3 := intervalIntegrable_regCInCt hT
  have iC : IntervalIntegrable C volume 0 1 := (i1.add i2).add i3
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((show Continuous (fun Y : ℝ => Y * (1 - Y)) by fun_prop).continuousOn.mul
      ((continuousOn_logMass ht).sub continuousOn_const)).sub
        (continuous_id.continuousOn.mul (Real.continuous_mul_log.comp (by fun_prop)).continuousOn)
  have hder (Y : ℝ) (hy : Y ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (H Y) Y := by
    have hd := sub_pos.mpr hy.2
    have hm := hM (Ioo_subset_Icc_self hy)
    have hY := hasDerivAt_id Y
    have hD := hY.const_sub 1
    have hM' : HasDerivAt M (2 * Y - T) Y := by
      rw [show M = (fun u => u ^ 2 + (1 - u) * T) from funext eM]
      convert (hasDerivAt_pow 2 Y).add (hD.mul_const T) using 1
      · rfl
      · norm_num
        ring
    refine (((hY.mul hD).mul ((hM'.log hm.ne').sub (hasDerivAt_const Y (log T)))).sub
      (hY.mul (hD.mul (hD.log hd.ne')))).congr_deriv ?_
    simp only [H, C, eA hy, D, selfInD2, selfInSigma, regCInCt,
      log_mul hd.ne' hT.ne', id_eq, Pi.mul_apply, Pi.sub_apply, one_mul, neg_one_mul, sub_zero]
    rw [show massIn T Y = M Y from rfl]
    field_simp [hm.ne', hd.ne']
    rw [eM Y]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc hder
    (((iD 3).add iA).add (iC.const_mul 2))
  have hz : G 1 - G 0 = 0 := by simp [G]
  rw [hz] at h
  simp only [H, C] at h
  rw [intervalIntegral.integral_add ((iD 3).add iA) (iC.const_mul 2),
    intervalIntegral.integral_add (iD 3) iA, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2] at h
  have e (k : ℝ) : (∫ Y in (0 : ℝ)..1, k * Y * D Y) = k * ∫ Y in (0 : ℝ)..1, Y * D Y := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [e] at h
  unfold shareValLim
  have ec (c : ℝ) : (∫ Y in (0 : ℝ)..1, Y / c * D Y) =
      (∫ Y in (0 : ℝ)..1, Y * D Y) / c := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun Y _ => by ring
  change 2 * (∫ Y in (0 : ℝ)..1, Y / 2 * D Y) +
    2 * (∫ Y in (0 : ℝ)..1, Y / 4 * D Y) - -(∫ Y in (0 : ℝ)..1, A Y) / 2 = _
  rw [ec, ec]
  linarith only [h]
/-- The inner placements together with their shell-value share have the Stage K limit. -/
theorem tendsto_scInKer_share (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => scInKer P₀ p.1 p.2 T -
        dVm P₀.m p.1 p.2 * seShellVal (vpPhotonT P₀.m p.1 p.2 T) P₀.m)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (selfIn T + cornIn T)) := by
  have ht : 0 < T := by linarith
  obtain ⟨hi, hC⟩ := scIn_corner_integral hm ht
  have h := (((scIn_self_integral hm ht).const_mul 2).add (hC.const_mul 2)).sub
    ((tendsto_dVm hm).mul (tendsto_seShellVal_centered hm hT))
  rw [scIn_self_bare_integral ht, scIn_corner_bare_integral ht hi] at h
  have hlim : 2 * ((∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, selfInRegS T 0 Y x) +
        ∫ Y in (0 : ℝ)..1, Y / 2 * log ((1 - Y) * T)) +
      2 * ((∫ Y in (0 : ℝ)..1, regCInY T 0 Y) +
        ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T)) -
      1 / 2 * shareValLim T = selfIn T + cornIn T := by
    rw [selfIn_split ht, cornIn_split ht]
    linarith only [scIn_scalar ht]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_xExact_mass_separation hm hT] with p hp
  have ha : (p.1 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.1, ht]
  have hb : (p.2 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.2, ht]
  have hS := scIn_self_regroup P₀ he hm hp.1 hp.2.1 ht ha hb
  have hC := scIn_corner_regroup P₀ he hm hp.1 hp.2.1 ht ha hb
  have e : scInKer P₀ p.1 p.2 T =
      kerNorm P₀ (uBDT P₀ 7 p.1 p.2 T + uBDT P₀ 11 p.1 p.2 T) +
        kerNorm P₀ (uBDT P₀ 5 p.1 p.2 T + uBDT P₀ 8 p.1 p.2 T) := by
    simp only [scInKer, kerNorm, mul_add, Complex.add_re]
    ring
  dsimp only at hS hC
  rw [e, hS, hC]
  rw [photonTail_vpPhotonT_scale_zero hm hp.1 (hp.1.trans hp.2.1) ht]
  ring
end QED.ChainProof.SetCRegDisp
end
