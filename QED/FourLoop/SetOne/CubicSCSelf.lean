/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCInLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicShare
public import QED.FourLoop.SetOne.CubicSCBound
public import QED.ChainProof.SetCKRegSIn
public import QED.ChainProof.SetCKRegCIn
public import QED.ChainProof.SetCRegXFixedT
public import QED.TwoLoop.UnitSCGraphCpMain
public import QED.TwoLoop.UnitXCloseYXi
public import QED.ChainProof.SetCRegBndSCInLim
import all QED.ChainProof.SetCRegBndSCInLim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-energy at the inner photon endpoint
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain QED.ChainProof.SetCK
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitSCReduce QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegX
open QED.TwoLoop.UnitSCGraph
private theorem scIn_tail_heavy {m T u v d : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d)
    {H : ℝ × ℝ → ℝ} (hH : Tendsto H scInFilter atTop) :
    Tendsto (fun p =>
      (photonTail (line3 1 (p.1 / m) (p.2 / m) T) ((u + v * H p) / d) -
        photonTail (line3 1 (p.1 / m) (p.2 / m) T) 0) / H p)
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
private theorem scIn_self_photon_limits {m T Y x z : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 ≤ z) :
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
  exact ⟨⟨tendsto_line3_regulators hm hT hs hl,
    by simpa only [neg_div] using tendsto_deriv_line3_regulators hm hT hs hl⟩,
    tendsto_line3_and_deriv_atTop hm hT hh⟩
private theorem scIn_self_corr_dom {p q T Y x z : ℝ} (l : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    let c := Y * (1 - Y)
    |selfInnerRadialCorrection (line3 1 p q T) l Y x z| ≤ 10 * c / (z + c) ^ 2 := by
  intro c
  let d := 1 - Y
  let h := ladderInnerMass 1 l x / x
  let a := z + c
  let R := line3 1 p q T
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
  have hR₀ := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  have hR₁ : R s ≤ 1 / (s + T) := by
    simpa only [one_pow, mul_one] using line3_le_single one_pos hp hpq hT hs.le
  have hD₁ : a * h / d * |deriv R s| ≤ 3 / (s + T) := by
    refine (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans ?_
    simpa only [one_pow, mul_one] using mul_abs_deriv_line3_le one_pos hp hpq hT hs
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
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
private theorem scIn_self_correction_limits {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
    have hR : Measurable (R p) := (measurable_line3 1 (p.1 / m) (p.2 / m)).comp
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
private theorem scIn_self_slice_limits {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
  have htail := tendsto_tail3_diff_moving hm hT (hA 0) hA₁ (.of_forall fun p => hA _)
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
private theorem scIn_self_slice_bound {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (l : ℝ) {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |scInSelfSlice (line3 1 a b T) l Y x| ≤ 14 / (√(1 - Y) * √T) + (1 / T + 10) := by
  let R := line3 1 a b T
  let h := ladderInnerMass 1 l x / x
  let c := Y * (1 - Y)
  have hc := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hhx : x ≤ h := scIn_self_width_le l hx
  have hh := hx.1.trans_le hhx
  have hA : 0 ≤ selfInnerTailShift l Y x :=
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hc.le hh.le)) (sub_pos.mpr hY.2).le
  have hRb := line3_le_single one_pos ha hab hT hA
  rw [one_pow, mul_one] at hRb
  have hRb' : R (selfInnerTailShift l Y x) ≤ 1 / T :=
    hRb.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hA))
  have hR₀ := line3_nonneg ha (ha.trans_le hab) hT one_pos hA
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
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
    ((measurable_line3 1 (p.1 / m) (p.2 / m)).comp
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

end
end QED.ChainPilot.Cubic
end
