/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCInLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSCSelf
public import QED.ChainProof.SetCRegBndSCInLim
import all QED.ChainProof.SetCRegBndSCInLim
import all QED.FourLoop.SetOne.CubicSCSelf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corner at the inner photon endpoint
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
private theorem scIn_corner_slice_data {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {y3 y4 x : ℝ} (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := line3 1 p q T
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
    simpa only [add_comm A] using integrableOn_line3_shift hp (hp.trans_le hpq) hT one_pos hA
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
    have hR0 : 0 ≤ R (s r) := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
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
  have hRFun : Measurable R := (measurable_line3 1 p q).comp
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
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
    have hR : Measurable (R p) := (measurable_line3 1 (p.1 / m) (p.2 / m)).comp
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
    have hR := tendsto_line3_regulators hm hT hs (hsl r)
    have hD := tendsto_deriv_line3_regulators hm hT hs (hsl r)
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
        obtain ⟨hR, hD⟩ := tendsto_line3_and_deriv_atTop hm hT (hsh r hr)
        simpa only [scInCornerErr, R, s, mul_zero, add_zero] using
          (hD.const_mul (-(cornerRadialCoeff2 y3 y4 x r / d ^ 2))).add
            (hR.const_mul ((cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d)))
    simpa only [integral_zero] using H
  have ha₁ := tendsto_tail3_diff_moving hm hT (hA 0) (hsl β) (.of_forall fun p => hA _)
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
    let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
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
    have hR : Measurable (R p) := (measurable_line3 1 (p.1 / m) (p.2 / m)).comp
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

end
end QED.ChainPilot.Cubic
end
