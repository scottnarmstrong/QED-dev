/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndCornerRadial
public import QED.ChainProof.SetCRegBndEndpoints
public import QED.TwoLoop.UnitSCLimitCMasters
import QED.ChainProof.SetCRegBndDeriv
import QED.TwoLoop.UnitSCCornerErr
import QED.TwoLoop.UnitSCCornerMain
import QED.TwoLoop.UnitSCCornerMainBound
import QED.TwoLoop.UnitSCLimitCSwap
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Centered bound for the inner dressed corner pair

The radial leading term is the tail of the spectral photon. Its constant
weight is the one-loop integral from `QED/TwoLoop/UnitSCCornerErr.lean`.
The other radial coefficients are bounded on the positive cut.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter
open QED.WickModel QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitLLink (oneLoopF2 ladderInnerMass)

namespace QED.ChainProof.SetCRegDisp

/-- Uniform radial coefficient bounds for the corner cut. -/
theorem abs_cornerRadial_coefficients_le {y3 y4 x r : ℝ} (h3 : 0 < y3) (h4 : 0 < y4)
    (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hr : cornerLower y3 y4 x < r) :
    |cornerRadialCoeff2 y3 y4 x r| ≤ x / 2 ∧
      |cornerRadialCoeff1 y3 y4 x r - cornerC0 x| ≤ 9 * x / (8 * r) := by
  have hx0 : 0 < x := hx.1
  let g := cornerG y3 y4
  let v := g / r
  obtain ⟨hr', hrg, -⟩ := corner_radial_widths h3 hY hx hr
  have hg : 0 < g := cornerG_pos h3 hY
  have hv : 0 ≤ v := div_nonneg hg.le hr'.le
  have hv1 : v ≤ 1 := (div_le_one hr').2 (by linarith only [hrg])
  have hv' : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  have h3' : y3 ≤ 1 := by linarith only [h4, hY]
  have hq := abs_cornerQ_le hx.1.le hx.2.le h3.le h3'
  have ht := abs_cornerR_le hx.1.le hx.2.le h3.le h3'
  have hp := abs_cornerP1_le hx.1.le hx.2.le h3.le h4.le hY.le
  have hp' := abs_cornerP2_le hx.1.le hx.2.le h3.le h4.le hY.le
  have hsum : |QED.TwoLoop.UnitSCReduce.cornerP1 x y3 y4 + cornerQ x y3 * v| ≤ 2 + v := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hv]
    linarith only [hp, mul_le_mul_of_nonneg_right hq hv]
  have hsum' : |QED.TwoLoop.UnitSCReduce.cornerP2 x y3 y4 - cornerR x y3 * v| ≤ 4 + 3*v := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul, abs_of_nonneg hv]
    linarith only [hp', mul_le_mul_of_nonneg_right ht hv]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hsum hv'
    have hbound : (1 - v) * |QED.TwoLoop.UnitSCReduce.cornerP1 x y3 y4 +
        cornerQ x y3 * v| ≤ 2 := by nlinarith only [hh, hv, sq_nonneg v]
    change |x * (1 - v) * _ / 4| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_mul,
      abs_of_pos hx.1, abs_of_nonneg hv']
    linarith only [mul_le_mul_of_nonneg_left hbound hx.1.le]
  · have hh := mul_le_mul_of_nonneg_left hsum' hv'
    have hbound : (1 - v) * |QED.TwoLoop.UnitSCReduce.cornerP2 x y3 y4 -
        cornerR x y3 * v| ≤ 4 := by nlinarith only [hh, hv, sq_nonneg v]
    have hcg : 0 ≤ cornerC0 x * g := mul_nonneg (cornerC0_nonneg hx) hg.le
    have hc : cornerC0 x ≤ x / 2 := by
      unfold cornerC0
      nlinarith only [sq_nonneg x]
    have hcg' : cornerC0 x * g ≤ x / 8 := by
      have hh := mul_le_mul hc (cornerG_le_quarter h3 h4) hg.le (by positivity : 0 ≤ x / 2)
      linarith only [hh]
    have e : cornerRadialCoeff1 y3 y4 x r - cornerC0 x =
        -((cornerC0 x * g + x / 4 * ((1 - v) *
          (QED.TwoLoop.UnitSCReduce.cornerP2 x y3 y4 - cornerR x y3 * v))) / r) := by
      unfold cornerRadialCoeff1
      dsimp only [v, g]
      ring
    rw [e, abs_neg, abs_div, abs_of_pos hr']
    have hn : |cornerC0 x * g + x / 4 * ((1 - v) *
        (QED.TwoLoop.UnitSCReduce.cornerP2 x y3 y4 - cornerR x y3 * v))| ≤ 9 * x / 8 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg hcg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 4),
        abs_of_nonneg hv']
      linarith only [hcg', mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ x / 4)]
    exact (div_le_div_of_nonneg_right hn hr'.le).trans_eq (by ring)

/-- The arithmetic-geometric mean bound on the spectral photon and its derivative. -/
theorem cornerPhoton_sqrt_bounds {p q T s : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hT : 0 < T) (hs : 0 < s) :
    let R := vpPhotonT 1 p q T
    R s ≤ 1 / (2 * √T * √s) ∧ |deriv R s| ≤ 3 / (2 * √T * (s * √s)) := by
  intro R
  have hQ : 2 * √T * √s ≤ s + T := by
    nlinarith only [sq_nonneg (√s - √T), sq_sqrt hT.le, sq_sqrt hs.le]
  have hP := vpPhotonT_le_single one_pos hp hpq hT hs.le
  have hD := mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs
  rw [one_pow, mul_one] at hP hD
  refine ⟨hP.trans (one_div_le_one_div_of_le (by positivity) hQ), ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 2 * √T * (s * √s))).2
  have hd := hD.trans (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
    (by positivity) hQ)
  have he := (le_div_iff₀ (by positivity : 0 < 2 * √T * √s)).1 hd
  convert he using 1
  ring

/-- The two endpoint square-root integrals on the unit interval. -/
theorem integral_corner_inv_sqrt_Ioo :
    (∫ x in Ioo (0 : ℝ) 1, (√x)⁻¹) = 2 ∧
      (∫ x in Ioo (0 : ℝ) 1, (√(1 - x))⁻¹) = 2 := by
  have e : (∫ x in Ioo (0 : ℝ) 1, (√x)⁻¹) = 2 := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioo (fun x hx => (rpow_neg_half' hx.1).symm)
      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num))]
        norm_num
  refine ⟨e, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (f := fun x => (√x)⁻¹) (d := 1), sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, e]

/-- Integrating a constant over the open triangle supplies its area. -/
theorem integral_corner_const_triangle (c : ℝ) : ∫ _y in innerTriangle, c = c / 2 := by
  have hf : IntegrableOn (fun _ : ℝ × ℝ => c) innerTriangle :=
    integrableOn_const (ne_of_lt QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top)
  rw [integral_triangle_eq_yxi hf]
  simp only [setIntegral_const, volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  ring

private noncomputable def cornerInnerWeight (y : ℝ × ℝ) : ℝ :=
  (√(1 - (y.1 + y.2)) * √y.1 * √y.2)⁻¹

private theorem corner_inner_weight :
    IntegrableOn cornerInnerWeight innerTriangle ∧
      (∫ y in innerTriangle, cornerInnerWeight y) ≤ 8 := by
  let f := fun Y : ℝ => (√(1 - Y))⁻¹
  let g := fun ξ : ℝ => (√ξ * √(1 - ξ))⁻¹
  have hi : IntegrableOn (fun q : ℝ × ℝ => f q.1 * g q.2) unitSquare := by
    rw [unitSquare, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integrableOn_inv_sqrt_one_sub.mul_prod integrableOn_inv_sqrt_mul
  have e (Y ξ : ℝ) (hY : Y ∈ Ioo 0 1) (hξ : ξ ∈ Ioo 0 1) :
      Y * cornerInnerWeight (Y * ξ, Y * (1 - ξ)) = f Y * g ξ := by
    have eY : Y * ξ + Y * (1 - ξ) = Y := by ring
    simp only [cornerInnerWeight, f, g, eY, sqrt_mul hY.1.le]
    have ha := sqrt_pos.2 hY.1
    have hb := sqrt_pos.2 hξ.1
    have hc := sqrt_pos.2 (sub_pos.mpr hY.2)
    have hd := sqrt_pos.2 (sub_pos.mpr hξ.2)
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
    exact (sq_sqrt hY.1.le).symm
  have hI : IntegrableOn cornerInnerWeight innerTriangle := by
    apply (integrableOn_triangle_iff _).2
    refine hi.congr_fun (fun q hq => ?_) measurableSet_unitSquare
    obtain ⟨hq1, hq2⟩ := hq
    have ee : q.1 - q.1 * q.2 = q.1 * (1 - q.2) := by ring
    rw [yxiMap, ee, e _ _ hq1 hq2]
  have hg : (∫ ξ in Ioo (0 : ℝ) 1, g ξ) ≤ 4 := by
    have hsub := QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt_one_sub
    have hroot := QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt
    have hg' := hroot.add hsub
    have hn := setIntegral_mono_on integrableOn_inv_sqrt_mul hg' measurableSet_Ioo
      (fun ξ hξ => by simpa only [Pi.add_apply] using inv_sqrt_mul_le hξ)
    simp only [Pi.add_apply] at hn
    rw [integral_add hroot hsub,
      integral_corner_inv_sqrt_Ioo.1, integral_corner_inv_sqrt_Ioo.2] at hn
    exact hn.trans_eq (by norm_num)
  refine ⟨hI, ?_⟩
  rw [integral_triangle_eq_yxi hI,
    setIntegral_congr_fun measurableSet_Ioo (g := fun Y => ∫ ξ in Ioo (0 : ℝ) 1, f Y * g ξ)
      (fun Y hY => setIntegral_congr_fun measurableSet_Ioo (fun ξ hξ => e Y ξ hY hξ))]
  simp only [integral_const_mul, integral_mul_const, f, integral_corner_inv_sqrt_Ioo.2]
  linarith only [hg]

/-- An affine change of radius for a positive slope. -/
theorem corner_affine_Ioi {k A β : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    (IntegrableOn (fun r => f (A + k * r)) (Ioi β) ↔ IntegrableOn f (Ioi (A + k * β))) ∧
      (∫ r in Ioi β, f (A + k * r)) = (1 / k) * ∫ s in Ioi (A + k * β), f s := by
  let c := A + k * β
  have e (r : ℝ) : A + k * (r + β) = k * r + c := by dsimp only [c]; ring
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Ioi_shift_iff _ β, integrableOn_Ioi_shift_iff f c]
    simp only [e]
    simpa only [mul_zero] using integrableOn_Ioi_comp_mul_left_iff (fun r => f (r + c)) 0 hk
  · rw [integral_Ioi_shift (fun r => f (A + k * r)) β]
    simp only [e]
    rw [integral_comp_mul_left_Ioi (fun r => f (r + c)) 0 hk, mul_zero,
      ← integral_Ioi_shift f c, smul_eq_mul, one_div]

/-- Integrability and the tail integral of the inverse three-halves power. -/
theorem corner_inv_cube_integral {β : ℝ} (hβ : 0 < β) :
    let f := fun r : ℝ => 1 / (r * √r)
    IntegrableOn f (Ioi β) ∧ (∫ r in Ioi β, f r) = 2 / √β := by
  intro f
  have e (r : ℝ) (hr : r ∈ Ioi β) : r ^ (-(3 / 2 : ℝ)) = f r :=
    (rpow_neg_three_half' (hβ.trans hr)).trans (one_div _).symm
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hβ
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => (e r hr).symm),
    integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hβ,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg_half' hβ]
  ring

private theorem corner_inner_slice {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {y3 y4 x : ℝ} (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := vpPhotonT 1 p q T
    let W := cornerC0 x / (ladderInnerMass 1 la x / x)
    let f := cornerDressedRadial R false (la ^ 2) y3 y4 x
    let β := cornerLower y3 y4 x
    IntegrableOn f (Ioi β) ∧
      |(∫ r in Ioi β, f r) - W * photonTail R 0| ≤ 3 * cornerInnerWeight (y3, y4) / √T := by
  intro R W f β
  let Y := y3 + y4
  let d := 1 - Y
  let h := ladderInnerMass 1 la x / x
  let M := cornerMass la 0 y3 y4
  let A := (M + β * h) / d
  let K := √T
  let a := fun r => r * (1 - x) / x - y3 * y4
  let s := fun r => (Y ^ 2 + r * x + la ^ 2 * a r) / d
  let l := fun r => cornerC0 x / d * R (s r)
  let err := fun r => -(cornerRadialCoeff2 y3 y4 x r / d ^ 2) * deriv R (s r) +
    (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / d * R (s r)
  let cube := fun v : ℝ => 1 / (v * √v)
  let D1 := fun r => (3 * x / (4 * K * √d)) * cube (Y ^ 2 + x * r)
  let D2 := fun r => (9 * x / (16 * K * √d * √x)) * cube r
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hd : 0 < d := sub_pos.mpr hY
  have hY0 : 0 < Y := add_pos h3 h4
  have hK : 0 < K := sqrt_pos.2 hT
  have hRd : 0 < √d := sqrt_pos.2 hd
  have hRx : 0 < √x := sqrt_pos.2 hx.1
  have hh : 0 < h := by
    unfold h ladderInnerMass
    positivity
  have hβ : 0 < β := (cornerG_pos h3 hY).trans_le (le_max_left _ _)
  have hA : 0 ≤ A := div_nonneg (corner_radial_endpoint_nonneg h3 h4 hY hx) hd.le
  have eA : M / d + h / d * β = A := by dsimp only [A]; ring
  have eS (r : ℝ) : s r = M / d + h / d * r := by
    dsimp only [s, M, h, Y, d, a, cornerMass, ladderInnerMass]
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
      unfold err s a cornerRadialCoeff2 cornerRadialCoeff1
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.norm_eq_abs (err r) ▸ hdom r hr
  have ef (r : ℝ) (hr : r ∈ Ioi β) : f r = l r + err r := by
    dsimp only [f]
    rw [cornerDressedRadial_eq_coefficients R false _ h3 hY hx hr]
    have ed : 1 - y3 - y4 = d := by dsimp only [d, Y]; ring
    simp only [Bool.false_eq_true, ite_false, ed]
    change _ = l r + err r
    dsimp only [l, err, s, Y, a]
    ring
  have hInt : IntegrableOn f (Ioi β) :=
    (hLi.add hErr).congr_fun (fun r hr => (ef r hr).symm) measurableSet_Ioi
  refine ⟨hInt, ?_⟩
  have eI : (∫ r in Ioi β, f r) = W * photonTail R A + ∫ r in Ioi β, err r := by
    rw [setIntegral_congr_fun measurableSet_Ioi ef, integral_add hLi hErr, eL]

  let V := cornerInnerWeight (y3, y4)
  have h3' := sqrt_pos.2 h3
  have h4' := sqrt_pos.2 h4
  have h34 : √y3 * √y4 ≤ Y / 2 := by
    dsimp only [Y]
    nlinarith only [sq_nonneg (√y3 - √y4), sq_sqrt h3.le, sq_sqrt h4.le]
  have h34' : √y3 * √y4 ≤ 1 / 2 := h34.trans (by linarith only [hY])
  have hV : 0 ≤ V := by unfold V cornerInnerWeight; positivity
  have hVd : 2 / (√d * K) ≤ V / K := by
    dsimp only [V, cornerInnerWeight, d, Y]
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
        dsimp only [V, cornerInnerWeight, d, Y]
        rw [inv_eq_one_div, div_div, ← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_le_mul_of_nonneg_left h34 (show 0 ≤ K * √d by positivity)
        dsimp only [d, Y] at h
        nlinarith only [h]
  have hI2 : (∫ r in Ioi β, D2 r) ≤ (9 / 8) * (V / K) := by
    dsimp only [D2]
    rw [integral_const_mul, hi2.2]
    dsimp only [V, cornerInnerWeight, d, Y]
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

/-- The two inner dressed corner placements centered by their one-loop tail coefficient. -/
theorem abs_uBDT_corner_inner_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T) (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (uBDT P 5 p q T + uBDT P 8 p q T)).re -
      ((oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail (vpPhotonT 1 a b T) 0)| ≤ 200 / √T := by
  intro a b
  let R := vpPhotonT 1 a b T
  let K := √T
  let G := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R false (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R false (b ^ 2) y.1 y.2 x r
  let C := fun x => (cornerC0 x / (ladderInnerMass 1 a x / x) -
    cornerC0 x / (ladderInnerMass 1 b x / x)) * photonTail R 0
  let D := fun y => (6 / K) * cornerInnerWeight y
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hK : 0 < K := sqrt_pos.2 hTp
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨hi, hI, e5⟩ := uBDT_corner_radial_integrable P he hm true false hp hpq hTp hpT hqT
  have e8 := uBDT_corner_eq_integral_cornerDressedRadial P he hm false false hp hpq hTp hpT hqT
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 5 p q T).re =
    ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e5
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 8 p q T).re =
    ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e8
  have hC : IntegrableOn C (Ioo (0 : ℝ) 1) :=
    ((integrableOn_cornerEll a).sub (integrableOn_cornerEll b)).mul_const _
  have eC : (∫ x in Ioo (0 : ℝ) 1, C x) =
      (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0 := by
    rw [show (∫ x in Ioo (0 : ℝ) 1, C x) =
      ((∫ x in Ioo (0 : ℝ) 1, cornerC0 x / (ladderInnerMass 1 a x / x)) -
        ∫ x in Ioo (0 : ℝ) 1, cornerC0 x / (ladderInnerMass 1 b x / x)) * photonTail R 0 by
      dsimp only [C]
      rw [integral_mul_const, integral_sub (integrableOn_cornerEll a) (integrableOn_cornerEll b)],
      setIntegral_cornerEll ha, setIntegral_cornerEll hb]
    ring
  have hs (y : ℝ × ℝ) (hy : y ∈ innerTriangle) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      |G y x - C x| ≤ D y := by
    obtain ⟨h3, h4, hY⟩ := hy
    obtain ⟨hIa, ea⟩ := corner_inner_slice a ha hab hTp h3 h4 hY hx
    obtain ⟨hIb, eb⟩ := corner_inner_slice b ha hab hTp h3 h4 hY hx
    dsimp only [G, C, D]
    rw [integral_sub hIa hIb]
    simp only [R, sub_mul]
    rw [show ∀ u v a b : ℝ, u - v - (a - b) = (u - a) - (v - b) by intros; ring]
    exact (abs_sub ..).trans (by linarith only [ea, eb,
      show 6 / K * cornerInnerWeight y = 2 * (3 * cornerInnerWeight y / K) by ring])
  have hY : ∀ᵐ y ∂volume.restrict innerTriangle,
      |(∫ x in Ioo (0 : ℝ) 1, G y x) - ∫ x in Ioo (0 : ℝ) 1, C x| ≤ D y := by
    filter_upwards [hi, ae_restrict_mem measurableSet_innerTriangle] with y hy hym
    rw [← integral_sub hy.2 hC, ← Real.norm_eq_abs]
    have hn := norm_setIntegral_le_of_norm_le_const
      (f := fun x => G y x - C x) (μ := volume) (by simp : volume (Ioo (0 : ℝ) 1) < ⊤)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hs y hym x hx)
    simpa only [volume_real_Ioo_of_le zero_le_one, sub_zero, mul_one] using hn
  have hConst : IntegrableOn (fun _y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1, C x) innerTriangle :=
    integrableOn_const (ne_of_lt QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top)
  have hB := norm_integral_le_of_norm_le (corner_inner_weight.1.const_mul (6 / K))
    (f := fun y => (∫ x in Ioo (0 : ℝ) 1, G y x) - ∫ x in Ioo (0 : ℝ) 1, C x)
    (hY.mono fun y hy => (Real.norm_eq_abs _).trans_le hy)
  change ‖∫ y in innerTriangle, (∫ x in Ioo (0 : ℝ) 1, G y x) -
    ∫ x in Ioo (0 : ℝ) 1, C x‖ ≤ ∫ y in innerTriangle, (6 / K) * cornerInnerWeight y at hB
  rw [Real.norm_eq_abs, integral_sub hI hConst, integral_corner_const_triangle,
    integral_const_mul] at hB
  have hB' : |(∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) -
      (∫ x in Ioo (0 : ℝ) 1, C x) / 2| ≤ 6 / K * 8 :=
    hB.trans (mul_le_mul_of_nonneg_left corner_inner_weight.2 (by positivity))
  rw [mul_add, Complex.add_re, mul_add, e5, e8]
  change |(∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) +
    (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) -
    (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0| ≤ 200 / K
  rw [← eC, show ∀ u v : ℝ, u + u - v = 2 * (u - v / 2) by intros; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (6 / K * 8) := mul_le_mul_of_nonneg_left hB' (by norm_num)
    _ ≤ _ := by
      rw [show 2 * (6 / K * 8) = 96 / K by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hK.le

end QED.ChainProof.SetCRegDisp

end
