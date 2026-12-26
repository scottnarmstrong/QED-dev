/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndCornerOuter.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisCut
public import QED.FourLoop.SetTwo.CenterAxisCorner
import all QED.ChainProof.SetCRegBndCornerOuter
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The outer corners with a signed insertion
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.WickModel QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitLLink (oneLoopF2 ladderInnerMass)

private theorem outer_leading_centered {p q T Y e x c L : ℝ}
    (hrd : Ready T ψ) (hp : 0 < p) (hp₁ : p ≤ 1) (hq₁ : 1 ≤ q) (hT : 1 ≤ T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (he : 0 ≤ e) (he₁ : e ≤ 1 / 4) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : 0 ≤ c) (hcL : c ≤ L) (hL : 0 < L) (hLx : x ^ 2 * √L ≤ √Y) :
    let R := ψ
    let d := 1 - Y
    let s := x ^ 2 / (1 - x)
    let A := Y ^ 2 + e * s + p ^ 2 * d
    let B := Y ^ 2 + e * s + q ^ 2 * d
    let J := fun a => (R (s + A / a) - R (s + B / a)) / a
    IntegrableOn J (Ioi c) ∧
      |x ^ 2 / 2 * (∫ a in Ioi c, J a) - x ^ 2 * R s * Real.log q| ≤
        (1 / 4 + 1 / √d + (7 / 2) / √Y) / √T := by
  intro R d s A B J
  let K := √T
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < Y := hy.1
  have hd : 0 < d := sub_pos.mpr hy.2
  have hs : 0 < s := div_pos (sq_pos_of_pos hx0) (sub_pos.mpr hx.2)
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hK : 0 < K := sqrt_pos.2 hTp
  have hpq := hp₁.trans hq₁
  have hAy : Y ^ 2 ≤ A := le_add_of_nonneg_right (by positivity) |>.trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg p) hd.le))
  have hA := (sq_pos_of_pos hy0).trans_le hAy
  have hAB : A ≤ B := by
    change Y ^ 2 + e * s + p ^ 2 * d ≤ Y ^ 2 + e * s + q ^ 2 * d
    gcongr
  obtain ⟨hi, hcut⟩ := outer_leading_cut hrd hs hA hAB hc hcL hL
  refine ⟨hi, ?_⟩
  have h1 : |x ^ 2 / 2 * ((∫ a in Ioi c, J a) - R s * Real.log (B / A))| ≤
      (3 / 2) / √Y / K := by
    have hAy' := sqrt_le_sqrt hAy
    rw [sqrt_sq hy0.le] at hAy'
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ x ^ 2 / 2)).trans ?_
    have hYr := sqrt_pos.2 hy0
    have hAr := sqrt_pos.2 hA
    calc
      _ = (3 / 2) * (x ^ 2 * √L) / (K * √A) := by ring
      _ ≤ (3 / 2) * √Y / (K * Y) := by
        gcongr
      _ = _ := by
        field_simp [hK.ne', hy0.ne', hYr.ne']
        nlinarith only [sq_sqrt hy0.le]
  have hRa : |R s| * √s ≤ 1 / (2 * K) := by
    refine (mul_le_mul_of_nonneg_right (root_bounds hrd hs).1
      (sqrt_nonneg s)).trans_eq ?_
    field_simp [hK.ne', (sqrt_pos.2 hs).ne']
    rfl
  have hR : |R s| ≤ 1 / K :=
    (flat hrd hs.le).trans (one_div_le_one_div_of_le hK (Real.sqrt_le_self_iff.2 (Or.inr hT)))
  have hLog := outer_abs_log_mass_ratio hp hp₁ hq₁ hy he he₁ hs.le
  have h2 : |x ^ 2 / 2 * R s * (Real.log (B / A) - 2 * Real.log q)| ≤
      (1 / 4 + 1 / √d + 2 / √Y) / K := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    have hx2 := pow_le_one₀ hx.1.le hx.2.le (n := 2)
    have he : x ^ 2 / 2 * |R s| * (√s + 2 / √d + 4 / √Y) =
        x ^ 2 / 2 * (|R s| * √s + |R s| * (2 / √d + 4 / √Y)) := by ring
    calc
      _ ≤ x ^ 2 / 2 * |R s| * (√s + 2 / √d + 4 / √Y) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ ≤ _ := by
        rw [he]
        have h0 := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ 2 / √d + 4 / √Y)
        have h := mul_le_mul (show x ^ 2 / 2 ≤ 1 / 2 by linarith)
          (add_le_add hRa h0) (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact h.trans_eq (by ring)
  rw [show x ^ 2 / 2 * (∫ a in Ioi c, J a) - x ^ 2 * R s * Real.log q =
      x ^ 2 / 2 * ((∫ a in Ioi c, J a) - R s * Real.log (B / A)) +
      x ^ 2 / 2 * R s * (Real.log (B / A) - 2 * Real.log q) by ring]
  exact (abs_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem outer_slice {p q T : ℝ} (hrd : Ready T ψ) (hp : 0 < p) (hp₁ : p ≤ 1) (hq₁ : 1 ≤ q)
    (hT : 1 ≤ T) {y3 y4 x : ℝ} (h3 : 0 < y3) (h4 : 0 < y4)
    (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := ψ
    let β := cornerLower y3 y4 x
    let F := ∫ r in Ioi β, cornerDressedRadial R true (p ^ 2) y3 y4 x r -
      cornerDressedRadial R true (q ^ 2) y3 y4 x r
    |F - x ^ 2 * R (x ^ 2 / (1 - x)) * Real.log q| ≤
      (cornerOuterXWeight x * cornerW (y3, y4) + cornerOuterWeight (y3, y4)) / √T := by
  intro R β F
  let Y := y3 + y4
  let d := 1 - Y
  let e := y3 * y4
  let g := cornerG y3 y4
  let k := (1 - x) / x
  let L := k * g
  let c := k * β - e
  let a := fun r => k * r - e
  let s := x ^ 2 / (1 - x)
  let A := fun μ => Y ^ 2 + e * s + μ * d
  let u := fun μ r => (Y ^ 2 + r * x + μ * d) / a r
  let err := fun μ r => -(cornerRadialCoeff2 y3 y4 x r / a r ^ 2) * deriv R (u μ r) +
    (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / a r * R (u μ r)
  let J := fun z => (R (s + A (p ^ 2) / z) - R (s + A (q ^ 2) / z)) / z
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x := sub_pos.mpr hx1
  have hk : 0 < k := div_pos h1x hx0
  have hy : 0 < Y := add_pos h3 h4
  have hd : 0 < d := sub_pos.mpr hY
  have hg : 0 < g := cornerG_pos h3 hY
  have he : 0 < e := mul_pos h3 h4
  have hL : 0 < L := mul_pos hk hg
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hpq := hp₁.trans hq₁
  have hY' : Y ∈ Ioo 0 1 := ⟨hy, hY⟩
  have he' : e ≤ 1 / 4 := by
    have := sq_nonneg (y3 - y4)
    dsimp only [e]
    nlinarith only [hY, hy, this, mul_nonneg (sub_nonneg.mpr hY.le) (add_nonneg hy.le zero_le_one)]
  have eβ : β = max g (e / k) := by unfold β cornerLower k; rw [div_div_eq_mul_div]; rfl
  have hc : 0 ≤ c := sub_nonneg.mpr (by
    rw [mul_comm k, ← div_le_iff₀ hk, eβ]
    exact le_max_right _ _)
  have hcL : c ≤ L := by
    unfold c L
    rw [eβ, mul_max_of_nonneg _ _ hk.le, ← max_sub_sub_right]
    apply max_le
    · exact sub_le_self _ he.le
    · rw [mul_div_cancel₀ _ hk.ne', sub_self]
      exact hL.le
  have hGy : g ≤ Y := by
    have hh : cornerG y3 y4 = y3 * d := by unfold cornerG d Y; ring
    change cornerG y3 y4 ≤ Y
    rw [hh]
    have hd₁ : d ≤ 1 := sub_le_self _ hy.le
    exact (mul_le_of_le_one_right h3.le hd₁).trans (le_add_of_nonneg_right h4.le)
  have hLx : x ^ 2 * √L ≤ √Y := by
    have hxr := sqrt_pos.2 hx0
    have hx2 : x ^ 2 ≤ √x := by
      have hh : x ^ 2 ≤ x := by nlinarith only [mul_nonneg hx0.le h1x.le]
      exact hh.trans (by
        simpa only [sqrt_sq hx0.le] using sqrt_le_sqrt hh)
    have h1xr : √(1 - x) ≤ 1 := by simpa using sqrt_le_sqrt (sub_le_self 1 hx0.le)
    calc
      _ = (x ^ 2 / √x) * √(1 - x) * √g := by
        dsimp only [L, k]
        rw [sqrt_mul hk.le, sqrt_div h1x.le]
        ring
      _ ≤ √g := by
        have h := mul_le_mul ((div_le_one hxr).2 hx2) h1xr (sqrt_nonneg _) zero_le_one
        exact mul_le_of_le_one_left (sqrt_nonneg g) (by simpa only [one_mul] using h)
      _ ≤ _ := sqrt_le_sqrt hGy
  obtain ⟨hJ, eJ⟩ := outer_leading_centered hrd hp hp₁ hq₁ hT hY' he.le he' hx hc hcL hL hLx
  obtain ⟨hIa, ea⟩ := outer_radial_error (p ^ 2) (sq_nonneg _) hrd h3 h4 hY hx
  obtain ⟨hIb, eb⟩ := outer_radial_error (q ^ 2) (sq_nonneg _) hrd h3 h4 hY hx
  have eA (r : ℝ) : a r = -e + k * r := by dsimp only [a]; ring
  have eC : -e + k * β = c := by dsimp only [c]; ring
  have hAff := corner_affine_Ioi (A := -e) (β := β) hk J
  rw [eC] at hAff
  let D := fun r => cornerC0 x * J (a r)
  have hDI : IntegrableOn D (Ioi β) := by
    dsimp only [D]
    simp_rw [eA]
    exact (hAff.1.mpr hJ).const_mul _
  have eD : (∫ r in Ioi β, D r) = x ^ 2 / 2 * ∫ z in Ioi c, J z := by
    dsimp only [D]
    simp_rw [eA]
    rw [integral_const_mul, hAff.2]
    have ee : cornerC0 x * (1 / k) = x ^ 2 / 2 := by
      dsimp only [k, cornerC0]
      field_simp [hx0.ne', h1x.ne']
    rw [← mul_assoc, ee]
  have erad (r : ℝ) (hr : r ∈ Ioi β) :
      cornerDressedRadial R true (p ^ 2) y3 y4 x r -
        cornerDressedRadial R true (q ^ 2) y3 y4 x r =
        D r + (err (p ^ 2) r - err (q ^ 2) r) := by
    have er : r * (1 - x) / x - y3 * y4 = a r := by dsimp only [a, e, k]; ring
    have ed : 1 - y3 - y4 = d := by dsimp only [d, Y]; ring
    have ha : 0 < a r := er ▸ (corner_radial_widths h3 hY hx hr).2.2
    have eu (μ : ℝ) : u μ r = s + A μ / a r := by
      have es : s * k = x := by dsimp only [s, k]; field_simp [hx0.ne', h1x.ne']
      dsimp only [u, A]
      field_simp [ha.ne']
      dsimp only [a]
      linear_combination -r * es
    rw [cornerDressedRadial_eq_coefficients R true _ h3 hY hx hr,
      cornerDressedRadial_eq_coefficients R true _ h3 hY hx hr]
    simp only [ite_true, er, ed]
    change -(cornerRadialCoeff2 y3 y4 x r / a r ^ 2) * deriv R (u (p ^ 2) r) +
      cornerRadialCoeff1 y3 y4 x r / a r * R (u (p ^ 2) r) -
        (-(cornerRadialCoeff2 y3 y4 x r / a r ^ 2) * deriv R (u (q ^ 2) r) +
          cornerRadialCoeff1 y3 y4 x r / a r * R (u (q ^ 2) r)) = _
    simp only [err, D, J, eu]
    ring
  have eF : F = x ^ 2 / 2 * (∫ z in Ioi c, J z) +
      ((∫ r in Ioi β, err (p ^ 2) r) - ∫ r in Ioi β, err (q ^ 2) r) := by
    dsimp only [F]
    change IntegrableOn (err (p ^ 2)) (Ioi β) at hIa
    change IntegrableOn (err (q ^ 2)) (Ioi β) at hIb
    rw [setIntegral_congr_fun measurableSet_Ioi erad]
    calc
      _ = (∫ r in Ioi β, D r) + ∫ r in Ioi β, err (p ^ 2) r - err (q ^ 2) r :=
        integral_add hDI (hIa.sub hIb)
      _ = _ := by rw [eD, integral_sub hIa hIb]
  have hErr : |(∫ r in Ioi β, err (p ^ 2) r) - ∫ r in Ioi β, err (q ^ 2) r| ≤
      cornerOuterXWeight x * cornerW (y3, y4) / √T := by
    have h := (abs_sub ..).trans (add_le_add ea eb)
    refine h.trans ?_
    have eL : √L = √(1 - x) * √g / √x := by
      dsimp only [L, k]
      rw [sqrt_mul hk.le, sqrt_div h1x.le]
      ring
    have hx' : √x ≤ 1 := by simpa using sqrt_le_sqrt hx.2.le
    calc
      _ = ((9 / 2 * x + 3) / (√T * Y * √L)) := by ring
      _ ≤ _ := by
        rw [eL]
        have ee : (9 / 2 * x + 3) / (√T * Y * (√(1 - x) * √g / √x)) =
            √x * (cornerOuterXWeight x * cornerW (y3, y4) / √T) := by
          unfold cornerOuterXWeight cornerW
          change _ = √x * (((9 / 2 * x + 3) / √(1 - x)) * (Y * √g)⁻¹ / √T)
          field_simp [(sqrt_pos.2 hx0).ne']
        rw [ee]
        exact mul_le_of_le_one_left (by unfold cornerOuterXWeight cornerW; positivity) hx'
  rw [eF, add_sub_right_comm]
  exact (abs_add_le ..).trans ((add_le_add eJ hErr).trans_eq (by
    unfold cornerOuterWeight
    change (1 / 4 + 1 / √d + (7 / 2) / √Y) / √T + _ = _
    ring))

/-- The two outer corners after subtracting their common heavy logarithm. -/
theorem corner_outer (P : Params) (hrd : Ready T R) (hT : 1 ≤ T)
    (ha : 0 < a) (hpa : a ≤ 1) (hqb : 1 ≤ b) :
    |2 * Cubic.corner R a b true - Real.log b * val R| ≤ 250 / √T := by
  let K := √T
  let G := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R true (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R true (b ^ 2) y.1 y.2 x r
  let C := fun x : ℝ => x ^ 2 * R (x ^ 2 / (1 - x)) * Real.log b
  let H := fun y => (13 * cornerW y + cornerOuterWeight y) / K
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hK : 0 < K := sqrt_pos.2 hTp
  obtain ⟨hi,hI,_⟩ := corner_move P hrd ha (hpa.trans hqb) true
  have es (x : ℝ) : shellArg 1 x = x ^ 2 / (1 - x) := by
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
  have hC : IntegrableOn C (Ioo 0 1) := by
    have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (val_int hrd)).mul_const (Real.log b)
    simpa only [IntegrableOn, C, valueAt, es] using h
  have eC : (∫ x in Ioo (0 : ℝ) 1, C x) = Real.log b * val R := by
    dsimp only [C, val, valueAt]
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [es]
    ring
  have hY : ∀ᵐ y ∂volume.restrict innerTriangle,
      |(∫ x in Ioo (0 : ℝ) 1, G y x) - ∫ x in Ioo (0 : ℝ) 1, C x| ≤ H y := by
    filter_upwards [hi, ae_restrict_mem measurableSet_innerTriangle] with y hy hym
    obtain ⟨h3, h4, hY⟩ := hym
    let W := cornerW y
    let M := cornerOuterWeight y
    have hW : 0 ≤ W := by unfold W cornerW; positivity
    have hI' : IntegrableOn (fun x => (cornerOuterXWeight x * W + M) / K) (Ioo 0 1) :=
      ((outer_x_weight_integral.1.mul_const W).add (integrableOn_const (by simp))).div_const K
    have hn := norm_integral_le_of_norm_le hI' (f := fun x => G y x - C x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      exact outer_slice hrd ha hpa hqb hT h3 h4 hY hx)
    change ‖∫ x in Ioo (0 : ℝ) 1, G y x - C x‖ ≤
      ∫ x in Ioo (0 : ℝ) 1, (cornerOuterXWeight x * W + M) / K at hn
    rw [Real.norm_eq_abs, integral_sub hy.2 hC, integral_div,
      integral_add (outer_x_weight_integral.1.mul_const W) (integrableOn_const (by simp)),
      setIntegral_const, volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul] at hn
    have eW : (∫ x in Ioo (0 : ℝ) 1, cornerOuterXWeight x * W) =
        (∫ x in Ioo (0 : ℝ) 1, cornerOuterXWeight x) * W := integral_mul_const W _
    rw [eW] at hn
    exact hn.trans (div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_right outer_x_weight_integral.2 hW) M) hK.le)
  have hH : IntegrableOn H innerTriangle :=
    ((integrableOn_cornerW.const_mul 13).add outer_triangle_weight_integral.1).div_const K
  have hConst : IntegrableOn (fun _y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1, C x) innerTriangle :=
    integrableOn_const (ne_of_lt QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top)
  have hB := norm_integral_le_of_norm_le hH
    (f := fun y => (∫ x in Ioo (0 : ℝ) 1, G y x) - ∫ x in Ioo (0 : ℝ) 1, C x)
    (hY.mono fun y hy => (Real.norm_eq_abs _).trans_le hy)
  change ‖∫ y in innerTriangle, (∫ x in Ioo (0 : ℝ) 1, G y x) -
    ∫ x in Ioo (0 : ℝ) 1, C x‖ ≤ ∫ y in innerTriangle, H y at hB
  dsimp only [H] at hB
  rw [Real.norm_eq_abs, integral_sub hI hConst, integral_corner_const_triangle, integral_div,
    integral_add (integrableOn_cornerW.const_mul 13) outer_triangle_weight_integral.1,
    integral_const_mul] at hB
  have hBound : |(∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) -
      (∫ x in Ioo (0 : ℝ) 1, C x) / 2| ≤ 114 / K :=
    hB.trans (div_le_div_of_nonneg_right
      (by linarith only [outer_cornerW_integral_le, outer_triangle_weight_integral.2]) hK.le)
  rw [two_mul, ← eC,
    show ∀ u v : ℝ, u + u - v = 2 * (u - v / 2) by intros; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (114 / K) := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ ≤ _ := by
      rw [show 2 * (114 / K) = 228 / K by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hK.le
end
end QED.ChainPilot.Centered
end
