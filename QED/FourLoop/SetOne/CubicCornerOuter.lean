/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndCornerOuter.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCornerInner
public import QED.ChainProof.SetCRegBndCornerOuter
import all QED.ChainProof.SetCRegBndCornerOuter
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer corner pair after subtracting the heavy logarithm
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.WickModel QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCCorner
open QED.TwoLoop.UnitSCCornerMain (cornerW integrableOn_cornerW inv_sqrt_mul_le
  integrableOn_inv_sqrt_mul)
open QED.TwoLoop.UnitSCCornerMain (integrableOn_inv_sqrt integrableOn_inv_sqrt_one_sub)
private theorem outer_root_photon_bound {p q T s A a : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hT : 0 < T) (hs : 0 ≤ s) (hA : 0 < A) (ha : 0 < a) :
    line3 1 p q T (s + A / a) ≤ √a / (2 * √T * √A) := by
  have hz : 0 < s + A / a := add_pos_of_nonneg_of_pos hs (div_pos hA ha)
  have he : A / a ≤ s + A / a := le_add_of_nonneg_left hs
  calc
    _ ≤ 1 / (2 * √T * √(s + A / a)) := (cornerPhoton_sqrt_bounds hp hpq hT hz).1
    _ ≤ 1 / (2 * √T * √(A / a)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = _ := by
      rw [sqrt_div hA.le]
      field_simp [(sqrt_pos.2 ha).ne', (sqrt_pos.2 hA).ne', (sqrt_pos.2 hT).ne']

private theorem outer_leading_cut {p q T s A B c L : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s)
    (hA : 0 < A) (hAB : A ≤ B) (hc : 0 ≤ c) (hcL : c ≤ L) (hL : 0 < L) :
    let R := line3 1 p q T
    let J := fun a => (R (s + A / a) - R (s + B / a)) / a
    IntegrableOn J (Ioi c) ∧
      |(∫ a in Ioi c, J a) - R s * Real.log (B / A)| ≤ 3 * √L / (√T * √A) := by
  intro R J
  let K := √T
  let M := 1 / (K * √A)
  have hK : 0 < K := sqrt_pos.2 hT
  have hAr : 0 < √A := sqrt_pos.2 hA
  have hB := hA.trans_le hAB
  have hR : Measurable R := (measurable_line3 1 p q).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hi, ei⟩ := outer_inv_root_integral hL
  have hd (a : ℝ) (ha : 0 < a) : |J a| ≤ M * (√a)⁻¹ := by
    have eA := outer_root_photon_bound hp hpq hT hs.le hA ha
    have eB : R (s + B / a) ≤ √a / (2 * K * √A) :=
      (outer_root_photon_bound hp hpq hT hs.le hB ha).trans
        (div_le_div_of_nonneg_left (sqrt_nonneg a) (by positivity : 0 < 2 * K * √A) (by gcongr))
    have ea := line3_nonneg hp (hp.trans_le hpq) hT one_pos
      (add_nonneg hs.le (div_nonneg hA.le ha.le))
    have eb := line3_nonneg hp (hp.trans_le hpq) hT one_pos
      (add_nonneg hs.le (div_nonneg hB.le ha.le))
    dsimp only [J]
    rw [abs_div, abs_of_pos ha]
    have hh : |R (s + A/a)| + |R (s + B/a)| ≤
        √a / (2 * K * √A) + √a / (2 * K * √A) := by
      rw [abs_of_nonneg ea, abs_of_nonneg eb]
      exact add_le_add eA eB
    refine (div_le_div_of_nonneg_right ((abs_sub ..).trans hh) ha.le).trans_eq ?_
    dsimp only [M]
    have h := sqrt_pos.2 ha
    field_simp [ha.ne', h.ne', hK.ne', hAr.ne']
    nlinarith only [sq_sqrt ha.le]
  have hsub : Ioc c L ⊆ Ioc (0 : ℝ) L := Ioc_subset_Ioc_left hc
  have hM : IntegrableOn (fun a => M * (√a)⁻¹) (Ioc 0 L) := hi.const_mul _
  have hlo : IntegrableOn J (Ioc c L) := by
    refine (hM.mono_set hsub).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold J
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      rw [Real.norm_eq_abs]
      exact hd a (hc.trans_lt ha.1)
  have hLo : |∫ a in Ioc c L, J a| ≤ 2 * √L / (K * √A) := by
    have h := norm_integral_le_of_norm_le (hM.mono_set hsub) (f := J) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      rw [Real.norm_eq_abs]
      exact hd a (hc.trans_lt ha.1))
    rw [Real.norm_eq_abs] at h
    refine h.trans ((setIntegral_mono_set hM (ae_of_all _ (fun _ => by dsimp only [M]; positivity))
      (Eventually.of_forall hsub)).trans_eq ?_)
    rw [integral_const_mul, ei]
    dsimp only [M]
    ring
  obtain ⟨hh, eh⟩ := integral_ladderOuterLeading_log hp hpq hT hs hL hA hAB
  have hhi : IntegrableOn J (Ioi L) := (integrableOn_Ioi_shift_iff J L).2 hh
  have ehi : (∫ a in Ioi L, J a) = R s * Real.log (B / A) -
      ∫ u in A / L..B / L, R (s + u) / u := by
    rw [integral_Ioi_shift J L]
    exact eh
  have ht : |∫ u in A / L..B / L, R (s + u) / u| ≤ √L / (K * √A) := by
    have hab := div_le_div_of_nonneg_right hAB hL.le
    have hA' := div_pos hA hL
    let f := fun u : ℝ => 1 / (u * √u)
    have hif : IntegrableOn (fun u => (1 / (2*K)) * f u) (Ioi (A / L)) :=
      (corner_inv_cube_integral hA').1.const_mul _
    have hsub' : Ioc (A / L) (B / L) ⊆ Ioi (A / L) := Ioc_subset_Ioi_self
    rw [intervalIntegral.integral_of_le hab]
    have hn := norm_integral_le_of_norm_le (hif.mono_set hsub')
      (f := fun u => R (s+u)/u) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu' := hA'.trans hu.1
        have hsu := add_pos hs hu'
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (line3_nonneg hp (hp.trans_le hpq) hT one_pos hsu.le) hu'.le)]
        calc
          _ ≤ (1 / (2*K*√u)) / u := by
            refine div_le_div_of_nonneg_right ((cornerPhoton_sqrt_bounds hp hpq hT hsu).1.trans
              (one_div_le_one_div_of_le (by positivity) (by gcongr; linarith))) hu'.le
          _ = _ := by dsimp only [f]; ring)
    rw [Real.norm_eq_abs] at hn
    have hpw : 0 ≤ᵐ[volume.restrict (Ioi (A / L))] (fun u => (1 / (2*K)) * f u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' := hA'.trans hu
      dsimp only [f]
      positivity
    refine hn.trans ((setIntegral_mono_set hif hpw (Eventually.of_forall hsub')).trans_eq ?_)
    rw [integral_const_mul]
    change 1 / (2 * K) * (∫ u in Ioi (A / L), f u) = _
    rw [(corner_inv_cube_integral hA').2, sqrt_div hA.le]
    field_simp [hK.ne', hAr.ne', (sqrt_pos.2 hL).ne']
  obtain ⟨hi, ei⟩ := outer_setIntegral_cut hcL hlo hhi
  refine ⟨hi, ?_⟩
  rw [ei, ehi, show ∀ a b t : ℝ, a + (b - t) - b = a - t by intros; ring]
  exact (abs_sub ..).trans (by linarith only [hLo, ht,
    show 3 * √L / (K * √A) = 2 * √L / (K * √A) + √L / (K * √A) by ring])

private theorem outer_radial_root_bounds {p q T Y a D u : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hT : 0 < T) (hY : 0 < Y) (ha : 0 < a) (hu : 0 < u) (hD : 0 ≤ D) :
    let s := (Y ^ 2 + u + D) / a
    let R := line3 1 p q T
    R s ≤ √a / (2 * √T * Y) ∧ |deriv R s| ≤ 3 * (a * √a) / (4 * √T * Y * u) := by
  intro s R
  let E := Y ^ 2 + u
  have hE : 0 < E := add_pos_of_nonneg_of_pos (sq_nonneg _) hu
  have hEs : E / a ≤ s := div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) ha.le
  have hs : 0 < s := (div_pos hE ha).trans_le hEs
  have h1 : Y ^ 2 / a ≤ s :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu.le) ha.le).trans hEs
  obtain ⟨hR, hR'⟩ := cornerPhoton_sqrt_bounds hp hpq hT hs
  have hK := sqrt_pos.2 hT
  have ha' := sqrt_pos.2 ha
  have hr : R s ≤ √a / (2 * √T * Y) := by
    refine hR.trans ((one_div_le_one_div_of_le
      (by positivity : 0 < 2 * √T * √(Y^2/a)) (by gcongr)).trans_eq ?_)
    rw [sqrt_div (sq_nonneg Y), sqrt_sq hY.le]
    field_simp [hK.ne', hY.ne', ha'.ne']
  have hsE : 2 * Y * u ≤ E * √E := by
    have hgm : 2 * Y * √u ≤ E := by
      dsimp only [E]
      nlinarith only [sq_nonneg (Y - √u), sq_sqrt hu.le]
    have hm := mul_le_mul hgm (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg Y)))
      (sqrt_nonneg u) hE.le
    have e : 2 * Y * √u * √u = 2 * Y * u := by rw [mul_assoc, ← pow_two, sq_sqrt hu.le]
    exact e ▸ hm
  have hsE' : 2 * Y * u / (a * √a) ≤ s * √s := by
    refine (div_le_div_of_nonneg_right hsE (by positivity)).trans ?_
    have hn := mul_le_mul hEs (sqrt_le_sqrt hEs) (sqrt_nonneg _) hs.le
    rw [sqrt_div hE.le] at hn
    simpa only [div_mul_div_comm] using hn
  refine ⟨hr, hR'.trans ?_⟩
  calc
    _ ≤ 3 / (2 * √T * (2 * Y * u / (a * √a))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hsE' (by positivity))
    _ = _ := by field_simp [ha.ne', ha'.ne', hK.ne', hY.ne', hu.ne']; ring

private theorem outer_radial_error {p q T y3 y4 x : ℝ} (μ : ℝ) (hμ : 0 ≤ μ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := line3 1 p q T
    let d := 1 - (y3 + y4)
    let k := (1 - x) / x
    let e := y3 * y4
    let a := fun r => k * r - e
    let s := fun r => ((y3 + y4) ^ 2 + r * x + μ * d) / a r
    let err := fun r => -(cornerRadialCoeff2 y3 y4 x r / a r ^ 2) * deriv R (s r) +
      (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / a r * R (s r)
    let β := cornerLower y3 y4 x
    let L := k * cornerG y3 y4
    IntegrableOn err (Ioi β) ∧
      |∫ r in Ioi β, err r| ≤ (9 / 4 * x + 3 / 2) / (√T * (y3 + y4) * √L) := by
  intro R d k e a s err β L
  let Y := y3 + y4
  let K := √T
  let c := k * β - e
  let r := fun a => (a + e) / k
  let G := fun a => err (r a) / k
  let C := (9 * x / 16 + 3 / 8) / (K * Y)
  let M := fun a => C * (1 / (√a * max a L))
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hk : 0 < k := div_pos (sub_pos.mpr hx1) hx0
  have hK : 0 < K := sqrt_pos.2 hT
  have hy : 0 < Y := add_pos h3 h4
  have hd : 0 < d := sub_pos.mpr hY
  have hL : 0 < L := mul_pos hk (cornerG_pos h3 hY)
  have he : 0 < e := mul_pos h3 h4
  have eCut : e / k = y3 * y4 * x / (1 - x) := by
    dsimp only [e, k]
    rw [div_div_eq_mul_div]
  have hc : 0 ≤ c := by
    apply sub_nonneg.mpr
    rw [mul_comm k, ← div_le_iff₀ hk, eCut]
    exact le_max_right _ _
  have hr (a : ℝ) (ha : a ∈ Ioi c) : β < r a := by
    apply (lt_div_iff₀ hk).2
    have h := (sub_lt_iff_lt_add).1 (show k * β - e < a from ha)
    simpa only [mul_comm β k] using h
  have er (z : ℝ) : r (-e + k * z) = z := by dsimp only [r]; field_simp [hk.ne']; ring
  have ea (z : ℝ) : a (r z) = z := by dsimp only [a, r]; field_simp [hk.ne']; ring
  obtain ⟨hM0, eM0⟩ := outer_cap_integral hL
  have hM : IntegrableOn M (Ioi 0) := hM0.const_mul C
  have hgp (z : ℝ) (hz : z ∈ Ioi c) : |G z| ≤ M z := by
    have hz0 : 0 < z := hc.trans_lt hz
    have hr0 := hr z hz
    obtain ⟨hr', hrg, -⟩ := corner_radial_widths h3 hY hx hr0
    have hxr := mul_pos hr' hx0
    have hs0 : 0 ≤ s (r z) := by
      rw [show s (r z) = (Y ^ 2 + r z * x + μ * d) / z by unfold s; rw [ea]]
      positivity
    obtain ⟨hR, hR'⟩ := outer_radial_root_bounds hp hpq hT hy hz0 hxr (mul_nonneg hμ hd.le)
    change R ((Y ^ 2 + r z * x + μ * d) / z) ≤ _ at hR
    change |deriv R ((Y ^ 2 + r z * x + μ * d) / z)| ≤ _ at hR'
    obtain ⟨h2, h1⟩ := abs_cornerRadial_coefficients_le h3 h4 hY hx hr0
    have hrz : 0 < √z := sqrt_pos.2 hz0
    have hRd : 0 ≤ R (s (r z)) := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs0
    have h2' : |-(cornerRadialCoeff2 y3 y4 x (r z) / z ^ 2) *
          deriv R ((Y ^ 2 + r z * x + μ * d) / z)| ≤ 3 / 8 / (K * Y * r z * √z) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg z)]
      calc
        _ ≤ (x / 2 / z ^ 2) * (3 * (z * √z) / (4 * K * Y * (r z * x))) :=
          mul_le_mul (div_le_div_of_nonneg_right h2 (sq_nonneg z)) hR' (abs_nonneg _)
            (by positivity)
        _ = _ := by
          field_simp [hz0.ne', hrz.ne', hK.ne', hy.ne', hr'.ne', hx0.ne']
          nlinarith only [sq_sqrt hz0.le]
    have h1' : |(cornerRadialCoeff1 y3 y4 x (r z) - cornerC0 x) / z *
          R ((Y ^ 2 + r z * x + μ * d) / z)| ≤ 9 * x / 16 / (K * Y * r z * √z) := by
      have hR0 : 0 ≤ R ((Y ^ 2 + r z * x + μ * d) / z) := by
        simpa only [s, ea] using hRd
      rw [abs_mul, abs_div, abs_of_pos hz0, abs_of_nonneg hR0]
      calc
        _ ≤ (9 * x / (8 * r z) / z) * (√z / (2 * K * Y)) :=
          mul_le_mul (div_le_div_of_nonneg_right h1 hz0.le) hR hR0 (by positivity)
        _ = _ := by
          field_simp [hz0.ne', hrz.ne', hK.ne', hy.ne', hr'.ne', hx0.ne']
          nlinarith only [sq_sqrt hz0.le]
    have hcap : max z L ≤ z + e := by
      apply max_le (le_add_of_nonneg_right he.le)
      have := mul_le_mul_of_nonneg_left (sub_pos.mp hrg).le hk.le
      simpa only [L, r, mul_div_cancel₀ _ hk.ne'] using this
    unfold G err s
    rw [ea, abs_div, abs_of_pos hk]
    calc
      _ ≤ (3 / 8 / (K * Y * r z * √z) + 9 * x / 16 / (K * Y * r z * √z)) / k :=
        div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add h2' h1')) hk.le
      _ = C / (√z * (z + e)) := by
        dsimp only [C, r]
        field_simp [hk.ne', hK.ne', hy.ne', hrz.ne', (add_pos hz0 he).ne']
        ring
      _ ≤ M z := by
        dsimp only [M]
        rw [← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_left (by dsimp only [C]; positivity)
          (mul_pos hrz (lt_max_of_lt_left hz0)) (mul_le_mul_of_nonneg_left hcap hrz.le)
  have hR : Measurable R := (measurable_line3 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hSub : Ioi c ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hc
  have hG : IntegrableOn G (Ioi c) := by
    refine (hM.mono_set hSub).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold G err s a r cornerRadialCoeff2 cornerRadialCoeff1
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      simpa only [Real.norm_eq_abs] using hgp z hz
  have ef (z : ℝ) : err z = k * G (-e + k * z) := by
    unfold G
    rw [er, mul_div_cancel₀ _ hk.ne']
  have hC : -e + k * β = c := by dsimp only [c]; ring
  have hab := corner_affine_Ioi (A := -e) (β := β) hk G
  rw [hC] at hab
  refine ⟨((hab.1.mpr hG).const_mul k).congr (ae_of_all _ fun z => (ef z).symm), ?_⟩
  simp_rw [ef]
  rw [integral_const_mul, hab.2]
  have eInt : k * (1 / k * ∫ z in Ioi c, G z) = ∫ z in Ioi c, G z := by field_simp
  rw [eInt]
  have hn := norm_integral_le_of_norm_le (hM.mono_set hSub) (f := G) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simpa only [Real.norm_eq_abs] using hgp z hz)
  rw [Real.norm_eq_abs] at hn
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    dsimp only [M, C]
    positivity
  refine hn.trans ((setIntegral_mono_set hM hpos (Eventually.of_forall hSub)).trans_eq ?_)
  rw [integral_const_mul, eM0]
  change ((9 * x / 16 + 3 / 8) / (K * Y)) * (4 / √L) =
    (9 / 4 * x + 3 / 2) / (K * Y * √L)
  field_simp [hK.ne', hy.ne', (sqrt_pos.2 hL).ne']
  ring

private theorem outer_leading_centered {p q T Y e x c L : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hq₁ : 1 ≤ q) (hT : 1 ≤ T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (he : 0 ≤ e) (he₁ : e ≤ 1 / 4) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : 0 ≤ c) (hcL : c ≤ L) (hL : 0 < L) (hLx : x ^ 2 * √L ≤ √Y) :
    let R := line3 1 p q T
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
  obtain ⟨hi, hcut⟩ := outer_leading_cut hp hpq hTp hs hA hAB hc hcL hL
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
  have hR0 : 0 ≤ R s := line3_nonneg hp (hp.trans_le hpq) hTp one_pos hs.le
  have hRa : R s * √s ≤ 1 / (2 * K) := by
    refine (mul_le_mul_of_nonneg_right (cornerPhoton_sqrt_bounds hp hpq hTp hs).1
      (sqrt_nonneg s)).trans_eq ?_
    field_simp [hK.ne', (sqrt_pos.2 hs).ne']
    rfl
  have hR : R s ≤ 1 / K := by
    have h := line3_le_single one_pos hp hpq hTp hs.le
    rw [one_pow, mul_one] at h
    refine h.trans (one_div_le_one_div_of_le hK ?_)
    have hKt : 1 ≤ K := (le_sqrt (by norm_num) hTp.le).2 (by simpa using hT)
    have hKT : K ≤ T := by nlinarith only [hKt, mul_nonneg hK.le (sub_nonneg.mpr hKt),
      show K ^ 2 = T from sq_sqrt hTp.le]
    linarith only [hKT, hs]
  have hLog := outer_abs_log_mass_ratio hp hp₁ hq₁ hy he he₁ hs.le
  have h2 : |x ^ 2 / 2 * R s * (Real.log (B / A) - 2 * Real.log q)| ≤
      (1 / 4 + 1 / √d + 2 / √Y) / K := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ x ^ 2 / 2) hR0)]
    have hx2 := pow_le_one₀ hx.1.le hx.2.le (n := 2)
    have he : x ^ 2 / 2 * R s * (√s + 2 / √d + 4 / √Y) =
        x ^ 2 / 2 * (R s * √s + R s * (2 / √d + 4 / √Y)) := by ring
    calc
      _ ≤ x ^ 2 / 2 * R s * (√s + 2 / √d + 4 / √Y) :=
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

private theorem outer_slice {p q T : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hq₁ : 1 ≤ q)
    (hT : 1 ≤ T) {y3 y4 x : ℝ} (h3 : 0 < y3) (h4 : 0 < y4)
    (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := line3 1 p q T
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
  obtain ⟨hJ, eJ⟩ := outer_leading_centered hp hp₁ hq₁ hT hY' he.le he' hx hc hcL hL hLx
  obtain ⟨hIa, ea⟩ := outer_radial_error (p ^ 2) (sq_nonneg _) hp hpq hTp h3 h4 hY hx
  obtain ⟨hIb, eb⟩ := outer_radial_error (q ^ 2) (sq_nonneg _) hp hpq hTp h3 h4 hY hx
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

/-- The outer dressed corner pair centered by its heavy-photon logarithm. -/
theorem abs_main3_corner_outer_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T) (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (main3 P 4 p q T + main3 P 9 p q T)).re -
      Real.log b * F| ≤ 250 / √T := by
  intro a b F
  let R := line3 1 a b T
  let K := √T
  let G := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R true (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R true (b ^ 2) y.1 y.2 x r
  let C := fun x : ℝ => x ^ 2 * R (x ^ 2 / (1 - x)) * Real.log b
  let H := fun y => (13 * cornerW y + cornerOuterWeight y) / K
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hK : 0 < K := sqrt_pos.2 hTp
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hb : 0 < b := ha.trans_le hab
  have hi' := main3_corner_radial_integrable P he hm true true hp hpq hTp hpT hqT
  obtain ⟨hi, hI, e4⟩ := hi'
  have e9 := main3_corner_eq_integral_cornerDressedRadial P he hm false true hp hpq hTp hpT hqT
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 4 p q T).re =
    ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e4
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 9 p q T).re =
    ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e9
  have hR : Measurable R := (measurable_line3 1 a b).comp
    (measurable_const.prodMk measurable_id)
  have hC : IntegrableOn C (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := Real.log b / T) (by simp)
      (Measurable.aestronglyMeasurable (by unfold C; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs : 0 ≤ x ^ 2 / (1 - x) := div_nonneg (sq_nonneg _) (sub_pos.mpr hx.2).le
    have hr := line3_nonneg ha hb hTp one_pos hs
    have hp := line3_le_single one_pos ha hab hTp hs
    rw [one_pow, mul_one] at hp
    have hL : 0 ≤ Real.log b := Real.log_nonneg hqb
    unfold C
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hr) hL)]
    have h := hp.trans (one_div_le_one_div_of_le hTp (le_add_of_nonneg_left hs))
    calc
      _ ≤ (1 * (1 / T)) * Real.log b :=
        mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ hx.1.le hx.2.le) h hr zero_le_one) hL
      _ = _ := by ring
  have eC : (∫ x in Ioo (0 : ℝ) 1, C x) = Real.log b * F := by
    have es (x : ℝ) : shellArg 1 x = x ^ 2 / (1 - x) := by
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
    dsimp only [C, F, R]
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [← es, integral_ladderSoft_coefficient_eq]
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
      exact outer_slice ha hpa hqb hT h3 h4 hY hx)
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
  rw [mul_add, Complex.add_re, mul_add, e4, e9, ← eC,
    show ∀ u v : ℝ, u + u - v = 2 * (u - v / 2) by intros; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (114 / K) := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ ≤ _ := by
      rw [show 2 * (114 / K) = 228 / K by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hK.le

end
end QED.ChainPilot.Cubic
end
