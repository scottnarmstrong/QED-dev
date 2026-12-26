/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndCornerOuter.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisLog
public import QED.FourLoop.SetOne.CubicCornerOuter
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
# Outer corner truncation and the radial error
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

private theorem outer_root_photon_bound {T s A a : ℝ} (hrd : Ready T ψ) (hs : 0 ≤ s) (hA : 0 < A) (ha : 0 < a) :
    |ψ (s + A / a)| ≤ √a / (2 * √T * √A) := by
  have hT := hrd.pos
  have hz : 0 < s + A / a := add_pos_of_nonneg_of_pos hs (div_pos hA ha)
  have he : A / a ≤ s + A / a := le_add_of_nonneg_left hs
  calc
    _ ≤ 1 / (2 * √T * √(s + A / a)) := (root_bounds hrd hz).1
    _ ≤ 1 / (2 * √T * √(A / a)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = _ := by
      rw [sqrt_div hA.le]
      field_simp [(sqrt_pos.2 ha).ne', (sqrt_pos.2 hA).ne', (sqrt_pos.2 hT).ne']

theorem outer_leading_cut {T s A B c L : ℝ}
    (hrd : Ready T ψ) (hs : 0 < s)
    (hA : 0 < A) (hAB : A ≤ B) (hc : 0 ≤ c) (hcL : c ≤ L) (hL : 0 < L) :
    let R := ψ
    let J := fun a => (R (s + A / a) - R (s + B / a)) / a
    IntegrableOn J (Ioi c) ∧
      |(∫ a in Ioi c, J a) - R s * Real.log (B / A)| ≤ 3 * √L / (√T * √A) := by
  intro R J
  have hT := hrd.pos
  let K := √T
  let M := 1 / (K * √A)
  have hK : 0 < K := sqrt_pos.2 hT
  have hAr : 0 < √A := sqrt_pos.2 hA
  have hB := hA.trans_le hAB
  have hR : Measurable R := hrd.meas
  obtain ⟨hi, ei⟩ := outer_inv_root_integral hL
  have hd (a : ℝ) (ha : 0 < a) : |J a| ≤ M * (√a)⁻¹ := by
    have eA := outer_root_photon_bound hrd hs.le hA ha
    have eB : |R (s + B / a)| ≤ √a / (2 * K * √A) :=
      (outer_root_photon_bound hrd hs.le hB ha).trans
        (div_le_div_of_nonneg_left (sqrt_nonneg a) (by positivity : 0 < 2 * K * √A) (by gcongr))
    dsimp only [J]
    rw [abs_div, abs_of_pos ha]
    have hh : |R (s + A/a)| + |R (s + B/a)| ≤
        √a / (2 * K * √A) + √a / (2 * K * √A) := by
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
  obtain ⟨hh, eh⟩ := integral_ladderOuterLeading_log hrd hs hL hA hAB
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
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hu']
        calc
          _ ≤ (1 / (2*K*√u)) / u := by
            refine div_le_div_of_nonneg_right ((root_bounds hrd hsu).1.trans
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

private theorem outer_radial_root_bounds {T Y a D u : ℝ} (hrd : Ready T ψ) (hY : 0 < Y) (ha : 0 < a) (hu : 0 < u) (hD : 0 ≤ D) :
    let s := (Y ^ 2 + u + D) / a
    let R := ψ
    |R s| ≤ √a / (2 * √T * Y) ∧ |deriv R s| ≤ 3 * (a * √a) / (4 * √T * Y * u) := by
  intro s R
  have hT := hrd.pos
  let E := Y ^ 2 + u
  have hE : 0 < E := add_pos_of_nonneg_of_pos (sq_nonneg _) hu
  have hEs : E / a ≤ s := div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) ha.le
  have hs : 0 < s := (div_pos hE ha).trans_le hEs
  have h1 : Y ^ 2 / a ≤ s :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu.le) ha.le).trans hEs
  obtain ⟨hR, hR'⟩ := root_bounds hrd hs
  have hK := sqrt_pos.2 hT
  have ha' := sqrt_pos.2 ha
  have hr : |R s| ≤ √a / (2 * √T * Y) := by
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

theorem outer_radial_error {T y3 y4 x : ℝ} (μ : ℝ) (hμ : 0 ≤ μ)
    (hrd : Ready T ψ)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := ψ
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
  have hT := hrd.pos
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
    obtain ⟨hR, hR'⟩ := outer_radial_root_bounds hrd hy hz0 hxr (mul_nonneg hμ hd.le)
    change |R ((Y ^ 2 + r z * x + μ * d) / z)| ≤ _ at hR
    change |deriv R ((Y ^ 2 + r z * x + μ * d) / z)| ≤ _ at hR'
    obtain ⟨h2, h1⟩ := abs_cornerRadial_coefficients_le h3 h4 hY hx hr0
    have hrz : 0 < √z := sqrt_pos.2 hz0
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
      rw [abs_mul, abs_div, abs_of_pos hz0]
      calc
        _ ≤ (9 * x / (8 * r z) / z) * (√z / (2 * K * Y)) :=
          mul_le_mul (div_le_div_of_nonneg_right h1 hz0.le) hR (abs_nonneg _) (by positivity)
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
  have hR : Measurable R := hrd.meas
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
end
end QED.ChainPilot.Centered
end
