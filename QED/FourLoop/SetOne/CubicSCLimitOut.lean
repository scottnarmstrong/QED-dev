/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCOutLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicDeltaSelf
public import QED.FourLoop.SetOne.CubicDeltaCorner
public import QED.ChainProof.SetCRegXFixedT
public import QED.ChainProof.SetCKAXPos
public import QED.ChainProof.SetCKRegCOut
public import QED.ChainProof.SetCKLamOutS
public import QED.ChainProof.SetCRegBndSCOutLim
import all QED.ChainProof.SetCRegBndSCOutLim
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer self-energy and corner limit with the mass counterterm
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainProof.SetCK
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitXClose (integral_triangle_eq_yxi)
open QED.TwoLoop.UnitXGraph (innerTriangle measurableSet_innerTriangle)
private theorem scOut_coeff_dressed {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) :
    let R := line3 1 a b T
    Integrable (scOutSCoeff R) scOutSMeasure ∧ Integrable (scOutCCoeff R) scOutCMeasure ∧
    (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) =
      3 * shell3 T (a ^ 2) (b ^ 2) / 4 := by
  intro R
  have hR : Measurable R := (measurable_line3 1 a b).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hS, eS⟩ := integral_selfOuterPhotonSlice_coefficient ha hab hT
  change Integrable (scOutSCoeff R) scOutSMeasure at hS
  have hi : IntegrableOn (fun x : ℝ => x ^ 2 * R (shellArg 1 x)) (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp)
      ((show Measurable (fun x : ℝ => x ^ 2 * R (shellArg 1 x)) by
        unfold shellArg QED.TwoLoop.UnitVPLink.photonVar
        fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := scOut_shell_pos hx
    have h := line3_le_single one_pos ha hab hT hs.le
    rw [one_pow, mul_one] at h
    change R (shellArg 1 x) ≤ _ at h
    have hn : 0 ≤ R (shellArg 1 x) := line3_nonneg ha (ha.trans_le hab) hT one_pos hs.le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
    exact (mul_le_of_le_one_left hn (pow_le_one₀ hx.1.le hx.2.le)).trans
      (h.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le)))
  have : IsFiniteMeasure (volume.restrict innerTriangle) :=
    ⟨by simpa using QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top⟩
  have hC : Integrable (scOutCCoeff R) scOutCMeasure := by
    refine ((hi.div_const 2).comp_snd (volume.restrict innerTriangle)).congr ?_
    exact ae_of_all _ fun u => by unfold scOutCCoeff; ring
  refine ⟨hS, hC, ?_⟩
  change (∫ u, scOutSCoeff R u ∂scOutSMeasure) =
      (3 * (∫ x in (0 : ℝ)..1, x * deriv (fun s => s * R s) (shellArg 1 x)) -
        ∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 at eS
  rw [← shell3_eq_dressed_deriv ha (ha.trans_le hab) hT] at eS
  rw [eS, integral_prod _ hC]
  have eC : (∫ u in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCCoeff R (u, x)) =
      (∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 := by
    simp only [scOutCCoeff, div_mul_eq_mul_div, integral_div]
    rw [integral_corner_const_triangle, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    ring
  change _ + (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCCoeff R (y, x)) = _
  rw [eC]
  ring

private theorem scOut_coeff_pole {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    let R := scOutPole T
    Integrable (scOutSCoeff R) scOutSMeasure ∧ Integrable (scOutCCoeff R) scOutCMeasure ∧
    (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) =
      3 * selfVm (√T) / 4 := by
  intro R
  let Q := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
  have hSdom {R₁ : ℝ → ℝ}
      (h : ∀ s > 0, |R₁ s| ≤ 2 / (s + T) ∧ s * |deriv R₁ s| ≤ 4 / (s + T))
      {u : ℝ × ℝ} (hu : u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1) :
      ‖scOutSCoeff R₁ u‖ ≤ 10 / T := by
    have hs := scOut_shell_pos hu.2
    obtain ⟨h₁, h₂⟩ := h _ hs
    rw [Real.norm_eq_abs]
    exact (scOut_self_slice_bound hT hu.1 hu.2 le_rfl h₁ h₂).trans
      ((div_le_div_of_nonneg_right (by linarith only [pow_le_one₀ hu.2.1.le hu.2.2.le (n := 2)])
        (add_pos hs hT).le).trans (div_le_div_of_nonneg_left (by norm_num) hT
        (le_add_of_nonneg_left hs.le)))
  have hCdom {R₁ : ℝ → ℝ} (h : ∀ s > 0, |R₁ s| ≤ 2 / (s + T))
      {u : (ℝ × ℝ) × ℝ} (hu : u.2 ∈ Ioo (0 : ℝ) 1) : ‖scOutCCoeff R₁ u‖ ≤ 1 / T := by
    have hs := scOut_shell_pos hu
    unfold scOutCCoeff
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u.2 ^ 2 / 2)]
    have b := h _ hs
    calc
      _ ≤ u.2 ^ 2 / 2 * (2 / (shellArg 1 u.2 + T)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = u.2 ^ 2 * (1 / (shellArg 1 u.2 + T)) := by ring
      _ ≤ 1 / (shellArg 1 u.2 + T) :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.1.le hu.2.le)
      _ ≤ _ := one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le)
  have hQ (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (s : ℝ) (hs : 0 < s) :
      |Q p s| ≤ 2 / (s + T) ∧ s * |deriv (Q p) s| ≤ 4 / (s + T) := by
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have h := line3_le_single one_pos ha hab hT hs.le
    have hd := mul_abs_deriv_line3_le one_pos ha hab hT hs
    simp only [one_pow, mul_one] at h hd
    change Q p s ≤ _ at h
    rw [abs_of_nonneg (show 0 ≤ Q p s from
      line3_nonneg ha (ha.trans_le hab) hT one_pos hs.le)]
    exact ⟨h.trans (div_le_div_of_nonneg_right (by norm_num) (add_pos hs hT).le),
      hd.trans (div_le_div_of_nonneg_right (by norm_num) (add_pos hs hT).le)⟩
  have hSM : ∀ᵐ u ∂scOutSMeasure, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    unfold scOutSMeasure scOutXMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hCM : ∀ᵐ u ∂scOutCMeasure, u.2 ∈ Ioo (0 : ℝ) 1 := by
    unfold scOutCMeasure scOutXMeasure
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_innerTriangle.prod measurableSet_Ioo)).mono fun _ h => h.2
  have iS : Integrable (fun _ : ℝ × ℝ => (10 / T : ℝ)) scOutSMeasure := by
    apply integrable_const
  have iC : Integrable (fun _ : (ℝ × ℝ) × ℝ => (1 / T : ℝ)) scOutCMeasure := by
    have : IsFiniteMeasure (volume.restrict innerTriangle) :=
      ⟨by simpa using QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top⟩
    exact integrable_const _
  have eR : Measurable R := by unfold R scOutPole; fun_prop
  have hmQ (p : ℝ × ℝ) : Measurable (Q p) :=
    (measurable_line3 1 (p.1 / m) (p.2 / m)).comp (measurable_const.prodMk measurable_id)
  have hS : Tendsto (fun p => ∫ u, scOutSCoeff (Q p) u ∂scOutSMeasure) scOutFilter
      (𝓝 (∫ u, scOutSCoeff R u ∂scOutSMeasure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun p => (scOut_coeff_meas _ (hmQ p)).1.aestronglyMeasurable) ?_ iS ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      exact hSM.mono fun _ hu => hSdom (hQ p hp) hu
    · filter_upwards [hSM] with u hu
      let s := shellArg 1 u.2
      have hs := scOut_shell_pos hu.2
      have h := tendsto_line3_regulators hm hT hs (s := fun _ => s) tendsto_const_nhds
      have hd := tendsto_deriv_line3_regulators hm hT hs (s := fun _ => s) tendsto_const_nhds
      have hD : deriv R s = -1 / (s + T) ^ 2 := (scOut_pole_hasDeriv hT hs).deriv
      change Tendsto _ _ (𝓝 (selfOuterPhotonSlice R u.1 u.2 s))
      unfold selfOuterPhotonSlice
      rw [hD]
      exact (h.const_mul _).add (hd.const_mul _)
  have hC : Tendsto (fun p => ∫ u, scOutCCoeff (Q p) u ∂scOutCMeasure) scOutFilter
      (𝓝 (∫ u, scOutCCoeff R u ∂scOutCMeasure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun p => (scOut_coeff_meas _ (hmQ p)).2.aestronglyMeasurable) ?_ iC ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      exact hCM.mono fun _ hu => hCdom (fun s hs => (hQ p hp s hs).1) hu
    · filter_upwards [hCM] with u hu
      exact (tendsto_line3_regulators hm hT (scOut_shell_pos hu)
        (s := fun _ => shellArg 1 u.2) tendsto_const_nhds).const_mul _
  refine ⟨iS.mono' (scOut_coeff_meas _ eR).1.aestronglyMeasurable
    (hSM.mono fun _ hu => hSdom (fun _ hs => scOut_pole_bounds hT hs) hu),
    iC.mono' (scOut_coeff_meas _ eR).2.aestronglyMeasurable
    (hCM.mono fun _ hu => hCdom (fun _ hs => (scOut_pole_bounds hT hs).1) hu), ?_⟩
  have hh := (tendsto_shell3_regulators hm hT).const_mul 3 |>.div_const 4
  rw [scOut_mass_moment hT] at hh
  refine tendsto_nhds_unique (hS.add hC) (hh.congr' ?_)
  filter_upwards [scOut_eventual_masses hm] with p hp
  exact (scOut_coeff_dressed hp.1 (hp.2.1.trans hp.2.2) hT).2.2.symm

private theorem scOut_Q_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (Y x : ℝ) {s : ℝ} (hs : 0 < s) :
    selfOuterPhotonSlice (scOutDelta m T p) Y x s =
      selfOuterPhotonSlice (line3 1 (p.1 / m) (p.2 / m) T) Y x s -
        selfOuterPhotonSlice (scOutPole T) Y x s := by
  unfold selfOuterPhotonSlice
  rw [scOut_delta_deriv_eq hm hT hp hq hs, (scOut_pole_hasDeriv hT hs).deriv]
  unfold scOutDelta
  ring

private theorem scOut_self_radial_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (l : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    selfDressedRadial (scOutDelta m T p) true (l ^ 2) Y x z =
      selfDressedRadial (line3 1 (p.1 / m) (p.2 / m) T) true (l ^ 2) Y x z -
        selfDressedRadial (scOutPole T) true (l ^ 2) Y x z := by
  let c := Y * (1 - Y)
  let A := ladderOuterShift l Y x
  let s := shellArg 1 x + A / (z + c)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hA : 0 < A := by
    unfold A ladderOuterShift
    positivity [hY.1, hx.1, sub_pos.mpr hY.2, sub_pos.mpr hx.2]
  have hs : 0 < s := add_pos (scOut_shell_pos hx) (div_pos hA (add_pos hz hc))
  simp only [scOut_self_radial_form _ l hY hx hz]
  rw [scOut_Q_sub hm hT hp hq Y x hs]
  ring

private theorem scOut_corner_radial_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (l : ℝ) {y3 y4 x r : ℝ}
    (h3 : 0 < y3) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) (hr : cornerLower y3 y4 x < r) :
    cornerDressedRadial (scOutDelta m T p) true (l ^ 2) y3 y4 x r =
      cornerDressedRadial (line3 1 (p.1 / m) (p.2 / m) T) true (l ^ 2) y3 y4 x r -
        cornerDressedRadial (scOutPole T) true (l ^ 2) y3 y4 x r := by
  obtain ⟨hr', -, hw⟩ := corner_radial_widths h3 hY hx hr
  let w := scOutCornerWidth y3 y4 x r
  let s := ((y3 + y4) ^ 2 + r * x + l ^ 2 * (1 - y3 - y4)) / w
  have hd : 0 < 1 - y3 - y4 := by linarith
  have hw' : 0 < w := hw
  have hs : 0 < s := by unfold s; positivity [hx.1]
  simp only [cornerDressedRadial_eq_coefficients _ true _ h3 hY hx hr, ite_true]
  have e := scOut_delta_deriv_eq hm hT hp hq hs
  have e' := (scOut_pole_hasDeriv hT hs).deriv
  unfold s w scOutCornerWidth at e e'
  rw [e, e']
  unfold scOutDelta
  ring

private theorem scOut_group_compare (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {T : ℝ} (hT : 4 ≤ T) :
    ∀ᶠ p : ℝ × ℝ in scOutFilter,
      let a := p.1 / P.m
      let b := p.2 / P.m
      let Δ := scOutDelta P.m T p
      let W := shell3 T (a ^ 2) (b ^ 2)
      outside3 P p.1 p.2 T - scMassCt a b * W =
        scOutReg T a b + 2 * ((∫ u, scOutSelf Δ a b u.1 u.2 ∂scOutSMeasure) +
          ∫ u, scOutCorner Δ a b u.1.1 u.1.2 u.2 ∂scOutCMeasure) +
          (3 * log b - scMassCt a b) * (W - selfVm (√T)) := by
  have ht : 0 < T := by linarith
  filter_upwards [eventually_xExact_mass_separation hm hT, scOut_eventual_masses hm,
    (scOut_self_delta hm ht).1, (scOut_corner_delta hm (by linarith)).1] with p hp hp' hS hC
  dsimp only
  let a := p.1 / P.m
  let b := p.2 / P.m
  let D := scOutDelta P.m T p
  let R := line3 1 a b T
  let B := scOutPole T
  have ha : 0 < a := hp'.1
  have hb : 1 ≤ b := hp'.2.2
  have hab : a ≤ b := hp'.2.1.trans hb
  have hp0 := hp.1
  have hpq := hp.2.1
  have hq0 := hp0.trans hpq
  have ha1 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le hp'.2.1
  have hpT : a ^ 2 ≠ T := by dsimp only [a]; linarith only [hp.2.2.1, ht]
  have hqT : b ^ 2 ≠ T := by dsimp only [b]; linarith only [hp.2.2.2, ht]
  obtain ⟨iSR, iCR, eR⟩ := scOut_coeff_dressed ha hab ht
  obtain ⟨iSB, iCB, eB⟩ := scOut_coeff_pole hm ht
  let JS := fun u : ℝ × ℝ => scOutSelf D a b u.1 u.2
  let JC := fun u : (ℝ × ℝ) × ℝ => scOutCorner D a b u.1.1 u.1.2 u.2
  let LS := fun u => 2 * log b * (scOutSCoeff R u - scOutSCoeff B u)
  let LC := fun u => 2 * log b * (scOutCCoeff R u - scOutCCoeff B u)
  have iS : Integrable (fun u => JS u + LS u) scOutSMeasure :=
    hS.add ((iSR.sub iSB).const_mul _)
  have iC : Integrable (fun u => JC u + LC u) scOutCMeasure :=
    hC.add ((iCR.sub iCB).const_mul _)
  have hTermS (Y x : ℝ) (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      scOutSelfRaw R a b Y x = scOutSelfRaw B a b Y x + (JS (Y, x) + LS (Y, x)) := by
    have iR := (integral_selfOuter_radial_eq ha hab ht hy hx).1
    have iB := (scOut_bare_self_slice ht ha (zero_lt_one.trans_le hb) hy hx).1
    have hr : scOutSelfRaw D a b Y x = scOutSelfRaw R a b Y x - scOutSelfRaw B a b Y x := by
      unfold scOutSelfRaw
      rw [← integral_sub iR iB]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [scOut_self_radial_sub hm ht hp0 hq0 a hy hx hz,
        scOut_self_radial_sub hm ht hp0 hq0 b hy hx hz]
      ring
    unfold JS LS scOutSelf scOutSCoeff
    rw [hr, scOut_Q_sub hm ht hp0 hq0 Y x (scOut_shell_pos hx)]
    ring
  obtain ⟨iBS, iBS'⟩ := scOut_bare_self_integrable ht ha ha1 hb
  have eS :
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw R a b Y x) =
        (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw B a b Y x) +
          ∫ u, JS u + LS u ∂scOutSMeasure := by
    rw [integral_prod _ iS, ← integral_add iBS' iS.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [iS.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with Y hi hy
    rw [← integral_add (iBS Y hy) hi]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hTermS Y x hy hx
  obtain ⟨iRC, iRC', e4⟩ := main3_corner_radial_integrable P he hm true true hp0 hpq ht hpT hqT
  let J := fun (y : ℝ × ℝ) x => scOutCornerRaw R a b y.1 y.2 x
  have iRC1 : ∀ᵐ y ∂volume.restrict innerTriangle, IntegrableOn (J y) (Ioo (0 : ℝ) 1) :=
    iRC.mono fun _ hy => hy.2
  have iRC2 : IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, J y x) innerTriangle := iRC'
  have hTermC : ∀ᵐ y ∂volume.restrict innerTriangle, ∀ᵐ x ∂scOutXMeasure,
      scOutCornerRaw B a b y.1 y.2 x = J y x - (JC (y, x) + LC (y, x)) := by
    filter_upwards [iRC, ae_restrict_mem measurableSet_innerTriangle] with y hi hy
    filter_upwards [hi.1, ae_restrict_mem measurableSet_Ioo] with x iR hx
    obtain ⟨h3, h4, hY⟩ := hy
    have iB := (scOut_corner_formula ht (R := B) (by unfold B scOutPole; fun_prop)
      (fun _ hs => scOut_pole_bounds ht hs) (fun u hu => by
        unfold B scOutPole
        fun_prop (disch := positivity)) ha hp'.2.1 hb h3 h4 hY hx).1
    have hr : scOutCornerRaw D a b y.1 y.2 x =
        scOutCornerRaw R a b y.1 y.2 x - scOutCornerRaw B a b y.1 y.2 x := by
      unfold scOutCornerRaw
      rw [← integral_sub iR iB]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [scOut_corner_radial_sub hm ht hp0 hq0 a h3 hY hx hr,
        scOut_corner_radial_sub hm ht hp0 hq0 b h3 hY hx hr]
      ring
    unfold JC LC scOutCorner scOutCCoeff J
    rw [hr]
    unfold D scOutDelta
    ring
  have hCint : (fun y => ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x) =ᵐ[
      volume.restrict innerTriangle] fun y =>
        (∫ x in Ioo (0 : ℝ) 1, J y x) - ∫ x in Ioo (0 : ℝ) 1, JC (y, x) + LC (y, x) := by
    filter_upwards [hTermC, iRC1, iC.prod_right_ae] with y he hi hc
    rw [← integral_sub hi hc]
    exact integral_congr_ae he
  have eC :
      (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw R a b y.1 y.2 x) =
        (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x) +
          ∫ u, JC u + LC u ∂scOutCMeasure := by
    rw [integral_congr_ae hCint, integral_sub iRC2 iC.integral_prod_left, integral_prod _ iC]
    ring
  have iBC : IntegrableOn (fun y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1,
      scOutCornerRaw B a b y.1 y.2 x) innerTriangle :=
    (iRC2.sub iC.integral_prod_left).congr hCint.symm
  have e6 := main3_self_eq_integral_selfDressedRadial P he hm true true hp0 hpq ht hpT hqT
  have e10 := main3_self_eq_integral_selfDressedRadial P he hm false true hp0 hpq ht hpT hqT
  have e9 := main3_corner_eq_integral_cornerDressedRadial P he hm false true hp0 hpq ht hpT hqT
  change kerNorm P (main3 P 6 p.1 p.2 T) = _ at e6
  change kerNorm P (main3 P 10 p.1 p.2 T) = _ at e10
  change kerNorm P (main3 P 4 p.1 p.2 T) = _ at e4
  change kerNorm P (main3 P 9 p.1 p.2 T) = _ at e9
  have e : outside3 P p.1 p.2 T =
      2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw R a b Y x) +
      2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw R a b y.1 y.2 x) := by
    have er (z w : ℂ) : kerNorm P (z + w) = kerNorm P z + kerNorm P w := by
      simp only [kerNorm, mul_add, Complex.add_re]
    rw [outside3, er, er, er, e4, e6, e9, e10]
    dsimp only [scOutSelfRaw, scOutCornerRaw, R, a, b]
    ring
  rw [e, eS, eC, scOutReg, ← scOut_bare_self_stage ht ha ha1 hb, ← scOut_bare_corner_stage ht iBC]
  have iJS : Integrable JS scOutSMeasure := hS
  have iJC : Integrable JC scOutCMeasure := hC
  have iLS : Integrable LS scOutSMeasure := (iSR.sub iSB).const_mul _
  have iLC : Integrable LC scOutCMeasure := (iCR.sub iCB).const_mul _
  have eLS : (∫ u, LS u ∂scOutSMeasure) =
      2 * log b * ((∫ u, scOutSCoeff R u ∂scOutSMeasure) -
        ∫ u, scOutSCoeff B u ∂scOutSMeasure) := by
    unfold LS
    rw [integral_const_mul, integral_sub iSR iSB]
  have eLC : (∫ u, LC u ∂scOutCMeasure) =
      2 * log b * ((∫ u, scOutCCoeff R u ∂scOutCMeasure) -
        ∫ u, scOutCCoeff B u ∂scOutCMeasure) := by
    unfold LC
    rw [integral_const_mul, integral_sub iCR iCB]
  rw [integral_add iJS iLS, integral_add iJC iLC, eLS, eLC]
  let W := shell3 T (a ^ 2) (b ^ 2)
  change _ - scMassCt a b * W =
    _ + 2 * ((∫ u, JS u ∂scOutSMeasure) + ∫ u, JC u ∂scOutCMeasure) +
      (3 * log b - scMassCt a b) * (W - selfVm (√T))
  change (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) = _ at eR
  change (∫ u, scOutSCoeff B u ∂scOutSMeasure) + (∫ u, scOutCCoeff B u ∂scOutCMeasure) = _ at eB
  have hh : 3 * log b * (W - selfVm (√T)) = 4 * log b *
      (((∫ u, scOutSCoeff R u ∂scOutSMeasure) + ∫ u, scOutCCoeff R u ∂scOutCMeasure) -
       ((∫ u, scOutSCoeff B u ∂scOutSMeasure) + ∫ u, scOutCCoeff B u ∂scOutCMeasure)) := by
    rw [eR, eB]
    unfold W
    ring
  change _ = ((2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw B a b Y x) -
    scMassCt a b * selfVm (√T)) +
    2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x)) + _ + _
  linear_combination -hh

/-- At fixed spectral mass the outer placements and mass subtraction have the Stage K limit. -/
theorem tendsto_outside3_ct (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => outside3 P₀ p.1 p.2 T -
        scMassCt (p.1 / P₀.m) (p.2 / P₀.m) * shell3 T ((p.1 / P₀.m) ^ 2) ((p.2 / P₀.m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (scOutS T + scOutC T)) := by
  have ht : 0 < T := by linarith
  obtain ⟨ha, hb⟩ := scOut_mass_filters hm
  have hR := (tendsto_scOutReg ht).comp (ha.prodMk hb)
  have hS := (scOut_self_delta hm ht).2
  have hC := (scOut_corner_delta hm (by linarith : 1 ≤ T)).2
  have hW := tendsto_shell3_regulators hm ht
  rw [scOut_mass_moment ht] at hW
  have hW' := hW.sub (tendsto_const_nhds (x := selfVm (√T)))
  have h := (hR.add ((hS.add hC).const_mul 2)).add
    ((tendsto_scMassCt_sub_log hm).neg.mul hW')
  simp only [add_zero, mul_zero, sub_self] at h
  refine h.congr' ?_
  filter_upwards [scOut_group_compare P₀ he hm hT] with p hp
  rw [hp]
  dsimp only [Function.comp_apply, Pi.neg_apply, Function.uncurry, scOutSMeasure,
    scOutCMeasure, scOutXMeasure]
  ring

end
end QED.ChainPilot.Cubic
end
