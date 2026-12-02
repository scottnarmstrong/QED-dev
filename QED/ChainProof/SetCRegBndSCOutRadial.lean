/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSelfOuter
public import QED.ChainProof.SetCRegBndCornerRadial
import QED.ChainProof.SetCRegBndSCOutMasters
import QED.ChainProof.SetCRegBndCornerInner
import QED.ChainProof.SetCRegBndLadderLimIn
import QED.ChainProof.SetCRegBndDeriv
import QED.TwoLoop.UnitSCCornerMain
import QED.TwoLoop.UnitSCGraphCpMain
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Centered outer self-energy and corner radial integrals

The subtraction removes the leading heavy-mass logarithm before taking the
difference between the dressed propagator and the single spectral pole.
Integrable majorants control the residual radial integrals at the lower cuts.
-/

public section

open Real Set Filter Topology MeasureTheory
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainProof.SetCK
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitXClose (integral_triangle_eq_yxi)
open QED.TwoLoop.UnitXGraph (innerTriangle measurableSet_innerTriangle)

namespace QED.ChainProof.SetCRegDisp

private theorem scOut_deficit_integrable {Q : ℝ → ℝ} (hQ : Measurable Q)
    {s b : ℝ} (hb : 0 ≤ b) (hd : ∀ v ∈ Icc s (s + b), ContDiffAt ℝ 1 Q v) :
    IntervalIntegrable (fun u => (Q s - Q (s + u)) / u) volume 0 b := by
  have hc : ContinuousOn (deriv Q) (Icc s (s + b)) := fun v hv =>
    ((hd v hv).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2
  refine Measure.integrableOn_of_bounded (M := C) (by simp)
    (show Measurable (fun u => (Q s - Q (s + u)) / u) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1, abs_sub_comm]
  have H := (convex_Icc s (s + b)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hd v hv).differentiableAt (by norm_num)) hbound
    (left_mem_Icc.2 (le_add_of_nonneg_right hb))
    (show s + u ∈ Icc s (s + b) from
      ⟨le_add_of_nonneg_right hu.1.le, add_le_add_right hu.2.le _⟩)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hu.1] using H
@[expose] noncomputable def scOutLead (Q : ℝ → ℝ) (s A B : ℝ) (z : ℝ) : ℝ :=
  (Q (s + A / z) - Q (s + B / z)) / z
private theorem scOut_lead_near_bound {Q : ℝ → ℝ} {T K s A B D z : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hs : 0 < s) (hD : 0 < D) (hDA : D ≤ A) (hAB : A ≤ B)
    (hz : 0 < z) (hQ : ∀ u ≥ s, |Q u| ≤ K / (u + T)) :
    ‖scOutLead Q s A B z‖ ≤ 2 * K / D := by
  have hb (a : ℝ) (ha : D ≤ a) : |Q (s + a / z)| / z ≤ K / D := by
    have hc : a / z ≤ s + a / z + T := by linarith
    have hp : 0 < a / z := div_pos (hD.trans_le ha) hz
    refine (div_le_div_of_nonneg_right (hQ _ (le_add_of_nonneg_right hp.le)) hz.le).trans ?_
    have he : K / (a / z) / z = K / a := by rw [div_div, div_mul_cancel₀ _ hz.ne']
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hK hp hc) hz.le).trans ?_
    rw [he]
    exact div_le_div_of_nonneg_left hK hD ha
  rw [Real.norm_eq_abs, scOutLead, abs_div, abs_of_pos hz]
  calc
    _ ≤ (|Q (s + A / z)| + |Q (s + B / z)|) / z :=
      div_le_div_of_nonneg_right (abs_sub ..) hz.le
    _ = _ + _ := add_div ..
    _ ≤ K / D + K / D := add_le_add (hb A hDA) (hb B (hDA.trans hAB))
    _ = _ := by ring
private theorem scOut_lead_formula {Q : ℝ → ℝ} {T K s A B c L D : ℝ}
    (hM : Measurable Q) (hQ : ∀ u ≥ s, |Q u| ≤ K / (u + T))
    (hDiff : ∀ u ≥ s, ContDiffAt ℝ 1 Q u) (hT : 0 < T) (hK : 0 ≤ K) (hs : 0 < s)
    (hD : 0 < D) (hDA : D ≤ A) (hAB : A ≤ B) (hc : 0 ≤ c) (hcL : c ≤ L) (hL : 0 < L) :
    IntegrableOn (scOutLead Q s A B) (Ioi c) ∧
    (∫ z in Ioi c, scOutLead Q s A B z) =
      Q s * log (B / A) + (∫ z in Ioc c L, scOutLead Q s A B z) -
        ∫ u in A / L..B / L, Q (s + u) / u := by
  let J := scOutLead Q s A B
  have hA := hD.trans_le hDA
  have hA' := div_pos hA hL
  have hAB' := div_le_div_of_nonneg_right hAB hL.le
  have hB := hA'.trans_le hAB'
  obtain ⟨hi, he⟩ := integral_ladderOuterLeading_eq hL hA hAB
    (scOut_deficit_integrable hM hB.le (fun _ hu => hDiff _ hu.1))
  change (∫ z in Ioi (0 : ℝ), J (z + L)) = _ at he
  have hi' : IntegrableOn J (Ioi L) := (integrableOn_Ioi_shift_iff J L).2 hi
  have hj : IntegrableOn J (Ioc c L) := by
    refine Measure.integrableOn_of_bounded (M := 2 * K / D) (by simp)
      (show Measurable J by unfold J scOutLead; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact scOut_lead_near_bound hT hK hs hD hDA hAB (hc.trans_lt hz.1) hQ
  have hd : Disjoint (Ioc c L) (Ioi L) := Set.disjoint_left.2 fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi hcL]
  refine ⟨hj.union hi', ?_⟩
  rw [setIntegral_union hd measurableSet_Ioi hj hi', integral_Ioi_shift J L, he]
  have hu : ∀ u ∈ uIcc (A / L) (B / L), u ≠ 0 := by
    rw [uIcc_of_le hAB']
    exact fun u hu => (hA'.trans_le hu.1).ne'
  have h1 : ContinuousOn (fun u : ℝ => Q s * (1 / u)) (uIcc (A / L) (B / L)) :=
    (continuousOn_const.div continuousOn_id hu).const_mul _
  have h2 : ContinuousOn (fun u : ℝ => Q (s + u) / u) (uIcc (A / L) (B / L)) := by
    refine ContinuousOn.div (fun u hu => ?_) continuousOn_id (fun _ hu' => hu _ hu')
    have hup : A / L ≤ u := (uIcc_of_le hAB' ▸ hu).1
    exact ((hDiff (s + u) (le_add_of_nonneg_right (hA'.trans_le hup).le)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have ex (u : ℝ) : (Q s - Q (s + u)) / u = Q s * (1 / u) - Q (s + u) / u := by ring
  simp_rw [ex]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable) (h2.intervalIntegrable),
    intervalIntegral.integral_const_mul, integral_one_div_of_pos hA' hB]
  have e : B / L / (A / L) = B / A := by field_simp [hL.ne', hA.ne']
  rw [e]
  ring
private theorem scOut_lead_tail_bound {Q : ℝ → ℝ} {T K s A B L D : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hs : 0 < s) (hL : 0 < L) (hD : 0 < D)
    (hDA : D ≤ A) (hAB : A ≤ B) (hQ : ∀ u ≥ s, |Q u| ≤ K / (u + T)) :
    |∫ u in A / L..B / L, Q (s + u) / u| ≤ K / √T * √(L / D) := by
  have hd := div_pos hD hL
  have hda := div_le_div_of_nonneg_right hDA hL.le
  have hab := div_le_div_of_nonneg_right hAB hL.le
  let F := fun u : ℝ => K / (2 * √T) * (1 / (u * √u))
  have hFi : IntegrableOn F (Ioi (D / L)) :=
    (corner_inv_cube_integral hd).1.const_mul (K / (2 * √T))
  have hsub : Ioc (A / L) (B / L) ⊆ Ioi (D / L) := fun _ h => hda.trans_lt h.1
  rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hFi.mono_set hsub) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hp := hd.trans (hsub hu)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    have hG := one_div_add_le_inv_geometric hp hT
    have h : K / (s + u + T) ≤ K * (1 / (2 * √u * √T)) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (add_pos hp hT)
        (by linarith)).trans hG) hK
    refine (div_le_div_of_nonneg_right ((hQ _ (le_add_of_nonneg_right hp.le)).trans h)
      hp.le).trans_eq ?_
    unfold F
    ring
  · have hn : 0 ≤ᵐ[volume.restrict (Ioi (D / L))] F := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have := hd.trans hu
      unfold F
      positivity
    refine (setIntegral_mono_set hFi hn (.of_forall hsub)).trans_eq ?_
    unfold F
    rw [integral_const_mul, (corner_inv_cube_integral hd).2, sqrt_div hD.le, sqrt_div hL.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
abbrev scOutFilter : Filter (ℝ × ℝ) := 𝓝[>] 0 ×ˢ atTop
private theorem scOut_lead_remainder_limits {Q : (ℝ × ℝ) → ℝ → ℝ} {A B : ℝ × ℝ → ℝ}
    {T s c L D K : ℝ} (hT : 0 < T) (hs : 0 < s) (hc : 0 ≤ c) (_hcL : c ≤ L) (hL : 0 < L)
    (hD : 0 < D) (hK : 0 ≤ K) (hMeas : ∀ p, Measurable (Q p))
    (hQ : ∀ᶠ p in scOutFilter, ∀ u ≥ s, |Q p u| ≤ K / (u + T))
    (hAB : ∀ᶠ p in scOutFilter, D ≤ A p ∧ A p ≤ B p)
    (hAfin : Tendsto A scOutFilter (𝓝 D)) (hBinf : Tendsto B scOutFilter atTop)
    (hQfin : ∀ {g v}, 0 < v → Tendsto g scOutFilter (𝓝 v) →
      Tendsto (fun p => Q p (g p)) scOutFilter (𝓝 0))
    (hQinf : ∀ {g}, Tendsto g scOutFilter atTop →
      Tendsto (fun p => Q p (g p)) scOutFilter (𝓝 0)) :
    (Tendsto (fun p => ∫ z in Ioc c L, scOutLead (Q p) s (A p) (B p) z)
      scOutFilter (𝓝 0)) ∧
    (Tendsto (fun p => ∫ u in A p / L..B p / L, Q p (s + u) / u) scOutFilter (𝓝 0)) := by
  constructor
  · have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := scOutFilter) (F := fun p => scOutLead (Q p) s (A p) (B p)) (f := fun _ => (0 : ℝ))
      (μ := volume.restrict (Ioc c L)) (fun _ => 2 * K / D) (Eventually.of_forall fun p => by
        have := hMeas p
        have h : Measurable (scOutLead (Q p) s (A p) (B p)) := by
          unfold scOutLead
          fun_prop
        exact h.aestronglyMeasurable)
      (by
        filter_upwards [hQ, hAB] with p hp hab
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact scOut_lead_near_bound hT hK hs hD hab.1 hab.2 (hc.trans_lt hu.1) hp)
      (integrableOn_const (by simp)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu₀ := hc.trans_lt hu.1
        have h₁ := hQfin (add_pos hs (div_pos hD hu₀)) ((hAfin.div_const u).const_add s)
        have h₂ := hQinf (tendsto_atTop_add_const_left _ s
          ((tendsto_div_const_atTop_of_pos hu₀).2 hBinf))
        simpa only [scOutLead, sub_self, zero_div] using (h₁.sub h₂).div_const u)
    simpa only [integral_zero] using h
  · let f := fun p : ℝ × ℝ =>
      (Ioc (A p / L) (B p / L)).indicator (fun u => Q p (s + u) / u)
    have hI : IntegrableOn (fun u : ℝ => K / (2 * √T) * (1 / (u * √u))) (Ioi (D / L)) :=
      (corner_inv_cube_integral (div_pos hD hL)).1.const_mul _
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := scOutFilter) (F := f) (f := fun _ => (0 : ℝ)) (μ := volume.restrict (Ioi (D / L)))
      _ (.of_forall fun p => by
        have hM := hMeas p
        exact ((show Measurable (fun u => Q p (s + u) / u) by fun_prop).indicator
          measurableSet_Ioc).aestronglyMeasurable) ?_ hI ?_
    · simp only [integral_zero] at h
      refine h.congr' ?_
      filter_upwards [hAB] with p hp
      dsimp only [f]
      rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hp.2 hL.le),
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr]
      exact fun _ hu => (div_le_div_of_nonneg_right hp.1 hL.le).trans_lt hu.1
    · filter_upwards [hQ] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ := (div_pos hD hL).trans hu
      by_cases hmem : u ∈ Ioc (A p / L) (B p / L)
      · dsimp only [f]
        rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_div, abs_of_pos hu₀]
        have h := mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (add_pos hu₀ hT)
          (by linarith : u + T ≤ s + u + T)).trans
            (one_div_add_le_inv_geometric hu₀ hT)) hK
        have h' := (hp (s + u) (le_add_of_nonneg_right hu₀.le)).trans (by
          simpa only [mul_one_div] using h)
        exact (div_le_div_of_nonneg_right h' hu₀.le).trans_eq (by ring)
      · dsimp only [f]
        rw [indicator_of_notMem hmem, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ := (div_pos hD hL).trans hu
      have h := (hQfin (add_pos hs hu₀) tendsto_const_nhds).div_const u
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [(hAfin.div_const L) (Iio_mem_nhds hu),
        ((tendsto_div_const_atTop_of_pos hL).2 hBinf) (Ici_mem_atTop u)] with p hp hq
      exact (indicator_of_mem (show u ∈ Ioc (A p / L) (B p / L) from ⟨hp, hq⟩) _).symm
@[expose] noncomputable def scOutPole (T u : ℝ) : ℝ := 1 / (u + T)
theorem scOut_pole_hasDeriv {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    HasDerivAt (scOutPole T) (-1 / (u + T) ^ 2) u := by
  convert (((hasDerivAt_id u).add_const T).inv (add_pos hu hT).ne') using 1
  · ext v
    simp [scOutPole, one_div]
  · simp [one_div, neg_div]
@[expose] noncomputable def scOutDelta (m T : ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  vpPhotonT 1 (p.1 / m) (p.2 / m) T u - scOutPole T u
private theorem scOut_delta_meas (m T : ℝ) (p : ℝ × ℝ) : Measurable (scOutDelta m T p) := by
  have hm : Measurable (vpPhotonT 1 (p.1 / m) (p.2 / m) T) :=
    (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
    (measurable_const.prodMk measurable_id)
  unfold scOutDelta scOutPole
  fun_prop
theorem scOut_delta_deriv_eq {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 < p.1) (hb : 0 < p.2) {u : ℝ} (hu : 0 < u) :
    deriv (scOutDelta m T p) u =
      deriv (vpPhotonT 1 (p.1 / m) (p.2 / m) T) u - (-1 / (u + T) ^ 2) := by
  have h := hasDerivAt_vpPhotonT one_pos (div_pos ha hm) (div_pos hb hm) hT hu
  exact ((h.congr_deriv h.deriv.symm).sub (scOut_pole_hasDeriv hT hu)).deriv
private theorem scOut_delta_bounds {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (hp : 0 < p.1 ∧ p.1 ≤ p.2) {u : ℝ} (hu : 0 < u) :
    |scOutDelta m T p u| ≤ 2 / (u + T) ∧
      u * |deriv (scOutDelta m T p) u| ≤ 4 / (u + T) := by
  have ha := div_pos hp.1 hm
  have hab := div_le_div_of_nonneg_right hp.2 hm.le
  have h := vpPhotonT_le_single one_pos ha hab hT hu.le
  have hd := mul_abs_deriv_vpPhotonT_le one_pos ha hab hT hu
  simp only [one_pow, mul_one] at h hd
  rw [scOut_delta_deriv_eq hm hT hp.1 (hp.1.trans_le hp.2) hu]
  have hsum := add_pos hu hT
  constructor
  · unfold scOutDelta scOutPole
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hu.le),
      abs_of_nonneg (one_div_nonneg.mpr hsum.le)]
    linarith only [h, show 2 / (u + T) = 1 / (u + T) + 1 / (u + T) by ring]
  · have hb : u * |-1 / (u + T) ^ 2| ≤ 1 / (u + T) := by
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _), mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hsum) hsum]
      nlinarith only [mul_nonneg hT.le hsum.le]
    exact (mul_le_mul_of_nonneg_left (abs_sub ..) hu.le).trans (by
      rw [mul_add]
      linarith only [hd, hb, show 4 / (u + T) = 3 / (u + T) + 1 / (u + T) by ring])
private theorem scOut_delta_finite {m T u : ℝ} (hm : 0 < m) (hT : 0 < T) (hu : 0 < u)
    {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter (𝓝 u)) :
    Tendsto (fun p => scOutDelta m T p (g p)) scOutFilter (𝓝 0) ∧
      Tendsto (fun p => deriv (scOutDelta m T p) (g p)) scOutFilter (𝓝 0) := by
  have h := (tendsto_vpPhotonT_regulators hm hT hu hg).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div (hg.add_const T) (add_pos hu hT).ne')
  have hd := (tendsto_deriv_vpPhotonT_regulators hm hT hu hg).sub
    ((tendsto_const_nhds (x := (-1 : ℝ))).div ((hg.add_const T).pow 2)
      (pow_ne_zero _ (add_pos hu hT).ne'))
  rw [sub_self] at h hd
  refine ⟨h, hd.congr' ?_⟩
  filter_upwards [eventually_regRange one_pos 1, hg (Ioi_mem_nhds hu)] with p hp hgp
  exact (scOut_delta_deriv_eq hm hT hp.1 (one_pos.trans hp.2.2) hgp).symm
private theorem scOut_delta_escape {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter atTop) :
    Tendsto (fun p => scOutDelta m T p (g p)) scOutFilter (𝓝 0) ∧
      Tendsto (fun p => deriv (scOutDelta m T p) (g p)) scOutFilter (𝓝 0) := by
  have h := tendsto_atTop_add_const_right _ T hg
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h
  have h₁ := (tendsto_const_div_sq (-1)).comp h
  obtain ⟨hp, hd⟩ := tendsto_vpPhotonT_and_deriv_atTop hm hT hg
  have e := hp.sub h₀
  have ed := hd.sub h₁
  rw [sub_self] at e ed
  refine ⟨e, ed.congr' ?_⟩
  filter_upwards [eventually_regRange one_pos 1, hg (Ioi_mem_atTop (0 : ℝ))] with p hp hgp
  exact (scOut_delta_deriv_eq hm hT hp.1 (one_pos.trans hp.2.2) hgp).symm
private theorem scOut_delta_contDiff {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 < p.1) (hb : 0 < p.2) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 1 (scOutDelta m T p) s ∧ ContDiffAt ℝ 1 (deriv (scOutDelta m T p)) s := by
  let a := p.1 / m
  let b := p.2 / m
  let R := vpPhotonT 1 a b T
  have ha' : 0 < a := div_pos ha hm
  have hb' : 0 < b := div_pos hb hm
  let D := fun v : ℝ => R v *
    (2 * (a ^ 2 / (v + a ^ 2)) - 2 * (v / (v + b ^ 2)) - v / (v + T)) / v -
      (-1 / (v + T) ^ 2)
  have hR : ContDiffAt ℝ 1 R s := by
    unfold R vpPhotonT QED.TwoLoop.UnitVPLink.photonD
    fun_prop (disch := positivity)
  have hP : ContDiffAt ℝ 1 (scOutPole T) s := by
    unfold scOutPole
    fun_prop (disch := positivity)
  have hD : ContDiffAt ℝ 1 D s := by
    unfold D
    fun_prop (disch := positivity)
  have hEq : deriv (scOutDelta m T p) =ᶠ[nhds s] D := by
    filter_upwards [Ioi_mem_nhds hs] with v hv
    rw [scOut_delta_deriv_eq hm hT ha hb hv]
    simp only [D, R, a, b]
    congr 1
    simpa only [one_pow, mul_one] using (hasDerivAt_vpPhotonT one_pos ha' hb' hT hv).deriv
  exact ⟨hR.sub hP, hD.congr_of_eventuallyEq hEq⟩
theorem scOut_pole_bounds {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    |scOutPole T u| ≤ 2 / (u + T) ∧ u * |deriv (scOutPole T) u| ≤ 4 / (u + T) := by
  have hsum := add_pos hu hT
  rw [(scOut_pole_hasDeriv hT hu).deriv]
  unfold scOutPole
  rw [abs_of_nonneg (one_div_nonneg.mpr hsum.le), abs_div, abs_neg, abs_one,
    abs_of_nonneg (sq_nonneg _)]
  constructor
  · exact div_le_div_of_nonneg_right (by norm_num) hsum.le
  · rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hsum) hsum]
    nlinarith only [mul_nonneg hsum.le (show 0 ≤ 3 * u + 4 * T by positivity)]
theorem scOut_self_slice_bound {R : ℝ → ℝ} {T Y x u : ℝ}
    (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hs : shellArg 1 x ≤ u)
    (hR : |R u| ≤ 2 / (u + T)) (hD : u * |deriv R u| ≤ 4 / (u + T)) :
    |selfOuterPhotonSlice R Y x u| ≤ 10 * x ^ 2 / (u + T) := by
  let d := 1 - Y
  let e := 1 - x
  let s := shellArg 1 x
  have hd : 0 < d := sub_pos.mpr hY.2
  have he : 0 < e := sub_pos.mpr hx.2
  have he₁ : e ≤ 1 := sub_le_self _ hx.1.le
  have hed : e * d ≤ d := mul_le_of_le_one_left hd.le he₁
  have hed₁ : e * d ≤ 1 := hed.trans (sub_le_self _ hY.1.le)
  have hx₀ := hx.1.le
  have hY₀ := hY.1.le
  have es : s = x ^ 2 / e := by simp [s, e, shellArg, QED.TwoLoop.UnitVPLink.photonVar]
  have hs₀ := es.symm ▸ div_pos (sq_pos_of_pos hx.1) he
  let A := x ^ 2 * (3 * Y + 2 * (e * d)) / 2
  let B := x ^ 4 * (2 + e * d) / (4 * e)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hA : A ≤ 3 / 2 * x ^ 2 := by
    have H : 3 * Y + 2 * (e * d) ≤ 3 := by dsimp only [d] at hed; linarith only [hed, hY.2]
    have := mul_le_mul_of_nonneg_left H (sq_nonneg x)
    dsimp only [A]
    nlinarith only [this]
  have hB : B ≤ (3 / 4 * x ^ 2) * s := by
    rw [es]
    dsimp only [B]
    apply (div_le_iff₀ (by positivity : 0 < 4 * e)).2
    have h := mul_le_mul_of_nonneg_left (show 2 + e * d ≤ 3 by linarith only [hed₁])
      (pow_nonneg hx₀ 4)
    convert h using 1
    field_simp [he.ne']
  change |A * R u + B * deriv R u| ≤ _
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA₀, abs_of_nonneg hB₀]
  have hp := hs₀.trans_le hs
  calc
    _ ≤ (3 / 2 * x ^ 2) * (2 / (u + T)) + (3 / 4 * x ^ 2) * (4 / (u + T)) := by
      refine add_le_add (mul_le_mul hA hR (abs_nonneg _) (by positivity)) ?_
      calc
        _ ≤ ((3 / 4 * x ^ 2) * s) * |deriv R u| :=
          mul_le_mul_of_nonneg_right hB (abs_nonneg _)
        _ = (3 / 4 * x ^ 2) * (s * |deriv R u|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hD) (by positivity)
    _ = (6 * x ^ 2) / (u + T) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) (add_pos hp hT).le
theorem scOut_mass_filters {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => p.1 / m) scOutFilter (𝓝[>] 0) ∧
      Tendsto (fun p : ℝ × ℝ => p.2 / m) scOutFilter atTop := by
  constructor
  · have h : Tendsto (fun p : ℝ × ℝ => p.1) scOutFilter (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using h.div_const m, ?_⟩
    filter_upwards [eventually_regRange one_pos 1] with p hp using div_pos hp.1 hm
  · exact (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
theorem scOut_eventual_masses {m : ℝ} (hm : 0 < m) :
    ∀ᶠ p : ℝ × ℝ in scOutFilter, 0 < p.1 / m ∧ p.1 / m ≤ 1 ∧ 1 ≤ p.2 / m := by
  obtain ⟨ha, hb⟩ := scOut_mass_filters hm
  filter_upwards [ha (Ioo_mem_nhdsGT zero_lt_one), hb (Ici_mem_atTop 1)] with p hp hq
  exact ⟨hp.1, hp.2.le, hq⟩
private theorem scOut_affine_limits {m D E : ℝ} (hm : 0 < m) (hD : 0 < D) (hE : 0 < E) :
    let A := fun p : ℝ × ℝ => D + E * (p.1 / m) ^ 2
    let B := fun p : ℝ × ℝ => D + E * (p.2 / m) ^ 2
    Tendsto A scOutFilter (𝓝 D) ∧ Tendsto B scOutFilter atTop ∧
      Tendsto (fun p => log (B p / A p) - 2 * log (p.2 / m)) scOutFilter
        (𝓝 (log (E / D))) := by
  intro A B
  obtain ⟨ha, hb⟩ := scOut_mass_filters hm
  have ha₁ := (((ha.mono_right nhdsWithin_le_nhds).pow 2).const_mul E).const_add D
  simp only [zero_pow two_ne_zero, mul_zero, add_zero] at ha₁
  have hb₁ := (tendsto_pow_atTop two_ne_zero).comp hb
  have hb₂ := tendsto_atTop_add_const_left _ D (hb₁.const_mul_atTop hE)
  refine ⟨ha₁, hb₂, ?_⟩
  have h := (((tendsto_const_nhds (x := D)).div_atTop hb₁).add_const E).div ha₁ hD.ne'
  rw [zero_add] at h
  have h' := (continuousAt_log (div_pos hE hD).ne').tendsto.comp h
  refine h'.congr' ?_
  filter_upwards [scOut_eventual_masses hm] with p hp
  let b := p.2 / m
  have hb' : 0 < b := zero_lt_one.trans_le hp.2.2
  have ha' (r : ℝ) : 0 < D + E * r ^ 2 := by positivity
  change log ((D / b ^ 2 + E) / A p) = log (B p / A p) - 2 * log b
  rw [show (D / b ^ 2 + E) / A p = (B p / A p) / b ^ 2 by
    unfold B
    change (D / b ^ 2 + E) / A p = ((D + E * b ^ 2) / A p) / b ^ 2
    rw [div_div]
    field_simp [hb'.ne']]
  rw [log_div (div_pos (ha' b) (ha' _)).ne' (sq_pos_of_pos hb').ne', log_pow]
  norm_num [B, A, b]
private theorem scOut_affine_log_bound {a b D E : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hD : 0 < D) (hE : 0 < E) :
    |log ((D + E * b ^ 2) / (D + E * a ^ 2)) - 2 * log b| ≤
      log (1 + D / E) + log (1 + E / D) := by
  have hb' := zero_lt_one.trans_le hb
  have hA : 0 < D + E * a ^ 2 := by positivity
  have hB : 0 < D + E * b ^ 2 := by positivity
  have hda : D ≤ D + E * a ^ 2 := le_add_of_nonneg_right (by positivity)
  have hD' : D / b ^ 2 ≤ D :=
    (div_le_iff₀ (sq_pos_of_pos hb')).2
      (le_mul_of_one_le_right hD.le (one_le_pow₀ hb))
  have hA' : D + E * a ^ 2 ≤ D + E :=
    add_le_add_right (mul_le_of_le_one_right hE.le (pow_le_one₀ ha ha₁)) _
  have hx : 0 < (D / b ^ 2 + E) / (D + E * a ^ 2) := by positivity
  have e : log ((D + E * b ^ 2) / (D + E * a ^ 2)) - 2 * log b =
      log ((D / b ^ 2 + E) / (D + E * a ^ 2)) := by
    rw [show (D / b ^ 2 + E) / (D + E * a ^ 2) =
      ((D + E * b ^ 2) / (D + E * a ^ 2)) / b ^ 2 by
        field_simp [hb'.ne', hA.ne'],
      log_div (div_pos hB hA).ne' (sq_pos_of_pos hb').ne', log_pow]
    norm_num
  have he : E / (D + E) = (1 + D / E)⁻¹ := by field_simp [hE.ne', (add_pos hD hE).ne']; ring
  have hd : (D + E) / D = 1 + E / D := by field_simp [hD.ne']
  have hl := log_le_log (div_pos hE (add_pos hD hE))
    (div_le_div_of_nonneg_left hE.le hA hA' |>.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (div_nonneg hD.le
        (sq_nonneg b))) hA.le))
  have hu := log_le_log hx (div_le_div_of_nonneg_left (by positivity : 0 ≤ D / b ^ 2 + E)
    hD hda |>.trans (div_le_div_of_nonneg_right (add_le_add_left hD' E) hD.le))
  rw [he, log_inv] at hl
  rw [hd] at hu
  rw [e]
  have h0 := log_nonneg (le_add_of_nonneg_right (div_nonneg hD.le hE.le))
  have h1 := log_nonneg (le_add_of_nonneg_right (div_nonneg hE.le hD.le))
  exact abs_le.2 ⟨by linarith only [hl, h1], by linarith only [hu, h0]⟩
private theorem scOut_Q_finite {m T u : ℝ} (hm : 0 < m) (hT : 0 < T)
    (Y x : ℝ) (hu : 0 < u) {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter (𝓝 u)) :
    Tendsto (fun p => selfOuterPhotonSlice (scOutDelta m T p) Y x (g p)) scOutFilter (𝓝 0) := by
  obtain ⟨h, hd⟩ := scOut_delta_finite hm hT hu hg
  simpa only [selfOuterPhotonSlice, mul_zero, add_zero] using
    (h.const_mul (x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)).add
      (hd.const_mul (x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x))))
private theorem scOut_Q_escape {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (Y x : ℝ) {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter atTop) :
    Tendsto (fun p => selfOuterPhotonSlice (scOutDelta m T p) Y x (g p)) scOutFilter (𝓝 0) := by
  obtain ⟨h, hd⟩ := scOut_delta_escape hm hT hg
  simpa only [selfOuterPhotonSlice, mul_zero, add_zero] using
    (h.const_mul (x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)).add
      (hd.const_mul (x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x))))
theorem scOut_shell_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < shellArg 1 x := by
  simpa only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
    div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
@[expose] noncomputable def scOutSelfRaw (R : ℝ → ℝ) (a b Y x : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), selfDressedRadial R true (a ^ 2) Y x z -
    selfDressedRadial R true (b ^ 2) Y x z
@[expose] noncomputable def scOutSelf (R : ℝ → ℝ) (a b Y x : ℝ) : ℝ :=
  scOutSelfRaw R a b Y x - 2 * log b * selfOuterPhotonSlice R Y x (shellArg 1 x)
private theorem scOut_self_meas {R : ℝ → ℝ} (hR : Measurable R) (a b : ℝ) :
    Measurable (Function.uncurry (scOutSelf R a b)) := by
  have hD := measurable_deriv R
  have h (l : ℝ) : Measurable fun u : (ℝ × ℝ) × ℝ =>
      selfDressedRadial R true (l ^ 2) u.1.1 u.1.2 u.2 := by
    unfold selfDressedRadial selfDocDressed selfDocA1 selfDocA2
    simp only [ite_true]
    fun_prop
  have hI := ((h a).sub (h b)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))
  have hQ : Measurable fun u : ℝ × ℝ => 2 * log b * selfOuterPhotonSlice R u.1 u.2
      (shellArg 1 u.2) := by
    unfold selfOuterPhotonSlice shellArg QED.TwoLoop.UnitVPLink.photonVar
    fun_prop
  exact hI.measurable.sub hQ
theorem scOut_self_radial_form (R : ℝ → ℝ) (l : ℝ) {Y x z : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    let c := Y * (1 - Y)
    selfDressedRadial R true (l ^ 2) Y x z =
      (1 - c / (z + c)) ^ 2 *
        (selfOuterPhotonSlice R Y x (shellArg 1 x + ladderOuterShift l Y x / (z + c)) /
          (z + c)) := by
  intro c
  rw [selfDressedRadial_eq R true (l ^ 2) hY hx hz]
  let a := z + c
  let v := a * (1 - x) / x
  have ha : 0 < a := add_pos hz (mul_pos hY.1 (sub_pos.mpr hY.2))
  have he := sub_pos.mpr hx.2
  have es : (Y ^ 2 + a * x + l ^ 2 * (1 - Y)) / v =
      shellArg 1 x + ladderOuterShift l Y x / a := by
    unfold shellArg QED.TwoLoop.UnitVPLink.photonVar ladderOuterShift v
    field_simp [ha.ne', hx.1.ne', he.ne']
    ring
  simp only [ite_true]
  change (1 - c / a) ^ 2 *
    (selfK1 Y x / v * R ((Y ^ 2 + a * x + l ^ 2 * (1 - Y)) / v) -
      a * selfK2 Y x / v ^ 2 * deriv R ((Y ^ 2 + a * x + l ^ 2 * (1 - Y)) / v)) = _
  rw [es]
  congr 1
  unfold selfOuterPhotonSlice selfK1 selfK2
  generalize R (shellArg 1 x + ladderOuterShift l Y x / a) = r
  generalize deriv R (shellArg 1 x + ladderOuterShift l Y x / a) = dr
  unfold v a at *
  field_simp [ha.ne', hx.1.ne', he.ne']
  ring
private theorem scOut_self_slice {R : ℝ → ℝ} {a b T Y x : ℝ} (hT : 0 < T)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hM : Measurable (selfOuterPhotonSlice R Y x))
    (hQ : ∀ u ≥ shellArg 1 x, |selfOuterPhotonSlice R Y x u| ≤ 10 * x ^ 2 / (u + T))
    (hDiff : ∀ u ≥ shellArg 1 x, ContDiffAt ℝ 1 (selfOuterPhotonSlice R Y x) u) :
    let c := Y * (1 - Y)
    let s := shellArg 1 x
    let A := ladderOuterShift a Y x
    let B := ladderOuterShift b Y x
    let Q := selfOuterPhotonSlice R Y x
    let H := fun l => selfOuterRadialCorrection R l Y x
    let D := fun z : ℝ => (20 * c / T) / (z + c) ^ 2
    (∀ l, IntegrableOn (H l) (Ioi 0) ∧ ∀ z ∈ Ioi 0, ‖H l z‖ ≤ D z) ∧
    IntegrableOn (fun z => selfDressedRadial R true (a ^ 2) Y x z -
      selfDressedRadial R true (b ^ 2) Y x z) (Ioi 0) ∧
    scOutSelf R a b Y x = Q s * (log (B / A) - 2 * log b) -
      (∫ u in A / c..B / c, Q (s + u) / u) + (∫ z in Ioi 0, H a z) - ∫ z in Ioi 0, H b z := by
  intro c s A B Q H D
  have hs := scOut_shell_pos hx
  have hc := mul_pos hY.1 (sub_pos.mpr hY.2)
  have he := sub_pos.mpr hx.2
  have hx0 := hx.1
  have hy0 := hY.1
  have hy1 := hY.2
  let L := ladderOuterShift 0 Y x
  have hL : 0 < L := by unfold L ladderOuterShift; positivity
  have hshift (l : ℝ) : ladderOuterShift l Y x = L + (x * (1 - Y) / (1 - x)) * l ^ 2 := by
    unfold L ladderOuterShift
    ring
  have hle (l : ℝ) : L ≤ ladderOuterShift l Y x := by
    rw [hshift]
    exact le_add_of_nonneg_right (by positivity)
  have hA : L ≤ A := hle a
  have hab : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (ha₁.trans hb) 2
  have hAB : A ≤ B := by unfold A B; simp_rw [hshift]; gcongr
  have hD : IntegrableOn D (Ioi 0) := by
    have hc' : 0 < c := hc
    refine ((scOut_affine_power hc' 2 (by decide)).1.const_mul (20 * c / T)).congr ?_
    exact ae_of_all _ fun z => by unfold D; ring
  have hH (l : ℝ) : IntegrableOn (H l) (Ioi 0) ∧ ∀ z ∈ Ioi 0, ‖H l z‖ ≤ D z := by
    have hB (z : ℝ) (hz : z ∈ Ioi 0) : ‖H l z‖ ≤ D z := by
      let w := z + c
      let u := s + ladderOuterShift l Y x / w
      have hw : 0 < w := add_pos hz hc
      have hup : s ≤ u := le_add_of_nonneg_right
        (div_nonneg (hL.le.trans (hle l)) hw.le)
      have hr : 0 ≤ c / w := div_nonneg hc.le hw.le
      have hr' : c / w ≤ 1 := (div_le_one hw).2 (le_add_of_nonneg_left hz.le)
      have h := hQ u hup
      have h₀ : |Q u| ≤ 10 / T := h.trans
        ((div_le_div_of_nonneg_right (show 10 * x ^ 2 ≤ 10 by
          linarith only [pow_le_one₀ hx0.le hx.2.le (n := 2)]) (add_pos (hs.trans_le hup) hT).le
        ).trans (div_le_div_of_nonneg_left (by norm_num) hT
          (le_add_of_nonneg_left (hs.trans_le hup).le)))
      change ‖((1 - c / w) ^ 2 - 1) * (Q u / w)‖ ≤ D z
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hw]
      have hratio : |(1 - c / w) ^ 2 - 1| ≤ 2 * (c / w) := abs_le.2
        ⟨by nlinarith only [sq_nonneg (c / w)],
          by nlinarith only [mul_le_mul_of_nonneg_left hr' hr, hr]⟩
      exact (mul_le_mul hratio (div_le_div_of_nonneg_right h₀ hw.le) (by positivity)
        (by positivity)).trans_eq (by change _ = (20 * c / T) / w ^ 2; ring)
    have hme : Measurable (H l) := by
      unfold H
      change Measurable (fun z => ((1 - c / (z + c)) ^ 2 - 1) * (Q (s +
        ladderOuterShift l Y x / (z + c)) / (z + c)))
      fun_prop
    exact ⟨hD.mono' hme.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using hB z hz), hB⟩
  obtain ⟨hI, hJ⟩ := scOut_lead_formula hM hQ hDiff hT (by positivity) hs hL hA hAB hc.le le_rfl hc
  change IntegrableOn (scOutLead Q s A B) (Ioi c) at hI
  have hJ' : (∫ z in Ioi (0 : ℝ), scOutLead Q s A B (z + c)) =
      Q s * log (B / A) - ∫ u in A / c..B / c, Q (s + u) / u := by
    rw [← integral_Ioi_shift, hJ, Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero]
  let J := fun z => scOutLead Q s A B (z + c)
  have hI' : IntegrableOn J (Ioi 0) := (integrableOn_Ioi_shift_iff _ _).1 hI
  have e (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) :
      selfDressedRadial R true (a ^ 2) Y x z - selfDressedRadial R true (b ^ 2) Y x z =
        J z + H a z - H b z := by
    rw [scOut_self_radial_form R a hY hx hz, scOut_self_radial_form R b hY hx hz]
    change (1 - c / (z + c)) ^ 2 * (Q (s + A / (z + c)) / (z + c)) -
      (1 - c / (z + c)) ^ 2 * (Q (s + B / (z + c)) / (z + c)) = _
    simp only [J, scOutLead, H, selfOuterRadialCorrection]
    change _ = (Q (s + A / (z + c)) - Q (s + B / (z + c))) / (z + c) +
      ((1 - c / (z + c)) ^ 2 - 1) * (Q (s + A / (z + c)) / (z + c)) -
      ((1 - c / (z + c)) ^ 2 - 1) * (Q (s + B / (z + c)) / (z + c))
    ring
  refine ⟨hH, ((hI'.add (hH a).1).sub (hH b).1).congr_fun (fun z hz => (e z hz).symm)
    measurableSet_Ioi, ?_⟩
  unfold scOutSelf scOutSelfRaw
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    integral_sub (f := fun z => J z + H a z) (hI'.add (hH a).1) (hH b).1,
    integral_add hI' (hH a).1, hJ']
  ring
theorem scOut_self_delta {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))
    let J := fun p : ℝ × ℝ => Function.uncurry (scOutSelf (scOutDelta m T p) (p.1 / m) (p.2 / m))
    (∀ᶠ p in scOutFilter, Integrable (J p) ν) ∧
      Tendsto (fun p => ∫ u, J p u ∂ν) scOutFilter (𝓝 0) := by
  intro ν J
  let G := fun Y : ℝ => 10 / T * (1 - log (1 - Y) - 2 * log Y) +
    10 / √T / √Y + 40 / T
  have hlog : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun Y : ℝ => log (1 - Y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) := by
    have H := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (((intervalIntegrable_const (c := (1 : ℝ))).sub hlog').sub (hlog.const_mul 2)
        |>.const_mul (10 / T))
    refine ((H.add (QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt.const_mul (10 / √T))).add
      (integrableOn_const (C := 40 / T) (by simp))).congr ?_
    exact ae_of_all _ fun Y => by unfold G; simp only [Pi.add_apply]; ring
  have h (p : ℝ × ℝ) (hp : 0 < p.1 / m ∧ p.1 / m ≤ 1 ∧ 1 ≤ p.2 / m)
      (Y x : ℝ) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :=
    scOut_self_slice (R := scOutDelta m T p) hT hp.1 hp.2.1 hp.2.2 hY hx
      (by have := scOut_delta_meas m T p; have := measurable_deriv (scOutDelta m T p)
          unfold selfOuterPhotonSlice; fun_prop)
      (fun u hu => by
        obtain ⟨h₁, h₂⟩ := scOut_delta_bounds hm hT
          ⟨(div_pos_iff_of_pos_right hm).1 hp.1,
            (div_le_div_iff_of_pos_right hm).1 (hp.2.1.trans hp.2.2)⟩
          ((scOut_shell_pos hx).trans_le hu)
        exact scOut_self_slice_bound hT hY hx hu h₁ h₂)
      (fun u hu => by
        obtain ⟨h₁, h₂⟩ := scOut_delta_contDiff hm hT
          ((div_pos_iff_of_pos_right hm).1 hp.1)
          ((div_pos_iff_of_pos_right hm).1 (zero_lt_one.trans_le hp.2.2))
          ((scOut_shell_pos hx).trans_le hu)
        unfold selfOuterPhotonSlice
        fun_prop)
  have hlam (Y x : ℝ) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
      let d := 1 - Y
      let e := 1 - x
      let c := Y * d
      let A := fun l => ladderOuterShift l Y x
      let L := A 0
      let W := x * d / e
      0 < L ∧ 0 < W ∧ 0 < c ∧ (∀ l, A l = L + W * l ^ 2) ∧ x ^ 2 * √(c / L) ≤ 1 / √Y := by
    intro d e c A L W
    have hd : 0 < d := sub_pos.mpr hY.2
    have he : 0 < e := sub_pos.mpr hx.2
    have hx0 := hx.1
    have hY0 := hY.1
    have hc : 0 < c := mul_pos hY0 hd
    have hL : 0 < L := by unfold L A ladderOuterShift; positivity
    refine ⟨hL, div_pos (mul_pos hx0 hd) he, hc, ?_, ?_⟩
    · intro l
      dsimp only [L, A, W, d, e, ladderOuterShift]
      ring
    · have eL : c / L = d * e / (x * Y) := by
        unfold L A c ladderOuterShift e
        field_simp [hx0.ne', hY0.ne', he.ne']
        ring
      have hde : d * e ≤ 1 := (mul_le_of_le_one_left he.le (sub_le_self _ hY0.le)).trans
        (sub_le_self _ hx0.le)
      have h := sqrt_le_sqrt (div_le_div_of_nonneg_right hde (mul_pos hx0 hY0).le)
      rw [eL]
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
      rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_one, sqrt_mul hx0.le]
      have hx' : x ^ 2 ≤ √x := by
        have h := mul_nonneg hx0.le (sub_pos.mpr hx.2).le
        refine (show x ^ 2 ≤ x by nlinarith only [h]).trans ?_
        exact (Real.le_sqrt (by positivity) (by positivity)).2
          (by nlinarith only [mul_nonneg hx0.le (sub_pos.mpr hx.2).le])
      calc
        _ = (x ^ 2 / √x) * (1 / √Y) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (sqrt_pos.2 hx0)).2 hx')
  have eD {c : ℝ} (hc : 0 < c) : (∫ z in Ioi (0 : ℝ), (20 * c / T) / (z + c) ^ 2) = 20 / T := by
    have hi : HasIoiInt (fun z => 1 / (z + c) ^ 2) (1 / c) := by
      convert scOut_affine_power hc 2 (by decide) using 1
      norm_num
    simp_rw [← mul_one_div (20 * c / T)]
    rw [integral_const_mul, hi.2]
    field_simp [hc.ne', hT.ne']
  have hB : ∀ᶠ p in scOutFilter, ∀ᵐ u ∂ν, ‖J p u‖ ≤ G u.1 := by
    filter_upwards [scOut_eventual_masses hm] with p hp
    dsimp only [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    obtain ⟨Y, x⟩ := u
    obtain ⟨hY, hx⟩ := hu
    let R := scOutDelta m T p
    let s := shellArg 1 x
    let Q := selfOuterPhotonSlice R Y x
    let c := Y * (1 - Y)
    let A := ladderOuterShift (p.1 / m) Y x
    let B := ladderOuterShift (p.2 / m) Y x
    let L := ladderOuterShift 0 Y x
    obtain ⟨hL, hW, hc, hshift, hroot⟩ := hlam Y x hY hx
    obtain ⟨hi, _, e⟩ := h p hp Y x hY hx
    have hYsq : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
    have hq (u : ℝ) (hu : s ≤ u) : |Q u| ≤ 10 * x ^ 2 / (u + T) := by
      have hp' : 0 < p.1 ∧ p.1 ≤ p.2 := ⟨(div_pos_iff_of_pos_right hm).1 hp.1,
        (div_le_div_iff_of_pos_right hm).1 (hp.2.1.trans hp.2.2)⟩
      obtain ⟨h₁, h₂⟩ := scOut_delta_bounds hm hT hp' ((scOut_shell_pos hx).trans_le hu)
      exact scOut_self_slice_bound hT hY hx hu h₁ h₂
    have hQs : |Q s| ≤ 10 / T := (hq s le_rfl).trans
      ((div_le_div_of_nonneg_right (by linarith only [hYsq])
        (add_pos (scOut_shell_pos hx) hT).le).trans
          (div_le_div_of_nonneg_left (by norm_num) hT
            (le_add_of_nonneg_left (scOut_shell_pos hx).le)))
    let w := x * (1 - Y) / (1 - x)
    have ea : A = L + w * (p.1 / m) ^ 2 := hshift _
    have eb : B = L + w * (p.2 / m) ^ 2 := hshift _
    have hLA : L ≤ A := ea.symm ▸ le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _))
    have hAB : A ≤ B := by
      rw [ea, eb]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.1.le (hp.2.1.trans hp.2.2) _) hW.le) _
    have htail := scOut_lead_tail_bound hT (by positivity) (scOut_shell_pos hx) hc hL hLA hAB hq
    have htail' : |∫ u in A / c..B / c, Q (s + u) / u| ≤ 10 / √T / √Y := by
      refine htail.trans ?_
      rw [show 10 * x ^ 2 / √T * √(c / L) = 10 / √T * (x ^ 2 * √(c / L)) by ring]
      exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (by ring)
    have hlog := abs_ladderOuter_log_ratio_le hp.2.1 hp.1.le hp.2.2 hY hx
    have hcB (l : ℝ) : |∫ z in Ioi (0 : ℝ), selfOuterRadialCorrection R l Y x z| ≤ 20 / T := by
      have hDi : IntegrableOn (fun z : ℝ => (20 * c / T) / (z + c) ^ 2) (Ioi 0) :=
        by
          refine ((scOut_affine_power (show 0 < c from hc) 2 (by decide)).1.const_mul
            (20 * c / T)).congr ?_
          exact ae_of_all _ fun z => by ring
      rw [← Real.norm_eq_abs, ← eD hc]
      exact norm_integral_le_of_norm_le hDi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hi l).2 z hz)
    change ‖scOutSelf R _ _ Y x‖ ≤ G Y
    rw [Real.norm_eq_abs, e]
    have h₁ := mul_le_mul hQs hlog (abs_nonneg _) (by positivity : 0 ≤ 10 / T)
    rw [← abs_mul] at h₁
    have h₂ := (abs_sub ..).trans (add_le_add h₁ htail')
    have h₃ := (abs_add_le ..).trans (add_le_add h₂ (hcB (p.1 / m)))
    exact (abs_sub ..).trans ((add_le_add h₃ (hcB (p.2 / m))).trans_eq (by unfold G; ring))
  have hL : ∀ᵐ u ∂ν, Tendsto (fun p => J p u) scOutFilter (𝓝 0) := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    obtain ⟨Y, x⟩ := u
    obtain ⟨hY, hx⟩ := hu
    let c := Y * (1 - Y)
    let A := fun l => ladderOuterShift l Y x
    let Q := fun p => selfOuterPhotonSlice (scOutDelta m T p) Y x
    let s := shellArg 1 x
    obtain ⟨hL, hW, hc, e, _⟩ := hlam Y x hY hx
    obtain ⟨ha, hb, hlog⟩ := scOut_affine_limits hm hL hW
    simp_rw [← e] at ha hb hlog
    have hMeas (p : ℝ × ℝ) : Measurable (Q p) := by
      have := scOut_delta_meas m T p
      have := measurable_deriv (scOutDelta m T p)
      unfold Q selfOuterPhotonSlice
      fun_prop
    have hbound : ∀ᶠ p in scOutFilter, ∀ u ≥ s, |Q p u| ≤ 10 * x ^ 2 / (u + T) := by
      filter_upwards [eventually_regRange one_pos 1] with p hp
      intro u hu
      obtain ⟨h₁, h₂⟩ := scOut_delta_bounds hm hT ⟨hp.1, hp.2.1.le.trans hp.2.2.le⟩
        ((scOut_shell_pos hx).trans_le hu)
      exact scOut_self_slice_bound hT hY hx hu h₁ h₂
    have hab : ∀ᶠ p in scOutFilter, A 0 ≤ A (p.1 / m) ∧ A (p.1 / m) ≤ A (p.2 / m) := by
      filter_upwards [scOut_eventual_masses hm] with p hp
      have ea : A (p.1 / m) = A 0 + (x * (1 - Y) / (1 - x)) * (p.1 / m) ^ 2 := e _
      have eb : A (p.2 / m) = A 0 + (x * (1 - Y) / (1 - x)) * (p.2 / m) ^ 2 := e _
      rw [ea, eb]
      exact ⟨le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _)),
        add_le_add_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp.1.le (hp.2.1.trans hp.2.2) _) hW.le) _⟩
    have htail := (scOut_lead_remainder_limits hT (scOut_shell_pos hx) hc.le le_rfl hc hL
      (by positivity : 0 ≤ 10 * x ^ 2) hMeas hbound hab ha hb
      (fun hv hg => scOut_Q_finite hm hT Y x hv hg) (fun hg => scOut_Q_escape hm hT Y x hg)).2
    let f := fun (l : ℝ × ℝ → ℝ) p => selfOuterRadialCorrection (scOutDelta m T p) (l p) Y x
    have hD : IntegrableOn (fun z : ℝ => (20 * c / T) / (z + c) ^ 2) (Ioi 0) :=
      by
        refine ((scOut_affine_power (show 0 < c from hc) 2 (by decide)).1.const_mul
          (20 * c / T)).congr ?_
        exact ae_of_all _ fun z => by ring
    have hCorr (l : ℝ × ℝ → ℝ) (hlim : ∀ z > 0, Tendsto (fun p => Q p (s + A (l p) / (z + c)))
        scOutFilter (𝓝 0)) :
        Tendsto (fun p => ∫ z in Ioi (0 : ℝ), f l p z) scOutFilter (𝓝 0) := by
      have hh := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (l := scOutFilter) (F := f l) (f := fun _ => (0 : ℝ)) _ (.of_forall fun p => by
          have := hMeas p
          exact (show Measurable (f l p) by
            unfold f selfOuterRadialCorrection
            change Measurable (fun z => ((1 - c / (z + c)) ^ 2 - 1) *
              (Q p (s + A (l p) / (z + c)) / (z + c)))
            fun_prop).aestronglyMeasurable) ?_ hD ?_
      · simpa only [integral_zero] using hh
      · filter_upwards [scOut_eventual_masses hm] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact (h p hp Y x hY hx).1 (l p) |>.2 z hz
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        simpa only [f, selfOuterRadialCorrection, zero_div, mul_zero] using
          (((hlim z hz).div_const (z + c)).const_mul ((1 - c / (z + c)) ^ 2 - 1))
    have hca := hCorr (fun p => p.1 / m) fun z hz =>
      scOut_Q_finite hm hT Y x (add_pos (scOut_shell_pos hx) (div_pos hL (add_pos hz hc)))
        ((ha.div_const _).const_add _)
    have hcb := hCorr (fun p => p.2 / m) fun z hz => scOut_Q_escape hm hT Y x
      (tendsto_atTop_add_const_left _ s ((tendsto_div_const_atTop_of_pos (add_pos hz hc)).2 hb))
    have hz := (((scOut_Q_finite hm hT Y x (scOut_shell_pos hx)
      (g := fun _ => s) tendsto_const_nhds).mul hlog).sub
      htail |>.add hca).sub hcb
    simp only [zero_mul, sub_zero, add_zero] at hz
    refine hz.congr' ?_
    filter_upwards [scOut_eventual_masses hm] with p hp
    exact (h p hp Y x hY hx).2.2.symm
  have hm' (p : ℝ × ℝ) : AEStronglyMeasurable (J p) ν :=
    (scOut_self_meas (scOut_delta_meas m T p) _ _).aestronglyMeasurable
  have hi := hG.comp_fst (volume.restrict (Ioo (0 : ℝ) 1))
  refine ⟨hB.mono fun p hp => hi.mono' (hm' p) hp, ?_⟩
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun u : ℝ × ℝ => G u.1) (.of_forall hm') hB hi hL
  simpa only [integral_zero] using h

@[expose] noncomputable def scOutCornerRaw (R : ℝ → ℝ) (a b y3 y4 x : ℝ) : ℝ :=
  ∫ r in Ioi (cornerLower y3 y4 x), cornerDressedRadial R true (a ^ 2) y3 y4 x r -
    cornerDressedRadial R true (b ^ 2) y3 y4 x r
@[expose] noncomputable def scOutCorner (R : ℝ → ℝ) (a b y3 y4 x : ℝ) : ℝ :=
  scOutCornerRaw R a b y3 y4 x - x ^ 2 * R (shellArg 1 x) * log b
@[expose] noncomputable def scOutCornerWidth (y3 y4 x r : ℝ) : ℝ :=
  r * (1 - x) / x - y3 * y4
@[expose] noncomputable def scOutCornerArg (l y3 y4 x r : ℝ) : ℝ :=
  ((y3 + y4) ^ 2 + r * x + l ^ 2 * (1 - (y3 + y4))) / scOutCornerWidth y3 y4 x r
@[expose] noncomputable def scOutCornerErr (R : ℝ → ℝ) (l y3 y4 x r : ℝ) : ℝ :=
  let w := scOutCornerWidth y3 y4 x r
  let s := scOutCornerArg l y3 y4 x r
  (-(cornerRadialCoeff2 y3 y4 x r / w ^ 2)) * deriv R s +
    (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / w * R s
private noncomputable def scOutCornerMajor (Y x r : ℝ) : ℝ :=
  2 * x / (Y ^ 2 + x * r) ^ 2 + (9 * √x / (8 * Y)) * (1 / (r * √r))
private theorem scOut_corner_err {R : ℝ → ℝ} {T y3 y4 x : ℝ} (hT : 0 < T)
    (hR : Measurable R) (hQ : ∀ u > 0, |R u| ≤ 2 / (u + T) ∧ u * |deriv R u| ≤ 4 / (u + T))
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) (l : ℝ) :
    let β := cornerLower y3 y4 x
    let D := scOutCornerMajor (y3 + y4) x
    IntegrableOn D (Ioi β) ∧ IntegrableOn (scOutCornerErr R l y3 y4 x) (Ioi β) ∧
      (∀ r ∈ Ioi β, ‖scOutCornerErr R l y3 y4 x r‖ ≤ D r) ∧
      (∫ r in Ioi β, D r) ≤ (1 / √x + 9 / 4) * cornerW (y3, y4) := by
  intro β D
  let g := cornerG y3 y4
  let Y := y3 + y4
  let d := 1 - Y
  let U := fun r => Y ^ 2 + x * r
  have hg : 0 < g := cornerG_pos h3 hY
  have hβ : 0 < β := hg.trans_le (le_max_left _ _)
  have hy : 0 < Y := add_pos h3 h4
  have hd : 0 < d := sub_pos.mpr hY
  have hxr := sqrt_pos.2 hx.1
  have hU (r : ℝ) (hr : 0 < r) : 0 < U r :=
    add_pos_of_nonneg_of_pos (sq_nonneg Y) (mul_pos hx.1 hr)
  let f := fun u : ℝ => 1 / u ^ 2
  have hi : IntegrableOn f (Ioi (U β)) ∧ (∫ u in Ioi (U β), f u) = 1 / U β := by
    have H : HasIoiInt (fun z => 1 / (z + U β) ^ 2) (1 / U β) := by
      convert scOut_affine_power (hU β hβ) 2 (by decide) using 1
      norm_num
    refine ⟨(integrableOn_Ioi_shift_iff f (U β)).2 H.1, ?_⟩
    rw [integral_Ioi_shift f _]
    exact H.2
  have hA := corner_affine_Ioi (A := Y ^ 2) (β := β) hx.1 f
  have h₁ : IntegrableOn (fun r => 2 * x * f (U r)) (Ioi β) :=
    (hA.1.mpr hi.1).const_mul _
  have h₂ := corner_inv_cube_integral hβ
  have h₂' : IntegrableOn (fun r => (9 * √x / (8 * Y)) * (1 / (r * √r))) (Ioi β) :=
    h₂.1.const_mul _
  have hD : IntegrableOn D (Ioi β) :=
    (h₁.add h₂').congr (ae_of_all _ fun r => by
      unfold D scOutCornerMajor f U Y
      simp only [Pi.add_apply, mul_one_div])
  have hb (r : ℝ) (hr : r ∈ Ioi β) : ‖scOutCornerErr R l y3 y4 x r‖ ≤ D r := by
    let w := scOutCornerWidth y3 y4 x r
    let s := scOutCornerArg l y3 y4 x r
    obtain ⟨hr0, -, hw⟩ := corner_radial_widths h3 hY hx hr
    change 0 < w at hw
    have hU0 := hU r hr0
    have hl : U r / w ≤ s := by
      unfold U s scOutCornerArg
      apply div_le_div_of_nonneg_right _ hw.le
      linarith only [mul_nonneg (sq_nonneg l) hd.le, mul_comm x r]
    have hs := (div_pos hU0 hw).trans_le hl
    obtain ⟨b₁, b₂⟩ := hQ s hs
    have e₁ : |R s| ≤ 2 * w / U r := by
      refine b₁.trans ((div_le_div_of_nonneg_left (by norm_num) (div_pos hU0 hw)
        (hl.trans (le_add_of_nonneg_right hT.le))).trans_eq ?_)
      rw [div_div_eq_mul_div]
    have e₂ : |deriv R s| ≤ 4 * w ^ 2 / U r ^ 2 := by
      calc
        _ ≤ (4 / (s + T)) / s := (le_div_iff₀ hs).2 (by simpa only [mul_comm] using b₂)
        _ ≤ (4 / (U r / w)) / (U r / w) :=
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
            (div_pos hU0 hw) (hl.trans (le_add_of_nonneg_right hT.le))) hs.le).trans
            (div_le_div_of_nonneg_left (by positivity) (div_pos hU0 hw) hl)
        _ = _ := by field_simp [hw.ne', hU0.ne']
    obtain ⟨hC₂, hC₁⟩ := abs_cornerRadial_coefficients_le h3 h4 hY hx hr
    have h₁' : |-(cornerRadialCoeff2 y3 y4 x r / w ^ 2) * deriv R s| ≤ 2 * x / (U r) ^ 2 := by
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg w)]
      refine (mul_le_mul (div_le_div_of_nonneg_right hC₂ (sq_nonneg w))
        e₂ (abs_nonneg _) (by positivity [hx.1])).trans_eq ?_
      field_simp [hw.ne', hU0.ne']
      ring
    have hgeom : 2 * Y * (√x * √r) ≤ U r := by
      unfold U
      nlinarith only [sq_nonneg (Y - √x * √r),
        show (√x * √r) ^ 2 = x * r by rw [mul_pow, sq_sqrt hx.1.le, sq_sqrt hr0.le]]
    have h₂' : |(cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / w * R s| ≤
        (9 * √x / (8 * Y)) * (1 / (r * √r)) := by
      rw [abs_mul, abs_div, abs_of_pos hw]
      refine (mul_le_mul (div_le_div_of_nonneg_right hC₁ hw.le)
        e₁ (abs_nonneg _) (by positivity [hx.1])).trans ?_
      calc
        _ = (9 * x / (4 * r)) / U r := by field_simp [hw.ne', hU0.ne', hr0.ne']; ring
        _ ≤ (9 * x / (4 * r)) / (2 * Y * (√x * √r)) :=
          div_le_div_of_nonneg_left (by positivity [hx.1]) (by positivity) hgeom
        _ = _ := by
          field_simp [hxr.ne', hy.ne', hr0.ne', (sqrt_pos.2 hr0).ne']
          nlinarith only [sq_sqrt hx.1.le]
    rw [Real.norm_eq_abs]
    change |-(cornerRadialCoeff2 y3 y4 x r / w ^ 2) * deriv R s +
      (cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / w * R s| ≤ _
    exact (abs_add_le ..).trans (add_le_add h₁' h₂')
  have hm := measurable_deriv R
  have hme : Measurable (scOutCornerErr R l y3 y4 x) := by
    unfold scOutCornerErr scOutCornerArg scOutCornerWidth cornerRadialCoeff1 cornerRadialCoeff2
    fun_prop
  refine ⟨hD, hD.mono' hme.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hb r hr), hb, ?_⟩
  have e₁ : (∫ r in Ioi β, 2 * x * f (U r)) = 2 / U β := by
    rw [integral_const_mul, hA.2, hi.2]
    field_simp [hx.1.ne', (hU β hβ).ne']
  have hG := sqrt_pos.2 hg
  have hBR := sqrt_pos.2 hβ
  have hWB : 2 * Y * (√x * √g) ≤ U β := by
    have hEq : (√x * √g) ^ 2 = x * g := by rw [mul_pow, sq_sqrt hx.1.le, sq_sqrt hg.le]
    have hgg : g ≤ β := le_max_left _ _
    unfold U
    nlinarith only [sq_nonneg (Y - √x * √g), hEq, mul_le_mul_of_nonneg_left hgg hx.1.le]
  have hX : √x ≤ 1 := by simpa using sqrt_le_sqrt hx.2.le
  have h₁B := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 < 2 * Y * (√x * √g) by positivity) hWB
  have e₁B : 2 / (2 * Y * (√x * √g)) = (1 / √x) * cornerW (y3, y4) := by
    unfold cornerW
    change _ = _ * (Y * √g)⁻¹
    field_simp [hy.ne', hxr.ne', hG.ne']
  have e₂B : (9 * √x / (8 * Y)) * (2 / √β) ≤ (9 / 4) * cornerW (y3, y4) := by
    refine (show _ ≤ (9 * √x / (8 * Y)) * (2 / √g) from
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hG
        (sqrt_le_sqrt (le_max_left _ _ : g ≤ β))) (by positivity)).trans ?_
    have h : 0 ≤ (9 / 4) * cornerW (y3, y4) := by unfold cornerW; positivity
    refine (show _ = √x * ((9 / 4) * cornerW (y3, y4)) from ?_).trans_le
      (mul_le_of_le_one_left h hX)
    unfold cornerW
    change _ = _ * (_ * (Y * √g)⁻¹)
    ring
  have eD : D = fun r => 2 * x * f (U r) + (9 * √x / (8 * Y)) * (1 / (r * √r)) := by
    funext r
    unfold D scOutCornerMajor f U
    ring
  rw [eD]
  rw [integral_add h₁ h₂', e₁, integral_const_mul, h₂.2]
  exact (add_le_add (h₁B.trans_eq e₁B) e₂B).trans_eq (by ring)
theorem scOut_corner_formula {R : ℝ → ℝ} {a b T y3 y4 x : ℝ} (hT : 0 < T)
    (hR : Measurable R) (hQ : ∀ u > 0, |R u| ≤ 2 / (u + T) ∧ u * |deriv R u| ≤ 4 / (u + T))
    (hDiff : ∀ u > 0, ContDiffAt ℝ 1 R u) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) :
    let Y := y3 + y4
    let d := 1 - Y
    let s := shellArg 1 x
    let k := (1 - x) / x
    let e := y3 * y4
    let β := cornerLower y3 y4 x
    let c := k * β - e
    let L := k * cornerG y3 y4
    let D := Y ^ 2 + e * s
    let A := fun l => D + d * l ^ 2
    let J := scOutLead R s (A a) (A b)
    let E := fun l => scOutCornerErr R l y3 y4 x
    IntegrableOn (fun r => cornerDressedRadial R true (a ^ 2) y3 y4 x r -
      cornerDressedRadial R true (b ^ 2) y3 y4 x r) (Ioi β) ∧
    scOutCorner R a b y3 y4 x =
      x ^ 2 / 2 * (R s * (log (A b / A a) - 2 * log b) +
        (∫ z in Ioc c L, J z) - (∫ u in A a / L..A b / L, R (s + u) / u)) +
        (∫ r in Ioi β, E a r) - ∫ r in Ioi β, E b r := by
  intro Y d s k e β c L D A J E
  have hx0 := hx.1
  have he := sub_pos.mpr hx.2
  have hk : 0 < k := div_pos he hx0
  have hd : 0 < d := sub_pos.mpr hY
  have hy : 0 < Y := add_pos h3 h4
  have hs : 0 < s := scOut_shell_pos hx
  have hL : 0 < L := mul_pos hk (cornerG_pos h3 hY)
  have hD : 0 < D := by unfold D e; positivity
  have eβ : β = max (cornerG y3 y4) (e / k) := by
    unfold β cornerLower k
    rw [div_div_eq_mul_div]
    rfl
  have hc : 0 ≤ c := sub_nonneg.mpr (by
    rw [mul_comm k, ← div_le_iff₀ hk, eβ]
    exact le_max_right _ _)
  have hcL : c ≤ L := by
    unfold c L
    rw [eβ, mul_max_of_nonneg _ _ hk.le, ← max_sub_sub_right]
    apply max_le (sub_le_self _ (mul_nonneg h3.le h4.le))
    rw [mul_div_cancel₀ _ hk.ne', sub_self]
    exact hL.le
  have hDA : D ≤ A a := le_add_of_nonneg_right (by positivity)
  have hAB : A a ≤ A b :=
    add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (ha₁.trans hb) _) hd.le) _
  obtain ⟨hI, hJ⟩ := scOut_lead_formula hR (fun u hu => (hQ u (hs.trans_le hu)).1)
    (fun u hu => hDiff u (hs.trans_le hu)) hT (by norm_num) hs hD hDA hAB hc hcL hL
  change IntegrableOn J (Ioi c) at hI
  have ecut : -e + k * β = c := by unfold c; ring
  have haff := corner_affine_Ioi (A := -e) (β := β) hk J
  rw [ecut] at haff
  let f := fun r => cornerC0 x * J (-e + k * r)
  have hF : IntegrableOn f (Ioi β) := (haff.1.mpr hI).const_mul _
  have eF : (∫ r in Ioi β, f r) = x ^ 2 / 2 * ∫ z in Ioi c, J z := by
    unfold f
    rw [integral_const_mul, haff.2, ← mul_assoc, show cornerC0 x * (1 / k) = x ^ 2 / 2 by
      unfold cornerC0 k
      field_simp [hx0.ne', he.ne']]
  have hi (l : ℝ) : IntegrableOn (E l) (Ioi β) :=
    (scOut_corner_err hT hR hQ h3 h4 hY hx l).2.1
  have eq (r : ℝ) (hr : r ∈ Ioi β) :
      cornerDressedRadial R true (a ^ 2) y3 y4 x r -
      cornerDressedRadial R true (b ^ 2) y3 y4 x r = f r + (E a r - E b r) := by
    have ew : scOutCornerWidth y3 y4 x r = -e + k * r := by
      unfold scOutCornerWidth e k
      ring
    have hw : 0 < scOutCornerWidth y3 y4 x r := (corner_radial_widths h3 hY hx hr).2.2
    have es : s * k = x := by
      unfold s k shellArg QED.TwoLoop.UnitVPLink.photonVar
      field_simp [hx0.ne', he.ne']
    have eu (l : ℝ) : scOutCornerArg l y3 y4 x r = s + A l / (-e + k * r) := by
      unfold scOutCornerArg
      rw [ew]
      have h : 0 < -e + k * r := ew ▸ hw
      change (Y ^ 2 + r * x + l ^ 2 * d) / (-e + k * r) = _
      apply (div_eq_iff h.ne').2
      rw [add_mul, div_mul_cancel₀ _ h.ne']
      dsimp only [A, D]
      linear_combination -r * es
    rw [cornerDressedRadial_eq_coefficients R true _ h3 hY hx hr,
      cornerDressedRadial_eq_coefficients R true _ h3 hY hx hr]
    simp only [ite_true, show 1 - y3 - y4 = d by unfold d Y; ring]
    change -(cornerRadialCoeff2 y3 y4 x r / scOutCornerWidth y3 y4 x r ^ 2) *
        deriv R (scOutCornerArg a y3 y4 x r) +
      cornerRadialCoeff1 y3 y4 x r / scOutCornerWidth y3 y4 x r * R (scOutCornerArg a y3 y4 x r) -
        (-(cornerRadialCoeff2 y3 y4 x r / scOutCornerWidth y3 y4 x r ^ 2) *
          deriv R (scOutCornerArg b y3 y4 x r) +
        cornerRadialCoeff1 y3 y4 x r / scOutCornerWidth y3 y4 x r *
          R (scOutCornerArg b y3 y4 x r)) = _
    simp only [E, scOutCornerErr, f, J, scOutLead, eu, ew]
    ring
  refine ⟨(hF.add ((hi a).sub (hi b))).congr_fun (fun r hr => (eq r hr).symm) measurableSet_Ioi, ?_⟩
  rw [scOutCorner, scOutCornerRaw, setIntegral_congr_fun measurableSet_Ioi eq,
    integral_add (g := fun r => E a r - E b r) hF ((hi a).sub (hi b)),
    integral_sub (hi a) (hi b), eF]
  change (∫ z in Ioi c, J z) = _ at hJ
  rw [hJ]
  ring
private theorem scOut_corner_cut {y3 y4 x : ℝ} (h3 : 0 < y3)
    (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) :
    let k := (1 - x) / x
    let e := y3 * y4
    let c := k * cornerLower y3 y4 x - e
    let L := k * cornerG y3 y4
    0 < L ∧ 0 ≤ c ∧ c ≤ L := by
  intro k e c L
  have hk : 0 < k := div_pos (sub_pos.mpr hx.2) hx.1
  have hL : 0 < L := mul_pos hk (cornerG_pos h3 hY)
  have eβ : cornerLower y3 y4 x = max (cornerG y3 y4) (e / k) := by
    unfold cornerLower k
    rw [div_div_eq_mul_div]
    rfl
  have ec : c = max (L - e) 0 := by
    unfold c L
    rw [eβ, mul_max_of_nonneg _ _ hk.le, ← max_sub_sub_right, mul_div_cancel₀ _ hk.ne', sub_self]
  exact ⟨hL, ec.symm ▸ le_max_right _ _, ec.symm ▸ max_le (sub_le_self _
    (mul_nonneg h3.le h4.le)) hL.le⟩

private theorem scOut_corner_lead_bounds {T a b y3 y4 x : ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (h3 : 0 < y3) (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1)
    {R : ℝ → ℝ} (hQ : ∀ u > 0, |R u| ≤ 2 / (u + T)) :
    let Y := y3 + y4
    let d := 1 - Y
    let s := shellArg 1 x
    let k := (1 - x) / x
    let e := y3 * y4
    let c := k * cornerLower y3 y4 x - e
    let L := k * cornerG y3 y4
    let D := Y ^ 2 + e * s
    let A := fun l => D + d * l ^ 2
    let W := cornerW (y3, y4)
    |x ^ 2 / 2 * (R s * (log (A b / A a) - 2 * log b) +
        (∫ z in Ioc c L, scOutLead R s (A a) (A b) z) -
          (∫ u in A a / L..A b / L, R (s + u) / u))| ≤ 7 * W := by
  intro Y d s k e c L D A W
  have ht := zero_lt_one.trans_le hT
  have hK : 1 ≤ √T := by simpa using sqrt_le_sqrt hT
  have hs : 0 < s := scOut_shell_pos hx
  have hd : 0 < d := sub_pos.mpr hY
  have hy : 0 < Y := add_pos h3 h4
  have he : 0 < e := mul_pos h3 h4
  have hg : 0 < cornerG y3 y4 := cornerG_pos h3 hY
  have hx0 := hx.1
  have hx1 := hx.2
  obtain ⟨hL, hc, hcL⟩ := scOut_corner_cut h3 h4 hY hx
  have hyD : Y ^ 2 ≤ D := le_add_of_nonneg_right (mul_nonneg he.le hs.le)
  have hD := (sq_pos_of_pos hy).trans_le hyD
  have hDA : D ≤ A a := le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  have hAB : A a ≤ A b :=
    add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (ha1.trans hb) _) hd.le) _
  have hx2 := pow_le_one₀ hx0.le hx1.le (n := 2)
  have hd1 : d ≤ 1 := sub_le_self _ hy.le
  let g := cornerG y3 y4
  have eg : g = y3 * d := by unfold g cornerG d Y; ring
  have hgY : g ≤ Y := by
    rw [eg]
    exact (mul_le_of_le_one_right h3.le hd1).trans (le_add_of_nonneg_right h4.le)
  have hgr : √g ≤ 1 := by simpa using sqrt_le_sqrt (hgY.trans hY.le)
  have hW : W = (Y * √g)⁻¹ := rfl
  have hn : 0 ≤ W := by rw [hW]; positivity
  have hWy : 1 / Y ≤ W := by
    rw [hW, ← one_div]
    exact one_div_le_one_div_of_le (mul_pos hy (sqrt_pos.2 hg))
      (mul_le_of_le_one_right hy.le hgr)
  have hWd : 1 / √d ≤ W := by
    rw [hW, ← one_div, eg, sqrt_mul h3.le]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← mul_assoc]
    have h3' : √y3 ≤ 1 := by
      have h := le_add_of_nonneg_right (a := y3) h4.le
      simpa using sqrt_le_sqrt (h.trans hY.le)
    exact mul_le_of_le_one_left (sqrt_nonneg _) ((mul_le_of_le_one_right hy.le h3').trans hY.le)
  have hnear : |∫ z in Ioc c L, scOutLead R s (A a) (A b) z| ≤ (4 / D) * L := by
    rw [← Real.norm_eq_abs]
    have H := norm_setIntegral_le_of_norm_le_const
      (f := scOutLead R s (A a) (A b)) (C := 4 / D)
      (show volume (Ioc c L) < ⊤ by simp) (fun u hu => by
        convert scOut_lead_near_bound ht (by norm_num : (0 : ℝ) ≤ 2) hs hD hDA hAB
          (hc.trans_lt hu.1) (fun z hz => hQ z (hs.trans_le hz)) using 1
        norm_num)
    exact H.trans (by
      rw [volume_real_Ioc_of_le hcL]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (sub_le_self L hc)
        (show 0 ≤ 4 / D by positivity))
  have hk : 0 < k := div_pos (sub_pos.mpr hx1) hx0
  have hkx : x ^ 2 * k ≤ 1 := by
    unfold k
    rw [show x ^ 2 * ((1 - x) / x) = x * (1 - x) by field_simp [hx0.ne']]
    exact (mul_le_of_le_one_right hx0.le (sub_le_self _ hx0.le)).trans hx1.le
  have hkxs : x ^ 2 * √k ≤ 1 := by
    apply (Real.le_sqrt_of_sq_le (y := 1) ?_).trans (by rw [sqrt_one])
    rw [mul_pow, sq_sqrt hk.le]
    calc
      _ = x ^ 2 * (x ^ 2 * k) := by ring
      _ ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hkx
      _ ≤ 1 := hx2
  have hnear' : x ^ 2 / 2 * |∫ z in Ioc c L, scOutLead R s (A a) (A b) z| ≤ 2 * W := by
    refine (mul_le_mul_of_nonneg_left hnear (by positivity)).trans ?_
    calc
      _ = 2 * (x ^ 2 * k) * (g / D) := by unfold L; ring
      _ ≤ 2 * (1 / Y) := by
        have hgD : g / D ≤ 1 / Y :=
          (div_le_div_of_nonneg_left hg.le (sq_pos_of_pos hy) hyD).trans
            ((div_le_div_of_nonneg_right hgY (sq_nonneg Y)).trans_eq (by field_simp [hy.ne']))
        simpa only [mul_assoc, one_mul] using mul_le_mul (mul_le_mul_of_nonneg_left hkx
          (by norm_num : (0 : ℝ) ≤ 2)) hgD (by positivity) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hWy (by norm_num)
  have htail' : x ^ 2 / 2 * |∫ u in A a / L..A b / L, R (s + u) / u| ≤ W := by
    have hB := scOut_lead_tail_bound ht (by norm_num : (0 : ℝ) ≤ 2) hs hL hD hDA hAB
      (fun z hz => hQ z (hs.trans_le hz))
    refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
    have hdy : Y ≤ √D := by simpa only [sqrt_sq hy.le] using sqrt_le_sqrt hyD
    change x ^ 2 / 2 * (2 / √T * √(L / D)) ≤ W
    rw [sqrt_div (show 0 ≤ k * g from hL.le), sqrt_mul hk.le]
    calc
      _ = (x ^ 2 * √k) * (√g / (√T * √D)) := by ring
      _ ≤ 1 / Y := by
        have hden : Y ≤ √T * √D := hdy.trans (le_mul_of_one_le_left (sqrt_nonneg _) hK)
        have hfrac : √g / (√T * √D) ≤ 1 / Y :=
          (div_le_div_of_nonneg_right hgr (by positivity)).trans (one_div_le_one_div_of_le hy hden)
        exact (mul_le_of_le_one_left (by positivity) hkxs).trans hfrac
      _ ≤ _ := hWy
  have hlog := scOut_affine_log_bound ha.le ha1 hb hD hd
  have hDs : D ≤ 1 + s := by
    have he1 : e ≤ 1 :=
      (mul_le_of_le_one_right h3.le (by linarith only [hY, h3])).trans
        (by linarith only [hY, h4])
    exact add_le_add (pow_le_one₀ hy.le hY.le) (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 hs.le)
  have hlog₁ : log (1 + D / d) ≤ 2 * (1 + s) / √d := by
    refine (log_one_add_le_two_sqrt (div_nonneg hD.le hd.le)).trans ?_
    rw [sqrt_div hD.le, ← mul_div_assoc]
    have h := sqrt_le_sqrt hDs
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h.trans ((Real.sqrt_le_self_iff).2 (Or.inr (by linarith only [hs])))) (by norm_num))
      (sqrt_nonneg _)
  have hlog₂ : log (1 + d / D) ≤ 2 / Y := by
    refine (log_one_add_le_two_sqrt (div_nonneg hd.le hD.le)).trans ?_
    rw [sqrt_div hd.le, ← mul_div_assoc]
    have hd' : √d ≤ 1 := by simpa using sqrt_le_sqrt hd1
    have hdy : Y ≤ √D := by simpa only [sqrt_sq hy.le] using sqrt_le_sqrt hyD
    exact (div_le_div_of_nonneg_right (by linarith only [hd']) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) hy hdy)
  have hlog' : x ^ 2 / 2 * |R s * (log (A b / A a) - 2 * log b)| ≤ 4 * W := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hQ s hs)
      (hlog.trans (add_le_add hlog₁ hlog₂)) (abs_nonneg _) (by positivity))
      (by positivity)).trans ?_
    have h1 : (1 + s) / (s + T) ≤ 1 := (div_le_one (add_pos hs ht)).2 (by linarith)
    have h2 : 1 / (s + T) ≤ 1 := (div_le_one (add_pos hs ht)).2 (by linarith)
    calc
      _ = x ^ 2 * ((1 + s) / (s + T) * (2 / √d) + (1 / (s + T)) * (2 / Y)) := by ring
      _ ≤ 2 / √d + 2 / Y := (mul_le_of_le_one_left (by positivity) hx2).trans
        (add_le_add (mul_le_of_le_one_left (by positivity) h1)
          (mul_le_of_le_one_left (by positivity) h2))
      _ ≤ _ := by linarith only [hWy, hWd, show 2 / √d = 2 * (1 / √d) by ring,
        show 2 / Y = 2 * (1 / Y) by ring]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl))
    (by positivity)).trans ?_
  rw [mul_add, mul_add]
  linarith only [hnear', htail', hlog']

private theorem scOut_corner_meas {R : ℝ → ℝ} (hR : Measurable R) (a b : ℝ) :
    Measurable fun u : (ℝ × ℝ) × ℝ => scOutCorner R a b u.1.1 u.1.2 u.2 := by
  let f := fun l (v : ((ℝ × ℝ) × ℝ) × ℝ) =>
    cornerDressedRadial R true (l ^ 2) v.1.1.1 v.1.1.2 v.1.2
      (v.2 + cornerLower v.1.1.1 v.1.1.2 v.1.2)
  have hD := measurable_deriv R
  have hm (l : ℝ) : Measurable (f l) := by
    open QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph in
    simp only [f, cornerDressedRadial, cornerTermDressed, cornerLower, gCE, gCW, gCM1, gCM2,
      gCU, gCEn, cpM1pa, cpM1pb, cpM1pc, cpM1pd, cpM2pa, cpM2pb, cpM2pc, cpM2pd, ite_true]
    fun_prop
  have h := ((hm a).sub (hm b)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))
  have hl : Measurable fun u : (ℝ × ℝ) × ℝ => u.2 ^ 2 * R (shellArg 1 u.2) * log b := by
    unfold shellArg QED.TwoLoop.UnitVPLink.photonVar
    fun_prop
  convert h.measurable.sub hl using 1
  ext u
  unfold scOutCorner scOutCornerRaw
  rw [integral_Ioi_shift]
  rfl

theorem scOut_corner_delta {m T : ℝ} (hm : 0 < m) (hT : 1 ≤ T) :
    let ν := (volume.restrict innerTriangle).prod (volume.restrict (Ioo (0 : ℝ) 1))
    let F := fun (p : ℝ × ℝ) (u : (ℝ × ℝ) × ℝ) =>
      scOutCorner (scOutDelta m T p) (p.1 / m) (p.2 / m) u.1.1 u.1.2 u.2
    (∀ᶠ p in scOutFilter, Integrable (F p) ν) ∧
      Tendsto (fun p => ∫ u, F p u ∂ν) scOutFilter (𝓝 0) := by
  intro ν F
  have ht := zero_lt_one.trans_le hT
  let G := fun u : (ℝ × ℝ) × ℝ => cornerW u.1 * (23 / 2 + 2 / √u.2)
  have hG : Integrable G ν := by
    have hu := QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt.const_mul 2
    have hi := (integrableOn_const (C := (23 / 2 : ℝ))
      (by simp : volume (Ioo 0 1 : Set ℝ) ≠ ⊤)).add hu
    exact (integrableOn_cornerW.mul_prod hi).congr (ae_of_all _ fun u => by
      unfold G
      simp only [Pi.add_apply, div_eq_mul_inv])
  have hm' (p : ℝ × ℝ) : AEStronglyMeasurable (F p) ν :=
    (scOut_corner_meas (scOut_delta_meas m T p) _ _).aestronglyMeasurable
  have hmem : ∀ᵐ u ∂ν, u.1 ∈ innerTriangle ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_innerTriangle.prod measurableSet_Ioo)
  have hb (p : ℝ × ℝ) (hp : 0 < p.1 / m ∧ p.1 / m ≤ 1 ∧ 1 ≤ p.2 / m) :
      ∀ᵐ u ∂ν, ‖F p u‖ ≤ G u := by
    filter_upwards [hmem] with u hu
    let y3 := u.1.1
    let y4 := u.1.2
    let x := u.2
    obtain ⟨h3, h4, hY⟩ := hu.1
    let R := scOutDelta m T p
    have hpa := (div_pos_iff_of_pos_right hm).1 hp.1
    have hpb := (div_pos_iff_of_pos_right hm).1 (zero_lt_one.trans_le hp.2.2)
    have hM := scOut_delta_meas m T p
    have hQ (v : ℝ) (hv : 0 < v) := scOut_delta_bounds hm ht
      ⟨hpa, (div_le_div_iff_of_pos_right hm).1 (hp.2.1.trans hp.2.2)⟩ hv
    have hDiff (v : ℝ) (hv : 0 < v) := (scOut_delta_contDiff hm ht hpa hpb hv).1
    have hEq := (scOut_corner_formula ht hM hQ hDiff hp.1 hp.2.1 hp.2.2 h3 h4 hY hu.2).2
    have hLead := scOut_corner_lead_bounds hT hp.1 hp.2.1 hp.2.2 h3 h4 hY hu.2
      (fun v hv => (hQ v hv).1)
    have hE (l : ℝ) : |∫ r in Ioi (cornerLower y3 y4 x), scOutCornerErr R l y3 y4 x r| ≤
        (1 / √x + 9 / 4) * cornerW (y3, y4) := by
      obtain ⟨hi, _, hB, hI⟩ := scOut_corner_err ht hM hQ h3 h4 hY hu.2 l
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hB r hr)).trans hI
    rw [show F p u = scOutCorner R (p.1 / m) (p.2 / m) y3 y4 x from rfl, Real.norm_eq_abs, hEq]
    exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans
      (add_le_add hLead (hE _))) (hE _)).trans_eq (by unfold G x y3 y4; ring))
  have hB : ∀ᶠ p in scOutFilter, ∀ᵐ u ∂ν, ‖F p u‖ ≤ G u :=
    (scOut_eventual_masses hm).mono hb
  refine ⟨hB.mono fun p hp => hG.mono' (hm' p) hp, ?_⟩
  have hL : ∀ᵐ u ∂ν, Tendsto (fun p => F p u) scOutFilter (𝓝 0) := by
    filter_upwards [hmem] with u hu
    let y3 := u.1.1
    let y4 := u.1.2
    let x := u.2
    let Y := y3 + y4
    let d := 1 - Y
    let k := (1 - x) / x
    let e := y3 * y4
    let β := cornerLower y3 y4 x
    let c := k * β - e
    let L := k * cornerG y3 y4
    let s := shellArg 1 x
    let D := Y ^ 2 + e * s
    let A := fun l => D + d * l ^ 2
    let R := scOutDelta m T
    obtain ⟨h3, h4, hY⟩ := hu.1
    have hx := hu.2
    have hs := scOut_shell_pos hx
    have hd : 0 < d := sub_pos.mpr hY
    have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos h3 h4))
      (mul_nonneg (mul_nonneg h3.le h4.le) hs.le)
    obtain ⟨hL, hc, hcL⟩ := scOut_corner_cut h3 h4 hY hx
    obtain ⟨hA, hB, hlog⟩ := scOut_affine_limits hm hD hd
    have hq : ∀ᶠ p in scOutFilter, ∀ v ≥ s, |R p v| ≤ 2 / (v + T) := by
      filter_upwards [eventually_regRange one_pos 1] with p hp
      exact fun v hv => (scOut_delta_bounds hm ht ⟨hp.1, hp.2.1.le.trans hp.2.2.le⟩
        (hs.trans_le hv)).1
    have hab : ∀ᶠ p in scOutFilter, D ≤ A (p.1 / m) ∧ A (p.1 / m) ≤ A (p.2 / m) := by
      filter_upwards [scOut_eventual_masses hm] with p hp
      exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _)),
        add_le_add_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp.1.le (hp.2.1.trans hp.2.2) _) hd.le) _⟩
    obtain ⟨hne, htail⟩ := scOut_lead_remainder_limits ht hs hc hcL hL hD (by norm_num)
      (scOut_delta_meas m T) hq hab hA hB
      (fun hv hg => (scOut_delta_finite hm ht hv hg).1)
      (fun hg => (scOut_delta_escape hm ht hg).1)
    have harg (r : ℝ) (hr : β < r) :
        let v := scOutCornerWidth y3 y4 x r
        let n := Y ^ 2 + r * x
        Tendsto (fun p => scOutCornerArg (p.1 / m) y3 y4 x r) scOutFilter (𝓝 (n / v)) ∧
        Tendsto (fun p => scOutCornerArg (p.2 / m) y3 y4 x r) scOutFilter atTop := by
      intro v n
      have hv : 0 < v := (corner_radial_widths h3 hY hx hr).2.2
      obtain ⟨ha, hb⟩ := scOut_mass_filters hm
      have hl := (((ha.mono_right nhdsWithin_le_nhds).pow 2).mul_const d).const_add n
      simp only [zero_pow two_ne_zero, zero_mul, add_zero] at hl
      have hh := tendsto_atTop_add_const_left _ n
        (((tendsto_pow_atTop two_ne_zero).comp hb).atTop_mul_const hd)
      exact ⟨hl.div_const v, (tendsto_div_const_atTop_of_pos hv).2 hh⟩
    have harg0 (r : ℝ) (hr : β < r) : 0 < (Y ^ 2 + r * x) / scOutCornerWidth y3 y4 x r := by
      obtain ⟨hr', -, hv⟩ := corner_radial_widths h3 hY hx hr
      exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr' hx.1)) hv
    have hCorr (l : ℝ × ℝ → ℝ)
        (hh : ∀ r > β, (Tendsto (fun p => R p (scOutCornerArg (l p) y3 y4 x r)) scOutFilter (𝓝 0)) ∧
          Tendsto (fun p => deriv (R p) (scOutCornerArg (l p) y3 y4 x r)) scOutFilter (𝓝 0)) :
        Tendsto (fun p => ∫ r in Ioi β, scOutCornerErr (R p) (l p) y3 y4 x r)
          scOutFilter (𝓝 0) := by
      let g := scOutCornerMajor Y x
      have hi : IntegrableOn g (Ioi β) :=
        (scOut_corner_err ht (R := scOutPole T) (by unfold scOutPole; fun_prop)
          (fun _ hv => scOut_pole_bounds ht hv) h3 h4 hY hx 0).1
      have H := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (l := scOutFilter) (F := fun p => scOutCornerErr (R p) (l p) y3 y4 x)
        (f := fun _ => (0 : ℝ)) g (.of_forall fun p => by
          have hm' := scOut_delta_meas m T p
          have hd' := measurable_deriv (R p)
          exact (show Measurable (scOutCornerErr (R p) (l p) y3 y4 x) by
            unfold scOutCornerErr scOutCornerArg scOutCornerWidth cornerRadialCoeff1
              cornerRadialCoeff2
            fun_prop).aestronglyMeasurable) ?_ hi ?_
      · simpa only [integral_zero] using H
      · filter_upwards [eventually_regRange one_pos 1] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact (scOut_corner_err ht (scOut_delta_meas m T p)
          (fun _ hv => scOut_delta_bounds hm ht ⟨hp.1, hp.2.1.le.trans hp.2.2.le⟩ hv)
          h3 h4 hY hx (l p)).2.2.1 r hr
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        obtain ⟨H, H'⟩ := hh r hr
        simpa only [scOutCornerErr, mul_zero, add_zero] using
          (H'.const_mul (-(cornerRadialCoeff2 y3 y4 x r / scOutCornerWidth y3 y4 x r ^ 2))).add
            (H.const_mul ((cornerRadialCoeff1 y3 y4 x r - cornerC0 x) / scOutCornerWidth y3 y4 x r))
    have h₁ := hCorr (fun p => p.1 / m) fun r hr =>
       scOut_delta_finite hm ht (harg0 r hr) (harg r hr).1
    have h₂ := hCorr (fun p => p.2 / m) fun r hr => scOut_delta_escape hm ht (harg r hr).2
    have hz := (((((scOut_delta_finite hm ht hs (g := fun _ => s) tendsto_const_nhds).1.mul
      hlog).add hne).sub htail).const_mul (x ^ 2 / 2) |>.add h₁).sub h₂
    simp only [zero_mul, add_zero, sub_zero, mul_zero] at hz
    refine hz.congr' ?_
    filter_upwards [scOut_eventual_masses hm] with p hp
    have hpa := (div_pos_iff_of_pos_right hm).1 hp.1
    have hpb := (div_pos_iff_of_pos_right hm).1 (zero_lt_one.trans_le hp.2.2)
    exact (scOut_corner_formula ht (scOut_delta_meas m T p) (fun _ hv => scOut_delta_bounds hm ht
      ⟨hpa, (div_le_div_iff_of_pos_right hm).1 (hp.2.1.trans hp.2.2)⟩ hv)
      (fun _ hv => (scOut_delta_contDiff hm ht hpa hpb hv).1)
      hp.1 hp.2.1 hp.2.2 h3 h4 hY hx).2.symm
  have H := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) G (.of_forall hm') hB hG hL
  simpa only [integral_zero] using H

end QED.ChainProof.SetCRegDisp

end
