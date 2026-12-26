/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCOutRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicDelta
public import QED.ChainProof.SetCRegBndSCOutRadial
import all QED.ChainProof.SetCRegBndSCOutRadial
import all QED.FourLoop.SetOne.CubicDelta
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer self-energy residual tends to zero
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

end
end QED.ChainPilot.Cubic
end
