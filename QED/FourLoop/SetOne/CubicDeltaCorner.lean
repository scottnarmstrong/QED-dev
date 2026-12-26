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
# The outer corner residual tends to zero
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

end
end QED.ChainPilot.Cubic
end
