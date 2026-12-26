/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCInLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSCCorner
public import QED.ChainProof.SetCRegBndSCInLim
import all QED.ChainProof.SetCRegBndSCInLim
import all QED.FourLoop.SetOne.CubicSCSelf
import all QED.FourLoop.SetOne.CubicSCCorner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inner self-energy and corner limit including the shell share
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
private theorem scIn_self_regroup (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    kerNorm P (main3 P 7 p q T + main3 P 11 p q T) =
      2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        scInSelfSlice R a Y x - scInSelfSlice R b Y x) +
      (-(oneLoopF2 1 a - oneLoopF2 1 b) / 2 + 3 * dVm P.m p q / 2) * photonTail R 0 := by
  intro a b R
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let W := fun l (u : ℝ × ℝ) => selfInnerTailWeight l u.1 u.2
  let E := fun l (u : ℝ × ℝ) => scInSelfSlice R l u.1 u.2
  let G := fun Y : ℝ => 14 / (√(1 - Y) * √T) + (1 / T + 10)
  let J := fun l (u : ℝ × ℝ) => ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R false (l ^ 2) u.1 u.2 z
  have ha := div_pos hp hm
  have hab := (div_lt_div_of_pos_right hpq hm).le
  have ht := ha.trans_le hab
  have hR : Measurable R := (measurable_line3 1 a b).comp
    (measurable_const.prodMk measurable_id)
  have hmem : ∀ᵐ u ∂ν.prod ν, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hW (l : ℝ) : Integrable (W l) (ν.prod ν) := by
    have hM : Measurable (W l) := by
      unfold W selfInnerTailWeight ladderInnerMass selfK1 selfK2
      fun_prop
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 3) (by simp [ν])
      hM.aestronglyMeasurable ?_
    simpa only [Measure.restrict_univ, Real.norm_eq_abs] using hmem.mono fun u hu =>
      scIn_self_weight_le l hu.1 hu.2
  have hG : Integrable G ν := by
    refine ((QED.TwoLoop.UnitSCCornerMain.integrableOn_inv_sqrt_one_sub.const_mul (14 / √T)).add
      (integrableOn_const (C := 1 / T + 10) (by simp))).congr ?_
    exact ae_of_all _ fun Y => by unfold G; simp only [Pi.add_apply]; ring
  have hE (l : ℝ) : Integrable (E l) (ν.prod ν) :=
    (hG.comp_fst ν).mono' (scIn_self_slice_measurable R hR l).aestronglyMeasurable
      (hmem.mono fun u hu => by
        rw [Real.norm_eq_abs]
        exact scIn_self_slice_bound ha hab hT l hu.1 hu.2)
  have hJ (l : ℝ) : Integrable (J l) (ν.prod ν) :=
    ((hE l).add ((hW l).mul_const (photonTail R 0))).congr
      (ae_of_all _ fun u => sub_add_cancel _ _)
  have ew (l : ℝ) (hl : 0 < l) :
      (∫ u, W l u ∂ν.prod ν) = (-oneLoopF2 1 l / 2 + 3 * selfVm l / 2) / 2 := by
    rw [← integral_prod_swap (W l), integral_prod (fun u => W l u.swap) (hW l).swap]
    have eh : (fun x Y => W l (Y, x)) = fun x Y =>
        selfK1 Y x * (x / ladderInnerMass 1 l x) +
          selfK2 Y x * (x / ladderInnerMass 1 l x) ^ 2 := by
      funext x Y
      simp only [W, selfInnerTailWeight, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    simp only [Prod.swap_prod_mk, ν, show ∀ x Y : ℝ, W l (Y, x) = _ from fun x Y =>
      congrFun (congrFun eh x) Y]
    have em := integral_selfTail_weight hl
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at em
    simp_rw [integral_const_mul] at em
    linarith only [em]
  have e : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      selfDressedRadial R false (a ^ 2) Y x z - selfDressedRadial R false (b ^ 2) Y x z) =
      ∫ u, J a u - J b u ∂ν.prod ν := by
    rw [integral_prod (fun u => J a u - J b u) ((hJ a).sub (hJ b))]
    refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact integral_sub (integral_selfInner_radial_eq a ha hab hT hY hx).1
      (integral_selfInner_radial_eq b ha hab hT hY hx).1
  have h₁ := main3_self_eq_integral_selfDressedRadial P he hm true false hp hpq hT hpT hqT
  have h₂ := main3_self_eq_integral_selfDressedRadial P he hm false false hp hpq hT hpT hqT
  change kerNorm P (main3 P 7 p q T) = _ at h₁
  change kerNorm P (main3 P 11 p q T) = _ at h₂
  rw [e] at h₁ h₂
  have hSum (l : ℝ) :
      (∫ u, J l u ∂ν.prod ν) = (∫ u, E l u ∂ν.prod ν) +
        (∫ u, W l u ∂ν.prod ν) * photonTail R 0 := by
    rw [← integral_mul_const, ← integral_add (hE l) ((hW l).mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun u => (sub_add_cancel _ _).symm)
  have hRhs : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      scInSelfSlice R a Y x - scInSelfSlice R b Y x) = ∫ u, E a u - E b u ∂ν.prod ν :=
    (integral_prod _ ((hE a).sub (hE b))).symm
  rw [show kerNorm P (main3 P 7 p q T + main3 P 11 p q T) =
    kerNorm P (main3 P 7 p q T) + kerNorm P (main3 P 11 p q T) by
      simp only [kerNorm, mul_add, Complex.add_re],
      h₁, h₂, hRhs, integral_sub (hJ a) (hJ b), integral_sub (hE a) (hE b),
      hSum a, hSum b, ew a ha, ew b ht, dVm]
  ring
private theorem scIn_corner_regroup (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    kerNorm P (main3 P 5 p q T + main3 P 8 p q T) =
      2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1,
        scInCornerSlice R a y.1 y.2 x - scInCornerSlice R b y.1 y.2 x) +
      (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0 := by
  intro a b R
  have ha := div_pos hp hm
  have hab := (div_lt_div_of_pos_right hpq hm).le
  have hb := ha.trans_le hab
  let G := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R false (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R false (b ^ 2) y.1 y.2 x r
  let C := fun x => (cornerC0 x / (ladderInnerMass 1 a x / x) -
    cornerC0 x / (ladderInnerMass 1 b x / x)) * photonTail R 0
  obtain ⟨hi, hI, e5⟩ := main3_corner_radial_integrable P he hm true false hp hpq hT hpT hqT
  have e8 := main3_corner_eq_integral_cornerDressedRadial P he hm false false hp hpq hT hpT hqT
  change kerNorm P (main3 P 5 p q T) = ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e5
  change kerNorm P (main3 P 8 p q T) = ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x at e8
  have hC : IntegrableOn C (Ioo (0 : ℝ) 1) :=
    ((integrableOn_cornerEll a).sub (integrableOn_cornerEll b)).mul_const _
  have eC : (∫ x in Ioo (0 : ℝ) 1, C x) =
      (oneLoopF2 1 a - oneLoopF2 1 b) / 2 * photonTail R 0 := by
    dsimp only [C]
    rw [integral_mul_const, integral_sub (integrableOn_cornerEll a) (integrableOn_cornerEll b),
      setIntegral_cornerEll ha, setIntegral_cornerEll hb]
    ring
  have hEq : (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1,
      scInCornerSlice R a y.1 y.2 x - scInCornerSlice R b y.1 y.2 x) =
      (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, G y x) -
        ((∫ x in Ioo (0 : ℝ) 1, C x) / 2) := by
    rw [← integral_corner_const_triangle, ← integral_sub hI
      (integrableOn_const (ne_of_lt QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top))]
    refine integral_congr_ae ?_
    filter_upwards [hi, ae_restrict_mem measurableSet_innerTriangle] with y hy hym
    rw [← integral_sub hy.2 hC]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    obtain ⟨h3, h4, hY⟩ := hym
    unfold scInCornerSlice C
    rw [integral_sub (scIn_corner_slice_data a ha hab hT h3 h4 hY hx).1
      (scIn_corner_slice_data b ha hab hT h3 h4 hY hx).1]
    ring
  rw [show kerNorm P (main3 P 5 p q T + main3 P 8 p q T) =
    kerNorm P (main3 P 5 p q T) + kerNorm P (main3 P 8 p q T) by
      simp only [kerNorm, mul_add, Complex.add_re], e5, e8, hEq, eC]
  ring
theorem tendsto_inside3_share (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => inside3 P₀ p.1 p.2 T -
        dVm P₀.m p.1 p.2 * seShellVal (line3 P₀.m p.1 p.2 T) P₀.m)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (selfIn T + cornIn T)) := by
  have ht : 0 < T := by linarith
  obtain ⟨hi, hC⟩ := scIn_corner_integral hm ht
  have h := (((scIn_self_integral hm ht).const_mul 2).add (hC.const_mul 2)).sub
    ((tendsto_dVm hm).mul (tendsto_seShellVal_centered hm hT))
  rw [scIn_self_bare_integral ht, scIn_corner_bare_integral ht hi] at h
  have hlim : 2 * ((∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, selfInRegS T 0 Y x) +
        ∫ Y in (0 : ℝ)..1, Y / 2 * log ((1 - Y) * T)) +
      2 * ((∫ Y in (0 : ℝ)..1, regCInY T 0 Y) +
        ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T)) -
      1 / 2 * shareValLim T = selfIn T + cornIn T := by
    rw [selfIn_split ht, cornIn_split ht]
    linarith only [scIn_scalar ht]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_xExact_mass_separation hm hT] with p hp
  have ha : (p.1 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.1, ht]
  have hb : (p.2 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.2, ht]
  have hS := scIn_self_regroup P₀ he hm hp.1 hp.2.1 ht ha hb
  have hC := scIn_corner_regroup P₀ he hm hp.1 hp.2.1 ht ha hb
  have e : inside3 P₀ p.1 p.2 T =
      kerNorm P₀ (main3 P₀ 7 p.1 p.2 T + main3 P₀ 11 p.1 p.2 T) +
        kerNorm P₀ (main3 P₀ 5 p.1 p.2 T + main3 P₀ 8 p.1 p.2 T) := by
    simp only [inside3, kerNorm, mul_add, Complex.add_re]
    ring
  dsimp only at hS hC
  rw [e, hS, hC]
  rw [photonTail_line3_scale_zero hm hp.1 (hp.1.trans hp.2.1) ht]
  ring

end
end QED.ChainPilot.Cubic
end
