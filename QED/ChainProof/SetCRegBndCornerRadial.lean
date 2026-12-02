/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndCornerFiber
public import QED.TwoLoop.UnitSCReduceCChengWu
public import QED.TwoLoop.UnitSCLimitCMasters
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The dressed corner integral in hierarchical variables

The Cheng–Wu constraint and radial substitution follow
`QED/TwoLoop/UnitSCReduceCChengWu.lean`. The spectral photon is evaluated at
the nonnegative affine argument from the original parameter weights.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Function
open scoped Real
open QED.WickModel QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitSCGraph
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.MassScaling QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCLimit QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegX
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu

namespace QED.ChainProof.SetCRegDisp

/-- The corner term with one dressed photon in the positive group coordinates. -/
noncomputable def cornerTermDressed (R : ℝ → ℝ) (outer : Bool) (μ o y3 y4 a b : ℝ) : ℝ :=
  let E := gCE o y3 y4 a b
  let W := if outer then a else b
  let H := if outer then b else a
  let s := (E + μ * H) / W
  o * (-(gCW o y3 y4 b * gCM1 o (o / 2) y3 y4 a b / (2 * gCU o y3 y4 a b ^ 6) / W ^ 2) *
      deriv R s -
    gCM2 o (o / 2) y3 y4 a b / (2 * gCU o y3 y4 a b ^ 5) / W * R s)

/-- The dressed corner term with the Jacobian of the radial substitution. -/
noncomputable def cornerDressedRadial (R : ℝ → ℝ) (outer : Bool) (μ y3 y4 x b : ℝ) : ℝ :=
  cornerTermDressed R outer μ (b - y3 * (1 - y3 - y4)) y3 y4 (b * (1 - x) / x - y3 * y4)
    (1 - y3 - y4) * (b / x ^ 2)

/-- The radial cut imposed by positivity of the original electron and photon parameters. -/
noncomputable def cornerLower (y3 y4 x : ℝ) : ℝ :=
  max (y3 * (1 - y3 - y4)) (y3 * y4 * x / (1 - x))

private theorem cornerTermDressed_smul (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    cornerTermDressed R outer μ ((t • w) 0) ((t • w) 1) ((t • w) 2) ((t • w) 3) ((t • w) 4) =
      (t ^ 5)⁻¹ * cornerTermDressed R outer μ (w 0) (w 1) (w 2) (w 3) (w 4) := by
  let o := w 0
  let y3 := w 1
  let y4 := w 2
  let a := w 3
  let b := w 4
  let W := if outer then a else b
  let H := if outer then b else a
  have hU := (gCU_pos (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)).ne'
  have hW : 0 < W := by cases outer; exact hw 4; exact hw 3
  have eE : gCE (t * o) (t * y3) (t * y4) (t * a) (t * b) = t * gCE o y3 y4 a b := by
    unfold gCE
    rw [gCEn_smul, gCU_smul]
    field_simp [ht.ne']
  have eW : (if outer then t * a else t * b) = t * W := by cases outer <;> rfl
  have eH : (if outer then t * b else t * a) = t * H := by cases outer <;> rfl
  have es : (t * gCE o y3 y4 a b + μ * (t * H)) / (t * W) = (gCE o y3 y4 a b + μ * H) / W := by
    field_simp [ht.ne', hW.ne']
  simp only [cornerTermDressed, Pi.smul_apply, smul_eq_mul]
  change t * o * (-(gCW (t * o) (t * y3) (t * y4) (t * b) *
      gCM1 (t * o) (t * o / 2) (t * y3) (t * y4) (t * a) (t * b) /
        (2 * gCU (t * o) (t * y3) (t * y4) (t * a) (t * b) ^ 6) /
        (if outer then t * a else t * b) ^ 2) * deriv R _ -
      gCM2 (t * o) (t * o / 2) (t * y3) (t * y4) (t * a) (t * b) /
        (2 * gCU (t * o) (t * y3) (t * y4) (t * a) (t * b) ^ 5) /
        (if outer then t * a else t * b) * R _) = _
  rw [eE, eW, eH, es, gCU_smul, gCW_smul, show t * o / 2 = t * (o / 2) by ring,
    gCM1_smul, gCM2_smul]
  change _ = (t ^ 5)⁻¹ * (o * (-(gCW o y3 y4 b * gCM1 o (o / 2) y3 y4 a b /
      (2 * gCU o y3 y4 a b ^ 6) / W ^ 2) * deriv R ((gCE o y3 y4 a b + μ * H) / W) -
      gCM2 o (o / 2) y3 y4 a b / (2 * gCU o y3 y4 a b ^ 5) / W *
        R ((gCE o y3 y4 a b + μ * H) / W)))
  change gCU o y3 y4 a b ≠ 0 at hU
  field_simp [ht.ne', hU, hW.ne']

private theorem corner_prefactor (g : ℝ) (hg : g ≠ 0) :
    π ^ 4 / (4 * g) * (((g : ℂ) ^ 2 / kConst).im / g) = 1 := by
  have hk : kConst = -((π ^ 4 / 4 : ℝ) : ℂ) * Complex.I := by
    rw [kConst, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    push_cast
    ring
  have e : (g : ℂ) ^ 2 / kConst = ((g ^ 2 / (π ^ 4 / 4) : ℝ) : ℂ) * Complex.I := by
    rw [hk]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring
  rw [e]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    zero_mul, add_zero]
  field_simp [Real.pi_ne_zero, hg]

private theorem uBDT_corner_eq_integral_cornerDressedFrame (P : Params) (he : P.e ≠ 0)
    (hm : 0 < P.m) (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let f := fun w : Fin 4 → ℝ =>
      cornerTermDressed R outer (a ^ 2) (w 0) (w 1) (w 2) (w 3) (1 - (w 1 + w 2)) -
        cornerTermDressed R outer (b ^ 2) (w 0) (w 1) (w 2) (w 3) (1 - (w 1 + w 2))
    IntegrableOn f (cwSet innerSet) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ w in cwSet innerSet, f w := by
  intro i a b R f
  let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
  let g := b ^ 2 - a ^ 2
  let k := ((g : ℂ) ^ 2 / kConst).im
  let F := fun w : Fin 5 → ℝ =>
    cornerTermDressed R outer (a ^ 2) (w 0) (w 1) (w 2) (w 3) (w 4) -
      cornerTermDressed R outer (b ^ 2) (w 0) (w 1) (w 2) (w 3) (w 4)
  have ha : 0 < a := div_pos hp hm
  have hab : a < b := div_lt_div_of_pos_right hpq hm
  have hab2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
  obtain ⟨hI, hEq⟩ :=
    uBDT_corner_eq_integral_cornerPhotonPF P he hm mirror outer hp hpq hT hpT hqT
  have hPoint (w : Fin 5 → ℝ) (hw : ∀ j, 0 < w j) :
      π ^ 4 / (4 * g) * cornerPhotonPF N outer w (a ^ 2) (b ^ 2) T = F w := by
    rw [cornerPhotonPF_eq_vpPhotonT N outer ha (ha.trans hab) hT.le hab2.ne hpT hqT hw]
    calc
      _ = (π ^ 4 / (4 * g) * (k / g)) * F w := by
        simp only [massDividedDifference, F, cornerTermDressed, cornerSplitCoef1, cornerSplitCoef2]
        ring
      _ = F w := by rw [corner_prefactor g (sub_ne_zero.mpr hab2.ne'), one_mul]
  have e : (fun x => π ^ 4 / (4 * g) *
      cornerPhotonPF N outer (simplexPoint x) (a ^ 2) (b ^ 2) T) =ᵐ[
        volume.restrict (simplexSet 4)] fun x => F (simplexPoint x) := by
    filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with x hx
    exact hPoint _ hx
  have hF : ∀ w : Fin 5 → ℝ, (∀ j, 0 < w j) → ∀ t : ℝ, 0 < t →
      F (t • w) = (t ^ 5)⁻¹ • F w := by
    intro w hw t ht
    simp only [F, cornerTermDressed_smul _ _ _ hw ht, smul_eq_mul, mul_sub]
  have eI := (integrableOn_simplex_chengWuSet_iff (by decide) innerSet F hF).mp (hI.congr e)
  have eEq := integral_simplex_chengWuSet (by decide) innerSet F hF
  simp only [sum_innerSet] at eI eEq
  refine ⟨eI, ?_⟩
  rw [hEq, integral_congr_ae e, eEq]
  rfl

private theorem measurable_cornerDressedSlice (R : ℝ → ℝ) (hR : Measurable R)
    (outer : Bool) (μ y3 y4 : ℝ) :
    Measurable (uncurry fun o a => cornerTermDressed R outer μ o y3 y4 a (1 - (y3 + y4))) := by
  change Measurable fun p : ℝ × ℝ => cornerTermDressed R outer μ p.1 y3 y4 p.2 (1 - (y3 + y4))
  cases outer <;>
    simp only [cornerTermDressed, Bool.false_eq_true, ite_false, ite_true, gCE, gCEn, gCU, gCW,
      gCM1, gCM2, cpM1pa, cpM1pb, cpM1pc, cpM1pd, cpM2pa, cpM2pb, cpM2pc, cpM2pd] <;> fun_prop

private theorem cornerDressedRadial_transport
    {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f (cwSet innerSet))
    {R : ℝ → ℝ} (hR : Measurable R) (outer : Bool) (A B : ℝ)
    (hf' : ∀ o y3 y4 a, f ![o, y3, y4, a] =
      cornerTermDressed R outer A o y3 y4 a (1 - (y3 + y4)) -
        cornerTermDressed R outer B o y3 y4 a (1 - (y3 + y4))) :
    let g := fun (y : ℝ × ℝ) x r =>
      cornerDressedRadial R outer A y.1 y.2 x r - cornerDressedRadial R outer B y.1 y.2 x r
    let l := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
    (∀ᵐ y ∂volume.restrict innerTriangle,
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, l y x) innerTriangle ∧
    (∫ w in cwSet innerSet, f w) = ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, l y x := by
  intro g l
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmp := measurePreserving_splitInner.symm
  have hI := (hmp.integrableOn_comp_preimage splitInner.symm.measurableEmbedding).mpr hf
  rw [preimage_splitInner_symm, IntegrableOn,
    ← Measure.prod_restrict, ← Measure.prod_restrict] at hI
  change Integrable (fun q => f (splitInner.symm q))
    ((volume.restrict innerTriangle).prod (μ.prod μ)) at hI
  have hslice : ∀ᵐ y ∂volume.restrict innerTriangle,
      ((∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
      (∫ o in Ioi (0 : ℝ), ∫ a in Ioi (0 : ℝ), f ![o, y.1, y.2, a]) =
        ∫ x in Ioo (0 : ℝ) 1, l y x := by
    filter_upwards [hI.prod_right_ae, ae_restrict_mem measurableSet_innerTriangle] with y hi hy
    obtain ⟨h3, h4, hY⟩ := hy
    let S := fun o a => f ![o, y.1, y.2, a]
    let c := y.1 * (1 - (y.1 + y.2))
    let e := y.1 * y.2
    have hc : 0 < c := mul_pos h3 (sub_pos.mpr hY)
    have he : 0 < e := mul_pos h3 h4
    have hS : Measurable (uncurry S) := by
      change Measurable fun p : ℝ × ℝ => f ![p.1, y.1, y.2, p.2]
      simp only [hf']
      exact (measurable_cornerDressedSlice R hR outer A y.1 y.2).sub
        (measurable_cornerDressedSlice R hR outer B y.1 y.2)
    have hSi : Integrable (uncurry S) (μ.prod μ) := by
      change Integrable (fun p : ℝ × ℝ => f ![p.1, y.1, y.2, p.2]) (μ.prod μ)
      simpa only [splitInner_symm_apply] using hi
    have hSub := integrable_substH hc he hS hSi
    obtain ⟨_, hSwap⟩ := integral_substB_swap hc he hS hSi
    have eB (x r : ℝ) :
        substB S c e x r = g y x (r + cornerLower y.1 y.2 x) := by
      have eC : c = y.1 * (1 - y.1 - y.2) := by dsimp [c]; ring
      have eL : betaG c e x = cornerLower y.1 y.2 x := by rw [betaG, cornerLower, eC]
      simp only [substB, S, hf', g, cornerDressedRadial, eL]
      rw [eC]
      rw [show 1 - (y.1 + y.2) = 1 - y.1 - y.2 by ring]
      rw [show r + (cornerLower y.1 y.2 x - y.1 * (1 - y.1 - y.2)) =
        r + cornerLower y.1 y.2 x - y.1 * (1 - y.1 - y.2) by ring, sub_mul]
    have hL (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        (∫ o in Ioi (0 : ℝ), substH S c e o x) = l y x := by
      change _ = ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
      rw [integral_substH_eq_substB hx, integral_Ioi_shift (g y x) (cornerLower y.1 y.2 x)]
      simp only [eB]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · filter_upwards [hSub.prod_left_ae, ae_restrict_mem measurableSet_Ioo] with x hx hi
      apply (integrableOn_Ioi_shift_iff _ _).mpr
      simp_rw [← eB]
      exact (integrableOn_substH_iff_substB hi).mp hx
    · refine hSub.integral_prod_right.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hL x hx
    · change (∫ o in Ioi (0 : ℝ), ∫ a in Ioi (0 : ℝ), S o a) = _
      rw [hSwap]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      change _ = ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
      rw [integral_Ioi_shift (g y x) (cornerLower y.1 y.2 x)]
      simp only [eB]
  refine ⟨hslice.mono (fun _ hy => hy.1), ?_, ?_⟩
  · refine hI.integral_prod_left.congr ?_
    filter_upwards [hslice, hI.prod_right_ae] with y hy hi
    rw [integral_prod _ hi]
    simpa only [splitInner_symm_apply] using hy.2
  · rw [integral_cwSet_innerSet hf]
    exact integral_congr_ae (hslice.mono fun _ hy => hy.2)

/-- The normalized corner placements as dressed radial integrals, with the integrability
of the outer integral and almost every inner slice. -/
theorem uBDT_corner_radial_integrable (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let g := fun (y : ℝ × ℝ) x r =>
      cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
        cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r
    let l := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
    (∀ᵐ y ∂volume.restrict innerTriangle,
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, l y x) innerTriangle ∧
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
      ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, l y x := by
  intro i a b R g l
  have hR : Measurable R := (measurable_vpPhotonT 1 a b).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hEq⟩ := uBDT_corner_eq_integral_cornerDressedFrame P he hm mirror outer hp hpq hT
    hpT hqT
  obtain ⟨hsl, hout, hrad⟩ := cornerDressedRadial_transport hi hR outer (a ^ 2) (b ^ 2)
    (fun _ _ _ _ => rfl)
  exact ⟨hsl, hout, hEq.trans hrad⟩

/-- The normalized corner placement in the radial variables with the positive affine denominator. -/
theorem uBDT_corner_eq_integral_cornerDressedRadial (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
      ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, ∫ r in Ioi (cornerLower y.1 y.2 x),
        cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
          cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r :=
  (uBDT_corner_radial_integrable P he hm mirror outer hp hpq hT hpT hqT).2.2

/-- The squared-denominator coefficient after the radial substitution. -/
noncomputable def cornerRadialCoeff2 (y3 y4 x r : ℝ) : ℝ :=
  let v := cornerG y3 y4 / r
  x * (1 - v) * (cornerP1 x y3 y4 + cornerQ x y3 * v) / 4

/-- The simple-denominator coefficient after the radial substitution. -/
noncomputable def cornerRadialCoeff1 (y3 y4 x r : ℝ) : ℝ :=
  let v := cornerG y3 y4 / r
  (1 - v) * (cornerC0 x - x * (cornerP2 x y3 y4 - cornerR x y3 * v) / (4 * r))

/-- The radius cut gives positive original group widths and a positive radius. -/
theorem corner_radial_widths {y3 y4 x r : ℝ} (h3 : 0 < y3)
    (hY : y3 + y4 < 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hr : cornerLower y3 y4 x < r) :
    0 < r ∧ 0 < r - cornerG y3 y4 ∧ 0 < r * (1 - x) / x - y3 * y4 := by
  have hd : 0 < 1 - y3 - y4 := by linarith
  have hg : 0 < y3 * (1 - y3 - y4) := mul_pos h3 hd
  have hgr : y3 * (1 - y3 - y4) < r := (le_max_left _ _).trans_lt hr
  have hxr : y3 * y4 * x / (1 - x) < r := (le_max_right _ _).trans_lt hr
  have hxt : 0 < 1 - x := sub_pos.mpr hx.2
  refine ⟨hg.trans hgr, sub_pos.mpr hgr, sub_pos.mpr ((lt_div_iff₀ hx.1).2 ?_)⟩
  exact (div_lt_iff₀ hxt).1 hxr

/-- The dressed coefficients in the positive radial domain, before any spectral estimates. -/
theorem cornerDressedRadial_eq_coefficients (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {y3 y4 x r : ℝ} (h3 : 0 < y3) (hY : y3 + y4 < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hr : cornerLower y3 y4 x < r) :
    let d := 1 - y3 - y4
    let a := r * (1 - x) / x - y3 * y4
    let W := if outer then a else d
    let H := if outer then d else a
    let s := ((y3 + y4) ^ 2 + r * x + μ * H) / W
    cornerDressedRadial R outer μ y3 y4 x r =
      -(cornerRadialCoeff2 y3 y4 x r / W ^ 2) * deriv R s +
        cornerRadialCoeff1 y3 y4 x r / W * R s := by
  intro d a W H s
  let o := r - cornerG y3 y4
  obtain ⟨hr', -, -⟩ := corner_radial_widths h3 hY hx hr
  have hU : gCU o y3 y4 a d = r / x := by
    change gCU o y3 y4 a (1 - y3 - y4) = _
    rw [gCU_frame]
    dsimp only [o, a, QED.TwoLoop.UnitSCLimit.cornerG]
    field_simp [hx.1.ne']
    ring
  have hV : gCE o y3 y4 a d = (y3 + y4) ^ 2 + r * x := by
    have hu : gCU o y3 y4 a (1 - y3 - y4) ≠ 0 := by
      change gCU o y3 y4 a d ≠ 0
      rw [hU]
      exact (div_pos hr' hx.1).ne'
    change gCE o y3 y4 a (1 - y3 - y4) = _
    rw [gCE_frame hu, ← gCU_frame, show o + y3 * (1 - y3 - y4) = r by
      unfold o QED.TwoLoop.UnitSCLimit.cornerG
      ring]
    change (y3 + y4) ^ 2 + r ^ 2 / gCU o y3 y4 a d = _
    rw [hU]
    field_simp [hx.1.ne', hr'.ne']
  let D := (y3 + y4) ^ 2 + r * x
  let J := r / x ^ 2
  let U := gCU o y3 y4 a d
  let F := gCW o y3 y4 d * gCM1 o (o / 2) y3 y4 a d / (2 * U ^ 6)
  let G := -gCM2 o (o / 2) y3 y4 a d / (2 * U ^ 5)
  let A := cornerRadialCoeff2 y3 y4 x r
  let B := cornerRadialCoeff1 y3 y4 x r
  have hd : 0 < d := by dsimp [d]; linarith
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr' hx.1)
  have he (ν : ℝ) (hν : 0 ≤ ν) : o * F * J + o * G * J * (D + ν * d) = A + B * (D + ν * d) := by
    have eD : (y3 + y4) ^ 2 + (1 - (y3 + y4)) * ν - 0 * (y3 * y4) +
        r * ((x ^ 2 + (1 - x) * 0) / x) = D + ν * d := by
      dsimp only [D, d]
      field_simp [hx.1.ne']
      ring
    have hpos : 0 < D + ν * d := add_pos_of_pos_of_nonneg hD (mul_nonneg hν hd.le)
    have h := cornerTerm_subst (μa := 0) (μb := ν) (y3 := y3) (y4 := y4) hr' hx
      (eD.symm ▸ hpos)
    rw [eD] at h
    change cornerTerm 0 ν o y3 y4 a d * J = _ at h
    have eA : x * (r - y3 * (1 - y3 - y4)) * (cornerP1 x y3 y4 * r +
        x * (2 - x) * (1 - 2 * y3) * (y3 * (1 - y3 - y4))) / (4 * r ^ 2) = A := by
      dsimp only [A, cornerRadialCoeff2, cornerQ, QED.TwoLoop.UnitSCLimit.cornerG]
      field_simp [hr'.ne']
    have eB : -(x * (r - y3 * (1 - y3 - y4)) * (2 * (x - 1) * r ^ 2 +
        cornerP2 x y3 y4 * r - 3 * x * (1 - 2 * y3) * (y3 * (1 - y3 - y4)))) /
        (4 * r ^ 3) = B := by
      dsimp only [B, cornerRadialCoeff1, cornerR, cornerC0, QED.TwoLoop.UnitSCLimit.cornerG]
      field_simp [hr'.ne']
      ring
    rw [eA, eB, cornerTerm, hV] at h
    simp only [zero_mul, add_zero] at h
    have e : o * (F / (D + ν * d) ^ 2 + G / (D + ν * d)) * J =
        A / (D + ν * d) ^ 2 + B / (D + ν * d) := by
      change o * (gCW o y3 y4 d * gCM1 o (o / 2) y3 y4 a d / (2 * U ^ 6) /
        (D + ν * d) ^ 2 + (-gCM2 o (o / 2) y3 y4 a d / (2 * U ^ 5)) /
        (D + ν * d)) * J = _
      simpa only [D, U, neg_div, sub_eq_add_neg, div_div] using h
    calc
      _ = (o * (F / (D + ν * d) ^ 2 + G / (D + ν * d)) * J) * (D + ν * d) ^ 2 := by
        field_simp [hpos.ne']
      _ = _ := by rw [e]; field_simp [hpos.ne']
  have h₀ := he 0 le_rfl
  have h₁ := he 1 zero_le_one
  simp only [zero_mul, one_mul, add_zero] at h₀ h₁
  have e₁ : o * G * J = B := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination h₁ - h₀
  have e₂ : o * F * J = A := by linarith only [h₀, congrArg (· * D) e₁]
  change o * (-(gCW o y3 y4 d * gCM1 o (o / 2) y3 y4 a d /
      (2 * gCU o y3 y4 a d ^ 6) / W ^ 2) * deriv R ((gCE o y3 y4 a d + μ * H) / W) -
      gCM2 o (o / 2) y3 y4 a d / (2 * gCU o y3 y4 a d ^ 5) / W *
        R ((gCE o y3 y4 a d + μ * H) / W)) * (r / x ^ 2) = _
  rw [hV]
  change o * (-(F / W ^ 2) * deriv R s -
    gCM2 o (o / 2) y3 y4 a d / (2 * U ^ 5) / W * R s) * J =
    -(A / W ^ 2) * deriv R s + B / W * R s
  rw [show gCM2 o (o / 2) y3 y4 a d / (2 * U ^ 5) = -G by simp only [G, neg_div, neg_neg]]
  rw [← e₂, ← e₁]
  ring

end QED.ChainProof.SetCRegDisp

end
