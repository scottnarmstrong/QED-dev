/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndPhotonFiber
public import QED.TwoLoop.UnitLCloseSubst
public import QED.ChainProof.SetCRegBndLadderCenter
public import QED.ChainProof.SetCRegBndLadderCt

/-!
# The dressed ladder in radial variables

The two normalized placements use the frame of equation (3.1) of
`docs/TWO-LOOP-UNITS.md`, with the dressed photon and its derivative.
The first radial masters yield the inner tail and the outer heavy logarithm.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace QED.ChainProof.SetCUnitM

open QED.WickModel QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.MassScaling (massScale)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCRegX (massDividedDifference)

/-- A ladder term at one ordinary squared mass, with a dressed second photon. -/
noncomputable def ladderDressedTerm (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    (w : Fin 4 → ℝ) : ℝ :=
  let U := gU (w 0) (w 1) (w 2) (w 3)
  let E := gE (w 0) (w 1) (w 2) (w 3)
  let W := if outer then w 2 else w 3
  let H := if outer then w 3 else w 2
  let s := (E + μ * H) / W
  w 0 * w 1 *
    (-(w 2 * gQ (w 0) (w 1) (w 2) (w 3) / (2 * U ^ 5) / W ^ 2) * deriv R s +
      w 2 * (9 * gc (w 1) (w 3) + ga (w 0) (w 1) (w 3)) / (2 * U ^ 4) / W * R s)

private theorem ladderDressedTerm_smul (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    ladderDressedTerm R outer μ (t • w) = (t ^ 4)⁻¹ * ladderDressedTerm R outer μ w := by
  let A := w 0
  let B := w 1
  let a := w 2
  let b := w 3
  let W := if outer then a else b
  let H := if outer then b else a
  have hU := gU_pos (hw 0) (hw 1) (hw 2) (hw 3)
  have hW : 0 < W := by cases outer <;> first | exact hw 2 | exact hw 3
  have eU : gU (t * A) (t * B) (t * a) (t * b) = t ^ 2 * gU A B a b := by
    unfold gU ga gS gc
    ring
  have eQ : gQ (t * A) (t * B) (t * a) (t * b) = t ^ 5 * gQ A B a b := by
    unfold gQ ga gS gc
    ring
  have eC : 9 * gc (t * B) (t * b) + ga (t * A) (t * B) (t * b) =
      t ^ 2 * (9 * gc B b + ga A B b) := by
    unfold ga gS gc
    ring
  have eW : (if outer then t * a else t * b) = t * W := by cases outer <;> rfl
  have eH : (if outer then t * b else t * a) = t * H := by cases outer <;> rfl
  have es : (t * gE A B a b + μ * (t * H)) / (t * W) =
      (gE A B a b + μ * H) / W := by
    field_simp [ht.ne', hW.ne']
  have eE := gE_smul (A := A) (B := B) (a := a) (b := b) ht hU.ne'
  simp only [ladderDressedTerm, Pi.smul_apply, smul_eq_mul]
  rw [eU, eQ, eC, eW, eH, eE, es]
  have hUn : gU A B a b ≠ 0 := hU.ne'
  change _ = (t ^ 4)⁻¹ * (A * B *
    (-(a * gQ A B a b / (2 * gU A B a b ^ 5) / W ^ 2) *
        deriv R ((gE A B a b + μ * H) / W) +
      a * (9 * gc B b + ga A B b) / (2 * gU A B a b ^ 4) / W *
        R ((gE A B a b + μ * H) / W)))
  field_simp [ht.ne', hUn, hW.ne']
  ring

private theorem ladder_prefactor (g : ℝ) (hg : g ≠ 0) :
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

/-- The normalized dressed ladder integral in the frame in which the inner
electron and photon parameters sum to one. -/
theorem uBDT_ladder_eq_integral_ladderDressedFrame (P : Params) (he : P.e ≠ 0)
    (hm : 0 < P.m) (outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if outer then 0 else 1
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let f := fun w : Fin 3 → ℝ =>
      ladderDressedTerm R outer (a ^ 2) (Fin.snoc w (1 - w 1)) -
        ladderDressedTerm R outer (b ^ 2) (Fin.snoc w (1 - w 1))
    IntegrableOn f (chengWuSet 1) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ w in chengWuSet (1 : Fin 3), f w := by
  intro i a b R f
  let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
  let g := b ^ 2 - a ^ 2
  let k := ((g : ℂ) ^ 2 / kConst).im
  let F := fun w => ladderDressedTerm R outer (a ^ 2) w - ladderDressedTerm R outer (b ^ 2) w
  have ha : 0 < a := div_pos hp hm
  have hab : a < b := div_lt_div_of_pos_right hpq hm
  have hab2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
  obtain ⟨hI, hEq⟩ := uBDT_ladder_eq_integral_ladderPhotonPF P he hm outer hp hpq hT hpT hqT
  have hPoint (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
      π ^ 4 / (4 * g) * ladderPhotonPF N outer w (a ^ 2) (b ^ 2) T = F w := by
    rw [ladderPhotonPF_eq_vpPhotonT N outer ha (ha.trans hab) hT.le hab2.ne hpT hqT hw]
    calc
      _ = (π ^ 4 / (4 * g) * (k / g)) * F w := by
        simp only [massDividedDifference, F, ladderDressedTerm]
        ring
      _ = F w := by rw [ladder_prefactor g (sub_ne_zero.mpr hab2.ne'), one_mul]
  have e : (fun x => π ^ 4 / (4 * g) *
      ladderPhotonPF N outer (simplexPoint x) (a ^ 2) (b ^ 2) T) =ᵐ[
        volume.restrict (simplexSet 3)] fun x => F (simplexPoint x) := by
    filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with x hx
    exact hPoint _ hx
  have hF : ∀ w : Fin 4 → ℝ, (∀ j, 0 < w j) → ∀ t : ℝ, 0 < t →
      F (t • w) = (t ^ 4)⁻¹ • F w := by
    intro w hw t ht
    simp only [F, ladderDressedTerm_smul _ _ _ hw ht, smul_eq_mul, mul_sub]
  refine ⟨(integrableOn_simplex_chengWu_iff (1 : Fin 3) F hF).mp (hI.congr e), ?_⟩
  rw [hEq, integral_congr_ae e, integral_simplex_chengWu (1 : Fin 3) F hF]

open QED.TwoLoop.UnitLLink

/-- The ladder integrand after setting the outer photon parameter to
`(z + Y*(1-Y))*(1-x)/x`, including the Jacobian. -/
noncomputable def ladderDressedRadial (R : ℝ → ℝ) (outer : Bool) (μ Y x z : ℝ) : ℝ :=
  let d := 1 - Y
  let c := Y * d
  let a := z + c
  let v := a * (1 - x) / x
  let W := if outer then v else d
  let H := if outer then d else v
  let s := (Y ^ 2 + a * x + μ * H) / W
  let P := Y * x * (1 - x) / 2
  let r := c / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  P / W * (1 + 8 * r - 9 * r ^ 2) * R s - P / W ^ 2 * (Q * (1 - r)) * deriv R s

private theorem ladder_radial_coefficients {a c Y x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    let v := a * (1 - x) / x
    let U := a / x
    let j := a / x ^ 2
    let P := Y * x * (1 - x) / 2
    let Q := (3 * Y - 2) * a ^ 2 + (4 * Y - Y ^ 2 - 2) * a * v - 2 * c * v ^ 2
    let q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
    (a - c) * Y * (v * (9 * c + a) / (2 * U ^ 4)) * j =
      P * (1 + 8 * (c / a) - 9 * (c / a) ^ 2) ∧
    (a - c) * Y * (v * Q / (2 * U ^ 5)) * j = P * (q * (1 - c / a)) := by
  dsimp only
  constructor
  · field_simp [ha, hx]
    ring
  · field_simp [ha, hx]

private theorem substT_ladderDressedTerm (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    substT (fun A v => ladderDressedTerm R outer μ ![A, Y, v, 1 - Y])
        (Y * (1 - Y)) z x = ladderDressedRadial R outer μ Y x z := by
  let d := 1 - Y
  let c := Y * d
  let a := z + c
  let v := a * (1 - x) / x
  let W := if outer then v else d
  let H := if outer then d else v
  have hYd : 0 < d := sub_pos.mpr hY.2
  have ha : 0 < a := add_pos hz (mul_pos hY.1 hYd)
  have ev : a + v = a / x := by
    dsimp only [v]
    field_simp [hx.1.ne']
    ring
  have eU : gU z Y v d = a / x := by
    rw [← ev]
    unfold gU ga gc gS
    dsimp only [a, c, d]
    ring
  have eE : gE z Y v d = Y ^ 2 + a * x := by
    rw [gE, eU]
    have hga : ga z Y d = a := by unfold ga gc gS; dsimp only [a, c, d]; ring
    rw [hga]
    field_simp [ha.ne', hx.1.ne']
    dsimp only [v]
    field_simp [hx.1.ne']
    dsimp only [a, c, d]
    ring
  have eC : 9 * gc Y d + ga z Y d = 9 * c + a := by
    unfold ga gS gc
    dsimp only [a, c, d]
    ring
  have eQ : gQ z Y v d =
      (3 * Y - 2) * a ^ 2 + (4 * Y - Y ^ 2 - 2) * a * v - 2 * c * v ^ 2 := by
    unfold gQ ga gS gc
    dsimp only [a, c, d]
    ring
  let P := Y * x * (1 - x) / 2
  let q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let Q := (3 * Y - 2) * a ^ 2 + (4 * Y - Y ^ 2 - 2) * a * v - 2 * c * v ^ 2
  let s := (Y ^ 2 + a * x + μ * H) / W
  let j := a / x ^ 2
  change z * Y * (-(v * gQ z Y v d / (2 * gU z Y v d ^ 5) / W ^ 2) *
      deriv R ((gE z Y v d + μ * H) / W) +
      v * (9 * gc Y d + ga z Y d) / (2 * gU z Y v d ^ 4) / W *
        R ((gE z Y v d + μ * H) / W)) * j =
    P / W * (1 + 8 * (c / a) - 9 * (c / a) ^ 2) * R s -
      P / W ^ 2 * (q * (1 - c / a)) * deriv R s
  rw [eU, eQ, eC, eE]
  obtain ⟨e₁, e₂⟩ := ladder_radial_coefficients (c := c) (Y := Y) ha.ne' hx.1.ne'
  change (a - c) * Y * (v * (9 * c + a) / (2 * (a / x) ^ 4)) * j = _ at e₁
  change (a - c) * Y * (v * Q / (2 * (a / x) ^ 5)) * j = _ at e₂
  have ez : a - c = z := add_sub_cancel_right z c
  rw [ez] at e₁ e₂
  change z * Y * (-(v * Q / (2 * (a / x) ^ 5) / W ^ 2) * deriv R s +
    v * (9 * c + a) / (2 * (a / x) ^ 4) / W * R s) * j = _
  calc
    _ = (z * Y * (v * (9 * c + a) / (2 * (a / x) ^ 4)) * j) * (R s / W) -
        (z * Y * (v * Q / (2 * (a / x) ^ 5)) * j) * (deriv R s / W ^ 2) := by ring
    _ = _ := by rw [e₁, e₂]; ring

/-- Both normalized ladder placements after the radial substitution,
with the ordinary photon difference kept under the integral. -/
theorem uBDT_ladder_eq_integral_ladderDressedRadial (P : Params) (he : P.e ≠ 0)
    (hm : 0 < P.m) (outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if outer then 0 else 1
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R outer (a ^ 2) Y x z -
          ladderDressedRadial R outer (b ^ 2) Y x z := by
  intro i a b R
  let F := fun Y A v =>
    ladderDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y] -
      ladderDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y]
  obtain ⟨hI, hEq⟩ :=
    uBDT_ladder_eq_integral_ladderDressedFrame P he hm outer hp hpq hT hpT hqT
  rw [hEq, integral_chengWuSet_one hI]
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ A in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F Y A v) = _
  have hSplit := measurePreserving_splitOne.symm
  have hInt := (hSplit.integrableOn_comp_preimage splitOne.symm.measurableEmbedding).mpr hI
  rw [preimage_splitOne_symm] at hInt
  have hProd : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine hInt.congr (ae_of_all _ fun p => ?_)
    rw [Function.comp_apply, splitOne_symm_apply]
    rfl
  refine integral_congr_ae ?_
  filter_upwards [hProd.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with Y hYI hY
  have hR : Measurable R := (measurable_vpPhotonT 1 a b).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hF : Measurable (Function.uncurry (F Y)) := by
    unfold Function.uncurry F ladderDressedTerm
    simp only [show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 0 = A from
        fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 1 = Y from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 2 = v from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 3 = 1 - Y from fun _ _ => rfl]
    unfold gE gQ gU ga gS gc
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  rw [(integral_subst_swap (mul_pos hY.1 (sub_pos.mpr hY.2)) hF hYI).2]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  calc
    _ = substT (fun A v => ladderDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x -
        substT (fun A v => ladderDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x := by simp only [substT, F, sub_mul]
    _ = _ := by rw [substT_ladderDressedTerm R outer (a ^ 2) hY hx hz,
      substT_ladderDressedTerm R outer (b ^ 2) hY hx hz]

private theorem ladderInnerMass_div_ge (la : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  rw [le_div_iff₀ hx.1, ladderInnerMass]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg la)]

private theorem ladderInner_integral_radial {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let L := ladderLeadingWeight la Y x * photonTail R (ladderLeadingShift la Y x)
    let S := Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) * R (shellArg 1 Y)
    let f := ladderDressedRadial R false (la ^ 2) Y x
    IntegrableOn f (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), f z) = L + ladderInnerCenteredRemainder p q T la Y x - S := by
  intro R L S f
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let A := ladderLeadingShift la Y x
  let Co := (Y * x * (1 - x) / 2) / d
  let l := fun z : ℝ => Co * R ((Y ^ 2 + (z + c) * h) / d)
  let r := ladderInnerRadialRemainder p q T la Y x
  have hd := sub_pos.mpr hY.2
  have hh := hx.1.trans_le (ladderInnerMass_div_ge la hx)
  have hA : 0 ≤ A := add_nonneg (shellArg_nonneg 1 (Ioo_subset_Icc_self hY))
    (mul_nonneg hY.1.le hh.le)
  have e (z : ℝ) : (Y ^ 2 + (z + c) * h) / d = A + (h / d) * z := by
    dsimp only [A, ladderLeadingShift, c, shellArg, QED.TwoLoop.UnitVPLink.photonVar]
    rw [one_pow, one_mul]
    change (Y ^ 2 + (z + Y * d) * h) / d = Y ^ 2 / d + Y * h + h / d * z
    field_simp [show d ≠ 0 from hd.ne']
    ring
  have hl : IntegrableOn l (Ioi 0) := by
    refine Integrable.const_mul ?_ Co
    simp only [e]
    exact (integrableOn_Ioi_comp_mul_left_iff (fun z => R (A + z)) 0 (div_pos hh hd)).2
      (by simpa only [mul_zero] using
        integrableOn_vpPhotonT_shift hp (hp.trans_le hpq) hT one_pos hA)
  have hr := (abs_integral_ladderInnerRadialRemainder_add_shell_le la hp hpq hT hY hx).1
  have eF (z : ℝ) : f z = l z + r z := by
    have es : Y ^ 2 + (z + c) * x + la ^ 2 * ((z + c) * (1 - x) / x) =
        Y ^ 2 + (z + c) * h := by
      dsimp only [h, ladderInnerMass]
      rw [one_pow, mul_one]
      field_simp [hx.1.ne']
      ring
    simp only [f, l, r, ladderDressedRadial, ladderInnerRadialRemainder,
      Bool.false_eq_true, ↓reduceIte]
    rw [es]
    dsimp only [Co, d, c]
    ring
  have ef : f = fun z => l z + r z := funext eF
  rw [ef]
  refine ⟨hl.add hr, ?_⟩
  rw [integral_add hl hr, integral_ladderLeading_radial R la hY hx]
  change L + (∫ z in Ioi (0 : ℝ), r z) = L + ((_ : ℝ) + S) - S
  ring

private theorem integrableOn_ladderInnerCentered_slice {p q T Y : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) :
    IntegrableOn (ladderInnerCenteredRemainder p q T la Y) (Ioo 0 1) := by
  let C := 17 / (2 * √T) + 6 / (√(1 - Y) * √T) +
    3 / T * (1 + Y * (1 - Y) * (-Real.log (1 - Y)))
  let b := 3 / T * (Y * (1 - Y))
  let f := ladderInnerCenteredRemainder p q T la Y
  let g := fun x : ℝ => C + b * (-Real.log x)
  have hlog : IntegrableOn (fun x : ℝ => -Real.log x) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'.neg
  have hg : IntegrableOn g (Ioo 0 1) :=
    (integrableOn_const (by simp)).add (hlog.const_mul b)
  have hR : Measurable (vpPhotonT 1 p q T) := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv (vpPhotonT 1 p q T)
  have hRad : Measurable (fun u : ℝ × ℝ => ladderInnerRadialRemainder p q T la Y u.1 u.2) := by
    unfold ladderInnerRadialRemainder ladderInnerMass
    dsimp only
    fun_prop
  have hf : Measurable f := by
    unfold f ladderInnerCenteredRemainder ladderInnerMass
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable.add (by fun_prop)
  refine hg.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_integral_ladderInnerRadialRemainder_add_shell_le la hp hpq hT hY hx).2.trans_eq ?_
  dsimp only [C, b, g]
  ring

private theorem ladderInner_leading_integrable {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    let f := fun Y x => ladderLeadingWeight la Y x *
      photonTail (vpPhotonT 1 p q T) (ladderLeadingShift la Y x)
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) := by
  intro f
  let B := photonK p q / T * π / 2
  have hm : Measurable fun u : ℝ × ℝ => f u.1 u.2 := by
    have hW : Measurable (fun u : ℝ × ℝ => ladderLeadingWeight la u.1 u.2) := by
      unfold ladderLeadingWeight ladderInnerMass
      fun_prop
    have hA : Measurable (fun u : ℝ × ℝ => ladderLeadingShift la u.1 u.2) := by
      unfold ladderLeadingShift ladderInnerMass
      exact ((measurable_shellArg 1).comp measurable_fst).add (by fun_prop)
    exact hW.mul ((measurable_photonTail_vp 1 p q).comp (measurable_const.prodMk hA))
  have hb {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖f Y x‖ ≤ B := by
    have hh := ladderInnerMass_div_ge la hx
    have hM : 0 < ladderInnerMass 1 la x := by
      simpa using (lt_div_iff₀ hx.1).1 (hx.1.trans_le hh)
    have hW₀ : 0 ≤ ladderLeadingWeight la Y x := by
      unfold ladderLeadingWeight
      positivity [hY.1, sub_nonneg.mpr hx.2.le]
    have hW₁ : ladderLeadingWeight la Y x ≤ 1 / 2 := by
      have hM' : x ^ 2 ≤ ladderInnerMass 1 la x := by
        simpa only [pow_two] using (le_div_iff₀ hx.1).1 hh
      have hW : x ^ 2 * (1 - x) ≤ ladderInnerMass 1 la x :=
        (mul_le_of_le_one_right (sq_nonneg x) (sub_le_self 1 hx.1.le)).trans hM'
      unfold ladderLeadingWeight
      calc
        _ ≤ Y / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM).2 hW)
          (by positivity [hY.1])
        _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right hY.2.le (by norm_num)
    have hA : 0 ≤ ladderLeadingShift la Y x :=
      add_nonneg (shellArg_nonneg 1 (Ioo_subset_Icc_self hY))
        (mul_nonneg hY.1.le (hx.1.le.trans hh))
    have hTail := photonTail_nonneg hp (hp.trans_le hpq) hT one_pos hA
    have hTail' : photonTail (vpPhotonT 1 p q T) (ladderLeadingShift la Y x) ≤
        photonK p q / T * π := by
      simpa only [one_pow, mul_one] using photonTail_le hp (hp.trans_le hpq) hT one_pos hA
    change ‖ladderLeadingWeight la Y x * _‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hW₀ hTail)]
    exact (mul_le_mul hW₁ hTail' hTail (by norm_num)).trans_eq (by unfold B; ring)
  have hI (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := B) (by simp)
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb hY hx
  refine ⟨hI, Measure.integrableOn_of_bounded (M := B) (by simp)
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
  refine (norm_integral_le_of_norm_le (g := fun _ : ℝ => B)
    (integrableOn_const (by simp)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb hY hx
  · simp

private theorem ladderInner_shell_integrable {p q T : ℝ} {la : ℝ} (hla : 0 < la)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    let f := fun Y x => Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
      vpPhotonT 1 p q T (shellArg 1 Y)
    (∀ Y, IntegrableOn (f Y) (Ioo (0 : ℝ) 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) := by
  intro f
  let A := fun Y => Y ^ 2 * vpPhotonT 1 p q T (shellArg 1 Y)
  let B := fun x => x * (1 - x) ^ 3 / ladderInnerMass 1 la x
  have e (Y x : ℝ) : f Y x = A Y * B x := by
    simp only [f, A, B, div_div_eq_mul_div]
    ring
  have hB : IntegrableOn B (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    have hNum : ContinuousOn (fun x : ℝ => x * (1 - x) ^ 3) (Icc 0 1) := by fun_prop
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hNum.div (continuousOn_ladderInnerMass la) fun x hx =>
        (ladderInnerMass_pos one_pos hla hx).ne')
  have hA : IntegrableOn A (Ioo 0 1) := by
    have hm : Measurable A := (measurable_id.pow_const (2 : ℕ)).mul
      ((measurable_vpPhotonT 1 p q).comp (measurable_const.prodMk (measurable_shellArg 1)))
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    have hArg := shellArg_nonneg 1 (Ioo_subset_Icc_self hY)
    have hR := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hArg
    have hR' := vpPhotonT_le_single one_pos hp hpq hT hArg
    rw [one_pow, mul_one] at hR'
    rw [show A Y = Y ^ 2 * _ by rfl, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    exact (mul_le_of_le_one_left hR (pow_le_one₀ hY.1.le hY.2.le)).trans
      (hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hArg)))
  have ef : f = fun Y x => A Y * B x := funext fun Y => funext (e Y)
  rw [ef]
  refine ⟨fun Y => hB.const_mul (A Y), ?_⟩
  simp_rw [integral_const_mul]
  exact hA.mul_const _

private theorem ladderInner_integral_split {p q T : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 1 ≤ T) {la : ℝ} (hla : 0 < la) :
    let R := vpPhotonT 1 p q T
    let J := fun Y x => ∫ z in Ioi (0 : ℝ), ladderDressedRadial R false (la ^ 2) Y x z
    let E := fun Y => ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder p q T la Y x
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (p ^ 2) (q ^ 2) x
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (J Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J Y x) (Ioo 0 1) ∧
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J Y x) =
        ladderInnerLeading R la + (∫ Y in Ioo (0 : ℝ) 1, E Y) - outerSoftJ la * F := by
  intro R J E F
  let L := fun Y x => ladderLeadingWeight la Y x * photonTail R (ladderLeadingShift la Y x)
  let S := fun Y x => Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) * R (shellArg 1 Y)
  let C := ladderInnerCenteredRemainder p q T la
  have hpos := zero_lt_one.trans_le hT
  obtain ⟨hLi, hL⟩ := ladderInner_leading_integrable la hp hpq hpos
  obtain ⟨hSi, hS⟩ := ladderInner_shell_integrable hla hp hpq hpos
  have hCi Y hY := integrableOn_ladderInnerCentered_slice la hp hpq hpos (Y := Y) hY
  have hC := (abs_integral_ladderInnerCenteredRemainder_le la hp hpq hT).1
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, L Y x) (Ioo 0 1) at hL
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, S Y x) (Ioo 0 1) at hS
  change IntegrableOn E (Ioo 0 1) at hC
  have hX (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      J Y =ᵐ[volume.restrict (Ioo 0 1)] fun x => L Y x + C Y x - S Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ladderInner_integral_radial la hp hpq hpos hY hx).2
  have hY : (fun Y => ∫ x in Ioo (0 : ℝ) 1, J Y x) =ᵐ[volume.restrict (Ioo 0 1)]
      fun Y => (∫ x in Ioo (0 : ℝ) 1, L Y x) + E Y - ∫ x in Ioo (0 : ℝ) 1, S Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [integral_congr_ae (hX Y hY)]
    exact (integral_sub ((hLi Y hY).add (hCi Y hY)) (hSi Y)).trans
      (congrArg (· - ∫ x in Ioo (0 : ℝ) 1, S Y x) (integral_add (hLi Y hY) (hCi Y hY)))
  refine ⟨fun Y hY => (((hLi Y hY).add (hCi Y hY)).sub (hSi Y)).congr (hX Y hY).symm,
    ((hL.add hC).sub hS).congr hY.symm, ?_⟩
  rw [integral_congr_ae hY]
  have eI : (∫ Y in Ioo (0 : ℝ) 1,
      (∫ x in Ioo (0 : ℝ) 1, L Y x) + E Y - ∫ x in Ioo (0 : ℝ) 1, S Y x) =
      ((∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, L Y x) + ∫ Y in Ioo (0 : ℝ) 1, E Y) -
        ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x :=
    (integral_sub (hL.add hC) hS).trans
      (congrArg (· - ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x) (integral_add hL hC))
  rw [eI]
  have eL : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, L Y x) =
      ladderInnerLeading R la := by
    unfold ladderInnerLeading
    simp only [L, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have eS : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x) = outerSoftJ la * F := by
    simpa only [S, F, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      using integral_integral_ladderInnerShell p q T la
  rw [eL, eS]

/-- The actual inner ladder placement splits into its first radial master,
its shell-centered remainder, and the common dressed Pauli integral. -/
theorem uBDT_ladder_inner_eq_centered (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let E := fun la =>
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder a b T la Y x
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (a ^ 2) (b ^ 2) x
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 1 p q T).re =
      ladderInnerLeading R a - ladderInnerLeading R b + (E a - E b) -
        (outerSoftJ a - outerSoftJ b) * F := by
  intro a b R E F
  have ha := div_pos hp hm
  have hab := div_lt_div_of_pos_right hpq hm
  have hb := ha.trans hab
  have hpos := zero_lt_one.trans_le hT
  let J := fun la Y x => ∫ z in Ioi (0 : ℝ), ladderDressedRadial R false (la ^ 2) Y x z
  have hEq := uBDT_ladder_eq_integral_ladderDressedRadial P he hm false hp hpq hpos hpT hqT
  change _ =
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R false (a ^ 2) Y x z - ladderDressedRadial R false (b ^ 2) Y x z) at hEq
  simp only [Bool.false_eq_true, ↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨haXi, haYi, ea⟩ := ladderInner_integral_split ha hab.le hT ha
  obtain ⟨hbXi, hbYi, eb⟩ := ladderInner_integral_split ha hab.le hT hb
  have e : (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R false (a ^ 2) Y x z - ladderDressedRadial R false (b ^ 2) Y x z) =ᵐ[
        volume.restrict (Ioo 0 1)] fun Y =>
          (∫ x in Ioo (0 : ℝ) 1, J a Y x) - ∫ x in Ioo (0 : ℝ) 1, J b Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [← integral_sub (haXi Y hY) (hbXi Y hY)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact integral_sub (ladderInner_integral_radial a ha hab.le hpos hY hx).1
      (ladderInner_integral_radial b ha hab.le hpos hY hx).1
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J a Y x) (Ioo 0 1) at haYi
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J b Y x) (Ioo 0 1) at hbYi
  rw [integral_congr_ae e, integral_sub haYi hbYi]
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J a Y x) = _ at ea
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J b Y x) = _ at eb
  rw [ea, eb]
  ring

/-- The inner placement and actual charge term, centered by the
dressed-photon tail and the heavy logarithm. -/
theorem abs_uBDT_ladder_inner_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 1 p q T).re -
      (oneLoopF2 1 a - oneLoopF2 1 b) / 4 * photonTail R 0 +
      (ladderDeltaOne 1 a b + Real.log b / 2) * F| ≤ 67 / √T := by
  intro a b R F
  rw [uBDT_ladder_inner_eq_centered P he hm hp hpq hT hpT hqT]
  convert abs_ladderInner_centered_onShell_le (div_pos hp hm) hpa hqb hT using 1
  congr 1
  ring

end QED.ChainProof.SetCUnitM


namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink

private theorem outerRadial_change {R : ℝ → ℝ} {s A B c : ℝ} (hc : 0 < c)
    {z : ℝ} (hz : z ∈ Ioo 0 1) :
    let f := fun u => (R s - R (s + u)) / u
    let r := c * (1 - z) / z + c
    ((R (s + A / r) - R (s + B / r)) / r) * (c / z ^ 2) =
      (B / c) * f ((B / c) * z) - (A / c) * f ((A / c) * z) := by
  intro f r
  have h (t : ℝ) : t / r = (t / c) * z := by
    dsimp only [r]
    have e : c * (1 - z) / z + c = c / z := by
      field_simp [hz.1.ne']
      ring
    rw [e, div_div_eq_mul_div]
    ring
  have hr : r = c / z := by
    dsimp only [r]
    field_simp [hz.1.ne']
    ring
  rw [h A, h B, hr]
  have aux (l u v : ℝ) : l * ((u - v) / (l * z)) = (u - v) / z ∨ l = 0 := by
    by_cases hl : l = 0
    · exact Or.inr hl
    · exact Or.inl (by field_simp [hl, hz.1.ne'])
  have e (l : ℝ) : l * f (l * z) = (R s - R (s + l * z)) / z := by
    rcases aux l (R s) (R (s + l * z)) with h | h
    · exact h
    · simp [h]
  rw [e, e]
  field_simp [hc.ne', hz.1.ne']
  ring

/-- The reciprocal radial variable turns the difference into a finite
integral between the two ordinary photon endpoints. -/
theorem integral_ladderOuterLeading_eq {R : ℝ → ℝ} {s A B c : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hAB : A ≤ B)
    (hf : IntervalIntegrable (fun u => (R s - R (s + u)) / u) volume 0 (B / c)) :
    let g := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
    IntegrableOn g (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), g z) = ∫ u in A / c..B / c, (R s - R (s + u)) / u := by
  intro g
  let f := fun u => (R s - R (s + u)) / u
  let a := A / c
  let b := B / c
  have ha : 0 < a := div_pos hA hc
  have hab : a ≤ b := div_le_div_of_nonneg_right hAB hc.le
  have hb := ha.trans_le hab
  have hfa : IntervalIntegrable f volume 0 a := hf.mono_set (by
    rw [uIcc_of_le ha.le, uIcc_of_le hb.le]
    exact Icc_subset_Icc_right hab)
  have hfab : IntervalIntegrable f volume a b := hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hb.le]
    exact Icc_subset_Icc_left ha.le)
  have hi (k : ℝ) (hk : 0 < k) (hfk : IntervalIntegrable f volume 0 k) :
      IntegrableOn (fun x => k * f (k * x)) (Ioo (0 : ℝ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    simpa only [zero_div, div_self hk.ne'] using (hfk.comp_mul_left (c := k)).const_mul k
  have hInt (k : ℝ) :
      (∫ x in Ioo (0 : ℝ) 1, k * f (k * x)) = ∫ u in (0 : ℝ)..k, f u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    simpa only [mul_zero, mul_one, smul_eq_mul] using
      intervalIntegral.smul_integral_comp_mul_left f (a := 0) (b := 1) k
  have e : (fun z => g (c * (1 - z) / z) * (c / z ^ 2)) =ᵐ[
      volume.restrict (Ioo 0 1)] fun z => b * f (b * z) - a * f (a * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact outerRadial_change hc hz
  have haI := hi a ha hfa
  have hbI := hi b hb hf
  refine ⟨(integrableOn_Ioi_iff_subst hc g).2 ((hbI.sub haI).congr e.symm), ?_⟩
  rw [integral_Ioi_eq_subst hc, integral_congr_ae e, integral_sub hbI haI, hInt, hInt]
  linarith only [intervalIntegral.integral_add_adjacent_intervals hfa hfab]

private theorem intervalIntegrable_vp_deficit {p q T s b : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => (vpPhotonT 1 p q T s - vpPhotonT 1 p q T (s + u)) / u)
      volume 0 b := by
  have hR : Measurable (vpPhotonT 1 p q T) := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2
  refine Measure.integrableOn_of_bounded (M := 3 / (s * (s + T))) (by simp)
    (show Measurable (fun u => (vpPhotonT 1 p q T s - vpPhotonT 1 p q T (s + u)) / u)
      from by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1, abs_sub_comm]
  simpa only [one_pow, mul_one, add_sub_cancel_left] using
    abs_vpPhotonT_sub_le one_pos hp hpq hT hs (le_add_of_nonneg_right hu.1.le)

/-- At positive regulators the leading outer integral consists of the
endpoint logarithm and an integral with a decaying photon factor. -/
theorem integral_ladderOuterLeading_log {p q T s A B c : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s)
    (hc : 0 < c) (hA : 0 < A) (hAB : A ≤ B) :
    let R := vpPhotonT 1 p q T
    let g := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
    IntegrableOn g (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), g z) =
        R s * Real.log (B / A) - ∫ u in A / c..B / c, R (s + u) / u := by
  intro R g
  have ha := div_pos hA hc
  have hAB' := div_le_div_of_nonneg_right hAB hc.le
  have hb := ha.trans_le hAB'
  obtain ⟨hi, ei⟩ := integral_ladderOuterLeading_eq hc hA hAB
    (intervalIntegrable_vp_deficit hp hpq hT hs hb.le)
  refine ⟨hi, ei.trans ?_⟩
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (A / c) (B / c) := by
    apply ContinuousOn.intervalIntegrable
    exact continuous_id.continuousOn.inv₀ fun x hx =>
      (ha.trans_le ((uIcc_of_le hAB' ▸ hx).1)).ne'
  have hTail : IntervalIntegrable (fun u => R (s + u) / u) volume (A / c) (B / c) := by
    apply ContinuousOn.intervalIntegrable
    have hR : ContinuousOn (fun u => R (s + u)) (uIcc (A / c) (B / c)) := by
      intro u hu
      have hu' : 0 < u := ha.trans_le ((uIcc_of_le hAB' ▸ hu).1)
      exact ((hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hpq) hT
        (add_pos hs hu')).continuousAt.comp (continuous_const.add continuous_id).continuousAt
          ).continuousWithinAt
    exact hR.div continuous_id.continuousOn fun u hu =>
      (ha.trans_le ((uIcc_of_le hAB' ▸ hu).1)).ne'
  have e : (B / c) / (A / c) = B / A := by field_simp [hc.ne', hA.ne']
  change (∫ u in A / c..B / c, (R s - R (s + u)) / u) = _
  simp_rw [sub_div]
  have h₀ : IntervalIntegrable (fun u : ℝ => R s / u) volume (A / c) (B / c) := by
    simpa only [div_eq_mul_inv] using hInv.const_mul (R s)
  rw [intervalIntegral.integral_sub h₀ hTail]
  congr 1
  calc
    (∫ u in A / c..B / c, R s / u) = R s * ∫ u in A / c..B / c, u⁻¹ := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    _ = _ := by rw [integral_inv_of_pos ha hb, e]

/-- The outer radial shift for an ordinary photon of mass `la`. -/
noncomputable def ladderOuterShift (la Y x : ℝ) : ℝ :=
  x * (Y ^ 2 + (1 - Y) * la ^ 2) / (1 - x)

/-- The part of the heavy-mass logarithm left after removing `2 * log q`. -/
theorem abs_ladderOuter_log_ratio_le {p q Y x : ℝ}
    (hp1 : p ≤ 1) (hp : 0 ≤ p) (hq1 : 1 ≤ q)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |Real.log (ladderOuterShift q Y x / ladderOuterShift p Y x) - 2 * Real.log q| ≤
      1 - Real.log (1 - Y) - 2 * Real.log Y := by
  let d := 1 - Y
  let D := Y ^ 2 + d * p ^ 2
  let N := d + Y ^ 2 / q ^ 2
  have hd : 0 < d := sub_pos.mpr hY.2
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos hY.1)
    (mul_nonneg hd.le (sq_nonneg p))
  have hN : 0 < N := add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have e : ladderOuterShift q Y x / ladderOuterShift p Y x = q ^ 2 * (N / D) := by
    unfold ladderOuterShift
    have he : (Y ^ 2 + d * p ^ 2) ≠ 0 := hD.ne'
    have he' : (1 - x) ≠ 0 := (sub_pos.mpr hx.2).ne'
    change (x * (Y ^ 2 + d * q ^ 2) / (1 - x)) / (x * D / (1 - x)) = _
    dsimp only [N]
    field_simp [hx.1.ne', he', hD.ne', hq.ne']
    ring
  have hq2 : 1 ≤ q ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hq1 2
  have hY2 : Y ^ 2 ≤ Y := by
    rw [pow_two]
    exact mul_le_of_le_one_right hY.1.le hY.2.le
  have hd1 : d ≤ 1 := sub_le_self _ hY.1.le
  have hD1 : D ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_one₀ hp hp1 (n := 2)) hd.le
    dsimp only [D]
    linarith only [hm, hY2, show d = 1 - Y from rfl]
  have hN2 : N ≤ 2 := by
    have hm : Y ^ 2 / q ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hq)).2
      ((pow_le_one₀ hY.1.le hY.2.le (n := 2)).trans hq2)
    dsimp only [N]
    linarith only [hm, hd1]
  have hLower : d ≤ N / D := by
    apply (le_div_iff₀ hD).2
    exact (mul_le_of_le_one_right hd.le hD1).trans
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hUpper : N / D ≤ 2 / Y ^ 2 := by
    exact div_le_div₀ zero_le_two hN2 (sq_pos_of_pos hY.1)
      (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _)))
  rw [e, Real.log_mul (pow_ne_zero _ hq.ne') (div_ne_zero hN.ne' hD.ne'), Real.log_pow]
  push_cast
  have hL := Real.log_le_log hd hLower
  have hU := Real.log_le_log (div_pos hN hD) hUpper
  rw [Real.log_div two_ne_zero (pow_ne_zero _ hY.1.ne'), Real.log_pow] at hU
  push_cast at hU
  have hYlog := Real.log_nonpos hY.1.le hY.2.le
  have hdlog := Real.log_nonpos hd.le hd1
  have h2log := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  change |2 * Real.log q + Real.log (N / D) - 2 * Real.log q| ≤
    1 - Real.log d - 2 * Real.log Y
  exact abs_le.mpr ⟨by linarith only [hL, hYlog], by linarith only [hU, hdlog, h2log]⟩

/-- The coefficient of the isolated heavy logarithm after integrating the
two compact radial variables. -/
theorem integral_ladderOuter_log_coefficient (p q T : ℝ) :
    (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Y * x ^ 2 / 2 * vpPhotonT 1 p q T (shellArg 1 x) * (2 * Real.log q)) =
      Real.log q / 2 *
        ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (p ^ 2) (q ^ 2) x := by
  have e (Y x : ℝ) :
      Y * x ^ 2 / 2 * vpPhotonT 1 p q T (shellArg 1 x) * (2 * Real.log q) =
        Y * (Real.log q * (x ^ 2 * vpPhotonT 1 p q T (shellArg 1 x))) := by ring
  simp_rw [e, intervalIntegral.integral_const_mul, integral_ladderSoft_coefficient_eq]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

private theorem abs_integral_outer_tail_le {p q T s a b : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    |∫ u in a..b, vpPhotonT 1 p q T (s + u) / u| ≤ 1 / (√a * √T) := by
  let R := vpPhotonT 1 p q T
  let g := fun u : ℝ => u ^ (-(3 / 2) : ℝ) / (2 * √T)
  have hg : IntegrableOn g (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).div_const _
  have hsub : Ioo a b ⊆ Ioi a := fun _ hu => hu.1
  have heg : (∫ u in Ioi a, g u) = 1 / (√a * √T) := by
    unfold g
    rw [integral_div, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
    ring
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← heg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hg.mono_set hsub) ?_).trans
    (setIntegral_mono_set hg ?_ hsub.eventuallyLE)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu₀ := ha.trans hu.1
    have hRu := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos (add_pos hs hu₀).le
    rw [Real.norm_of_nonneg (div_nonneg hRu hu₀.le)]
    have hRu' := vpPhotonT_le_geom hp hpq hT (add_pos hs hu₀)
    have hS : √u ≤ √(s + u) := Real.sqrt_le_sqrt (le_add_of_nonneg_left hs.le)
    have e : g u = (1 / (2 * √u * √T)) / u := by
      unfold g
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hu₀.le,
        Real.rpow_add hu₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right (hRu'.trans ?_) hu₀.le
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := ha.trans hu
    exact div_nonneg (Real.rpow_nonneg h.le _) (by positivity)

/-- The leading outer slice after subtracting the heavy logarithm,
with an integrable majorant in the compact variables. -/
theorem abs_ladderOuterLeading_centered_slice_le {p q T Y x : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let s := shellArg 1 x
    let c := Y * (1 - Y)
    let A := ladderOuterShift p Y x
    let B := ladderOuterShift q Y x
    |Y * x ^ 2 / 2 * ((∫ z in Ioi (0 : ℝ),
      (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)) -
        R s * (2 * Real.log q))| ≤
      (1 - Real.log (1 - Y) - 2 * Real.log Y) / T + 1 / √T := by
  intro R s c A B
  have hpq := hp1.trans hq1
  have hd := sub_pos.mpr hY.2
  have hx' := sub_pos.mpr hx.2
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) hx'
  have hc : 0 < c := mul_pos hY.1 hd
  have hA : 0 < A := by
    unfold A ladderOuterShift
    positivity [hY.1, hx.1, hd, hx']
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    exact hx.1.le
  rw [(integral_ladderOuterLeading_log hp hpq hT hs hc hA hAB).2]
  have hR := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  have hR' := vpPhotonT_le_single one_pos hp hpq hT hs.le
  rw [one_pow, mul_one] at hR'
  let w := Y * x ^ 2 / 2
  let f := ∫ u in A / c..B / c, R (s + u) / u
  let L := Real.log (B / A) - 2 * Real.log q
  let C := 1 - Real.log (1 - Y) - 2 * Real.log Y
  have e : w * (R s * Real.log (B / A) - f - R s * (2 * Real.log q)) =
      w * R s * L - w * f := by dsimp only [L]; ring
  change |w * (R s * Real.log (B / A) - f - R s * (2 * Real.log q))| ≤ C / T + 1 / √T
  rw [e]
  have hw : 0 ≤ w := by positivity [hY.1]
  have hw1 : w ≤ 1 := by
    have h := mul_le_mul hY.2.le (pow_le_one₀ hx.1.le hx.2.le (n := 2))
      (sq_nonneg x) zero_le_one
    dsimp only [w]
    linarith only [h]
  have hL : |L| ≤ C := abs_ladderOuter_log_ratio_le hp1 hp.le hq1 hY hx
  have hk : |w * R s * L| ≤ C / T := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw hR)]
    have hRT := hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le))
    exact (mul_le_mul ((mul_le_of_le_one_left hR hw1).trans hRT) hL
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hwa : w ≤ √(A / c) := by
    have he : x * Y ≤ A / c := by
      apply (le_div_iff₀ hc).2
      have hcn : x * Y * c ≤ x * Y ^ 2 := by
        dsimp only [c]
        calc
          _ = x * Y ^ 2 * (1 - Y) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity [hx.1]) (sub_le_self _ hY.1.le)
      apply hcn.trans
      unfold A ladderOuterShift
      apply (le_div_iff₀ hx').2
      exact (mul_le_of_le_one_right (by positivity [hx.1] : 0 ≤ x * Y ^ 2)
        (sub_le_self _ hx.1.le)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hx.1.le)
    have hwxy : w ≤ x * Y := by
      have hx2 : x ^ 2 ≤ x := by
        rw [pow_two]
        exact mul_le_of_le_one_right hx.1.le hx.2.le
      have hl := mul_le_mul_of_nonneg_left hx2 hY.1.le
      dsimp only [w]
      linarith only [hl, show 0 ≤ x * Y by positivity [hY.1, hx.1], mul_comm x Y]
    have hxy0 := mul_nonneg hx.1.le hY.1.le
    have hxy1 : x * Y ≤ 1 := by
      simpa using mul_le_mul hx.2.le hY.2.le hY.1.le zero_le_one
    have hsq : (x * Y) ^ 2 ≤ x * Y := by
      rw [pow_two]; exact mul_le_of_le_one_right hxy0 hxy1
    exact hwxy.trans ((Real.le_sqrt hxy0 (div_nonneg hA.le hc.le)).2 (hsq.trans he))
  have hf : |w * f| ≤ 1 / √T := by
    rw [abs_mul, abs_of_nonneg hw]
    have ht := abs_integral_outer_tail_le hp hpq hT hs (div_pos hA hc)
      (div_le_div_of_nonneg_right hAB hc.le)
    refine (mul_le_mul hwa ht (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    have hn := (Real.sqrt_pos.2 (div_pos hA hc)).ne'
    field_simp [hn, (Real.sqrt_pos.2 hT).ne']
  exact (abs_sub _ _).trans (add_le_add hk hf)

/-- The centered leading outer integrand after the radial integration. -/
noncomputable def ladderOuterLeadingCentered (p q T Y x : ℝ) : ℝ :=
  let R := vpPhotonT 1 p q T
  let s := shellArg 1 x
  let c := Y * (1 - Y)
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  Y * x ^ 2 / 2 * ((∫ z in Ioi (0 : ℝ),
    (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)) -
      R s * (2 * Real.log q))

private theorem measurable_ladderOuterLeadingCentered (p q T : ℝ) :
    Measurable (Function.uncurry (ladderOuterLeadingCentered p q T)) := by
  have hR : Measurable (vpPhotonT 1 p q T) :=
    (measurable_vpPhotonT 1 p q).comp (measurable_const.prodMk measurable_id)
  have hs := measurable_shellArg 1
  have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
      let c := u.1.1 * (1 - u.1.1)
      let s := shellArg 1 u.1.2
      (vpPhotonT 1 p q T (s + ladderOuterShift p u.1.1 u.1.2 / (u.2 + c)) -
        vpPhotonT 1 p q T (s + ladderOuterShift q u.1.1 u.1.2 / (u.2 + c))) / (u.2 + c)) := by
    dsimp only [ladderOuterShift]
    fun_prop
  have hInt := (hRad.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))).measurable
  exact (show Measurable (fun u : ℝ × ℝ => u.1 * u.2 ^ 2 / 2) by fun_prop).mul
    (hInt.sub ((hR.comp (hs.comp measurable_snd)).mul_const _))

/-- The integrated leading outer part, centered by the matching heavy log,
is bounded by `5 / sqrt T`. -/
theorem abs_integral_ladderOuterLeadingCentered_le {p q T : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 1 ≤ T) :
    let f := ladderOuterLeadingCentered p q T
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ 5 / √T := by
  intro f
  let G := fun Y : ℝ => (1 - Real.log (1 - Y) - 2 * Real.log Y) / T + 1 / √T
  have hT₀ := zero_lt_one.trans_le hT
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((((intervalIntegrable_const.sub hlog').sub (hlog.const_mul 2)).div_const T).add
        intervalIntegrable_const)
  have eG : (∫ Y in Ioo (0 : ℝ) 1, G Y) = 4 / T + 1 / √T := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_add
      (((intervalIntegrable_const.sub hlog').sub (hlog.const_mul 2)).div_const _)
        intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub hlog') (hlog.const_mul 2),
      intervalIntegral.integral_sub intervalIntegrable_const hlog',
      intervalIntegral.integral_comp_sub_left Real.log 1, sub_self, sub_zero,
      intervalIntegral.integral_const_mul, integral_log]
    norm_num
  have hf := measurable_ladderOuterLeadingCentered p q T
  have hb (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact abs_ladderOuterLeading_centered_slice_le hp hp1 hq1 hT₀ hY hx
  have hI (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) :=
    Measure.integrableOn_of_bounded (by simp)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (hb Y hY)
  have hJ : ∀ᵐ Y ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖∫ x in Ioo (0 : ℝ) 1, f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    refine (norm_integral_le_of_norm_le
      (g := fun _ : ℝ => G Y) (integrableOn_const (by simp)) (hb Y hY)).trans_eq ?_
    simp
  refine ⟨hI, hG.mono' (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable hJ, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hG hJ).trans ?_
  rw [eG]
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right (Real.sqrt_nonneg _) h
      _ = T := Real.mul_self_sqrt hT₀.le
  have h4 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (Real.sqrt_pos.2 hT₀) hST
  linarith only [h4, show (4 : ℝ) / √T + 1 / √T = 5 / √T by ring]

/-- The radial correction in the outer placement, at one ordinary photon mass. -/
noncomputable def ladderOuterRemainder (R : ℝ → ℝ) (la Y x a : ℝ) : ℝ :=
  let c := Y * (1 - Y)
  let r := c / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  Y * x ^ 2 / (2 * a) * (8 * r - 9 * r ^ 2) * R s -
    Y * x ^ 3 / (2 * (1 - x) * a ^ 2) * (Q * (1 - r)) * deriv R s

private theorem ladderOuter_polynomial_le {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let c := Y * (1 - Y)
    let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
    x * |Q| ≤ 5 := by
  intro c Q
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hx₁ : 1 - x ≤ 1 := sub_le_self _ hx.1.le
  have hc : 0 ≤ c := mul_nonneg hY.1.le (sub_nonneg.mpr hY.2.le)
  have hc₁ : c ≤ 1 := by
    unfold c
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hY.2.le) hY.2.le).trans
      (sub_le_self _ hY.1.le)
  have hP : |3 * Y - 2| ≤ 2 := abs_le.mpr
    ⟨by linarith only [hY.1], by linarith only [hY.2]⟩
  have hP' : |4 * Y - Y ^ 2 - 2| ≤ 2 := by
    have h := mul_nonneg hY.1.le (sub_nonneg.mpr hY.2.le)
    exact abs_le.mpr ⟨by nlinarith only [h, hY.1], by nlinarith only [hY.2, sq_nonneg Y]⟩
  have hQ : |x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hx.1, abs_of_nonneg hx']
    linarith only [mul_le_mul_of_nonneg_left hP hx.1.le, mul_le_mul_of_nonneg_left hP' hx']
  have hR : x * |2 * c * (1 - x) ^ 2 / x| ≤ 2 := by
    rw [abs_of_nonneg (by positivity [hx.1]), mul_comm x, div_mul_cancel₀ _ hx.1.ne']
    have h := mul_le_of_le_one_right (mul_nonneg zero_le_two hc) (pow_le_one₀ hx' hx₁ (n := 2))
    exact h.trans (by linarith only [hc₁])
  unfold Q
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.1.le).trans ?_
  rw [mul_add]
  linarith only [mul_le_of_le_one_left (abs_nonneg
    (x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2))) hx.2.le, hQ, hR]

private theorem ladderOuterRemainder_pointwise {p q T Y x a : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (ha : Y * (1 - Y) < a) :
    |ladderOuterRemainder (vpPhotonT 1 p q T) la Y x a| ≤
      (17 * (Y * (1 - Y))) / (T * a ^ 2) + 8 / (T * (a * √a)) := by
  let R := vpPhotonT 1 p q T
  let c := Y * (1 - Y)
  let r := c / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  let u := Y * x ^ 2 / (2 * a)
  let v := Y * x ^ 3 / (2 * (1 - x) * a ^ 2)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have ha' : 0 < a := hc.trans ha
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hr : 0 ≤ r := div_nonneg hc.le ha'.le
  have hr1 : r ≤ 1 := (div_le_one ha').2 ha.le
  have es : s = x * (a * x + Y ^ 2 + (1 - Y) * la ^ 2) / ((1 - x) * a) := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      ladderOuterShift]
    field_simp [hx'.ne', ha'.ne']
    ring
  have hs : 0 < s := by
    rw [es]
    positivity [hY.1, hx.1, hx', sub_nonneg.mpr hY.2.le]
  have hR : 0 ≤ R s := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  have hR' : R s ≤ 1 / T := by
    refine (vpPhotonT_le_single one_pos hp hpq hT hs.le).trans ?_
    rw [one_pow, mul_one]
    exact one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le)
  have hu0 : 0 ≤ u := by unfold u; positivity [hY.1]
  have hu : u ≤ 1 / a := by
    have h := mul_le_mul hY.2.le (pow_le_one₀ hx.1.le hx.2.le (n := 2))
      (sq_nonneg x) zero_le_one
    unfold u
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [show Y * x ^ 2 ≤ 1 by simpa using h])
      ha'.le
  have hrB : |8 * r - 9 * r ^ 2| ≤ 17 * r := by
    have hr2 := mul_le_mul_of_nonneg_left hr1 hr
    exact abs_le.mpr ⟨by nlinarith only [hr, hr2], by nlinarith only [hr, sq_nonneg r]⟩
  have h₀ : |u * (8 * r - 9 * r ^ 2) * R s| ≤ 17 * c / (T * a ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hR]
    refine (mul_le_mul (mul_le_mul hu hrB (abs_nonneg _) (by positivity))
      hR' hR (by positivity)).trans_eq ?_
    dsimp only [r]
    ring
  have hD : s * |deriv R s| ≤ 3 / T := by
    refine (mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs).trans ?_
    rw [one_pow, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left hs.le)
  have hQ : x * |Q| ≤ 5 := ladderOuter_polynomial_le hY hx
  have hv0 : 0 ≤ v := by unfold v; positivity [hY.1, hx.1, hx']
  have hSqrt := Real.sqrt_pos.2 ha'
  have hSQ : √a * x * Y ≤ a * x + Y ^ 2 := by
    have hsq : 0 ≤ (√a * x - Y) ^ 2 := sq_nonneg _
    have e : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha'.le]
    have hl := mul_le_mul_of_nonneg_left
      (show x ^ 2 ≤ x by rw [pow_two]; exact mul_le_of_le_one_right hx.1.le hx.2.le) ha'.le
    have hn : 0 ≤ √a * x * Y := by positivity [hY.1, hx.1]
    nlinarith only [hsq, e, hl, hn]
  have hv : v / s ≤ x / (2 * (a * √a)) := by
    let b := a * x + Y ^ 2 + (1 - Y) * la ^ 2
    have hb : 0 < b := by unfold b; positivity [hx.1, sub_nonneg.mpr hY.2.le]
    have hlow : √a * x * Y ≤ b := hSQ.trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hY.2.le) (sq_nonneg _)))
    rw [es]
    change v / (x * b / ((1 - x) * a)) ≤ _
    calc
      _ = (Y * x ^ 2) / (2 * a * b) := by
        unfold v
        field_simp [hx.1.ne', ha'.ne', hx'.ne', hb.ne']
      _ ≤ (Y * x ^ 2) / (2 * a * (√a * x * Y)) := by
        exact div_le_div_of_nonneg_left (by positivity [hY.1])
          (by positivity [hx.1, hY.1]) (mul_le_mul_of_nonneg_left hlow (by positivity))
      _ = _ := by field_simp [hSqrt.ne', hY.1.ne', hx.1.ne', ha'.ne']
  have h₁ : |v * (Q * (1 - r)) * deriv R s| ≤ 8 / (T * (a * √a)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg (sub_nonneg.mpr hr1)]
    calc
      _ ≤ v * |Q| * |deriv R s| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hr)) hv0) (abs_nonneg _)
      _ = (v / s) * (s * |deriv R s|) * |Q| := by field_simp [hs.ne']
      _ ≤ (x / (2 * (a * √a))) * (3 / T) * |Q| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hv hD (mul_nonneg hs.le (abs_nonneg _)) (by positivity [hx.1]))
          (abs_nonneg _)
      _ = (3 / (2 * T * (a * √a))) * (x * |Q|) := by ring
      _ ≤ (3 / (2 * T * (a * √a))) * 5 :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ _ := by
        rw [show 3 / (2 * T * (a * √a)) * 5 = (15 / 2) / (T * (a * √a)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (abs_sub _ _).trans (add_le_add h₀ h₁)

/-- The regular outer radial correction is integrable at fixed parameters;
its bound has only the integrable endpoint weight `1 / sqrt (Y * (1-Y))`. -/
theorem abs_integral_ladderOuterRemainder_le {p q T Y x : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let c := Y * (1 - Y)
    let f := ladderOuterRemainder (vpPhotonT 1 p q T) la Y x
    IntegrableOn f (Ioi c) ∧ |∫ a in Ioi c, f a| ≤ (17 + 16 / √c) / T := by
  intro c f
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  let g := fun a : ℝ => (17 * c / T) * a ^ (-2 : ℝ) + (8 / T) * a ^ (-(3 / 2) : ℝ)
  have hI := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul
    (17 * c / T)
  have hJ := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc).const_mul (8 / T)
  have hg : IntegrableOn g (Ioi c) := hI.add hJ
  have hR : Measurable (vpPhotonT 1 p q T) :=
    (measurable_vpPhotonT 1 p q).comp (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv (vpPhotonT 1 p q T)
  have hf : Measurable f := by
    unfold f ladderOuterRemainder
    dsimp only
    fun_prop
  have hB : ∀ᵐ a ∂volume.restrict (Ioi c), ‖f a‖ ≤ g a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' := hc.trans ha
    have e : a ^ (-(3 / 2) : ℝ) = (a * √a)⁻¹ := by
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg ha'.le,
        Real.rpow_add ha', Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs]
    refine (ladderOuterRemainder_pointwise la hp hpq hT hY hx ha).trans_eq ?_
    dsimp only [g]
    rw [Real.rpow_neg ha'.le, Real.rpow_two, e]
    ring
  refine ⟨hg.mono' hf.aestronglyMeasurable hB, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg hB).trans_eq ?_
  change ∫ a in Ioi c, (17 * c / T) * a ^ (-2 : ℝ) + (8 / T) * a ^ (-(3 / 2) : ℝ) = _
  rw [integral_add hI hJ, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc,
    integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc]
  norm_num only [show (-2 : ℝ) + 1 = -1 by norm_num,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  rw [Real.rpow_neg_one, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  field_simp [hc.ne', hT.ne', (Real.sqrt_pos.2 hc).ne']
  ring

/-- The integrated regular outer correction at either ordinary mass. -/
theorem abs_integral_integral_ladderOuterRemainder_le {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    let f := fun Y x =>
      ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder (vpPhotonT 1 p q T) la Y x a
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ 81 / T := by
  intro f
  let G := fun y : ℝ => (17 + 16 * (y ^ (-(1 / 2) : ℝ) + (1 - y) ^ (-(1 / 2) : ℝ))) / T
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1 / 2)) (by norm_num)
  have h₁ : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using h₀.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_const.add ((h₀.add h₁).const_mul 16)).div_const T)
  have eG : (∫ y in Ioo (0 : ℝ) 1, G y) = 81 / T := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const ((h₀.add h₁).const_mul 16),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₀ h₁,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-(1 / 2) : ℝ)),
      sub_self, sub_zero, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num
  have hR : Measurable (vpPhotonT 1 p q T) :=
    (measurable_vpPhotonT 1 p q).comp (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv (vpPhotonT 1 p q T)
  have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
      ladderOuterRemainder (vpPhotonT 1 p q T) la u.1.1 u.1.2
        (u.1.1 * (1 - u.1.1) + u.2)) := by
    unfold ladderOuterRemainder ladderOuterShift shellArg QED.TwoLoop.UnitVPLink.photonVar
    dsimp only
    fun_prop
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun u : ℝ × ℝ => ∫ a in Ioi (u.1 * (1 - u.1)),
      ladderOuterRemainder (vpPhotonT 1 p q T) la u.1 u.2 a)
    simp_rw [← photonTail_eq_Ioi]
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
  have hBound (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_integral_ladderOuterRemainder_le la hp hpq hT hY hx).2.trans ?_
    have hd := sub_pos.mpr hY.2
    have hY' := Real.sqrt_pos.2 hY.1
    have hd' := Real.sqrt_pos.2 hd
    have hS : 1 ≤ √Y + √(1 - Y) := by
      have he₀ := Real.sq_sqrt hY.1.le
      have he₁ := Real.sq_sqrt hd.le
      have hM := mul_nonneg hY'.le hd'.le
      apply (le_of_sq_le_sq _ (by positivity))
      nlinarith only [he₀, he₁, hM]
    unfold G
    rw [Real.rpow_neg hY.1.le, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hY.1.le]
    suffices h : 1 / (√Y * √(1 - Y)) ≤ (√Y)⁻¹ + (√(1 - Y))⁻¹ by
      rw [show 16 / (√Y * √(1 - Y)) = 16 * (1 / (√Y * √(1 - Y))) by ring]
      exact div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)) 17) hT.le
    have h : 1 / (√Y * √(1 - Y)) ≤ (√Y + √(1 - Y)) / (√Y * √(1 - Y)) :=
      div_le_div_of_nonneg_right hS (mul_pos hY' hd').le
    refine h.trans_eq ?_
    field_simp [hY'.ne', hd'.ne']
    ring
  have hX (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) :=
    Measure.integrableOn_of_bounded (by simp)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (hBound Y hY)
  have hY : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖∫ x in Ioo (0 : ℝ) 1, f y x‖ ≤ G y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    refine (norm_integral_le_of_norm_le
      (g := fun _ : ℝ => G Y) (integrableOn_const (by simp)) (hBound Y hY)).trans_eq ?_
    simp
  refine ⟨hX, hG.mono' (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable hY, ?_⟩
  rw [← Real.norm_eq_abs, ← eG]
  exact norm_integral_le_of_norm_le hG hY

end QED.ChainProof.SetCRegDisp


namespace QED.ChainProof.SetCUnitM

open QED.WickModel QED.ChainProof.SetCRegDisp QED.TwoLoop.UnitLLink

private theorem ladderDressedRadial_outer_eq (R : ℝ → ℝ) (la : ℝ) {Y x z : ℝ}
    (hx : x ∈ Ioo 0 1) (ha : 0 < z + Y * (1 - Y)) :
    let a := z + Y * (1 - Y)
    ladderDressedRadial R true (la ^ 2) Y x z =
      Y * x ^ 2 / 2 * (R (shellArg 1 x + ladderOuterShift la Y x / a) / a) +
        ladderOuterRemainder R la Y x a := by
  intro a
  let v := a * (1 - x) / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  let P := Y * x * (1 - x) / 2
  have hn := (sub_pos.mpr hx.2).ne'
  have han : a ≠ 0 := ha.ne'
  have es : (Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v = s := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      ladderOuterShift, v]
    field_simp [hn, hx.1.ne', han]
    ring
  have e₁ : P / v = Y * x ^ 2 / (2 * a) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  have e₂ : P / v ^ 2 = Y * x ^ 3 / (2 * (1 - x) * a ^ 2) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  let r := Y * (1 - Y) / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) -
    2 * (Y * (1 - Y)) * (1 - x) ^ 2 / x
  change P / v * (1 + 8 * r - 9 * r ^ 2) *
      R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) -
      P / v ^ 2 * (Q * (1 - r)) * deriv R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) =
    Y * x ^ 2 / 2 * (R s / a) +
      (Y * x ^ 2 / (2 * a) * (8 * r - 9 * r ^ 2) * R s -
        Y * x ^ 3 / (2 * (1 - x) * a ^ 2) * (Q * (1 - r)) * deriv R s)
  rw [es, e₁, e₂]
  ring_nf

private theorem ladderOuter_slice_eq {p q T Y x : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let J := fun la => ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x a
    let H := Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log q)
    (∫ z in Ioi (0 : ℝ), ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =
      (ladderOuterLeadingCentered p q T Y x + H + J p) - J q := by
  intro R J H
  let s := shellArg 1 x
  let c := Y * (1 - Y)
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  let L := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
  let W := Y * x ^ 2 / 2
  let E := fun la z => ladderOuterRemainder R la Y x (c + z)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hA : 0 < A := by unfold A ladderOuterShift; positivity [hY.1, hx.1, hY.2, hx.2]
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    · exact (sub_pos.mpr hx.2).le
    · exact hx.1.le
    · exact (sub_pos.mpr hY.2).le
  have hL : IntegrableOn (fun z => W * L z) (Ioi 0) :=
    (integral_ladderOuterLeading_log hp hpq hT hs hc hA hAB).1.const_mul W
  have hE (la : ℝ) : IntegrableOn (E la) (Ioi 0) := by
    have h := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c)
      (s := Ioi c) (f := ladderOuterRemainder R la Y x)
    have hpre : (fun z => c + z) ⁻¹' Ioi c = Ioi 0 := by ext z; simp
    rw [hpre] at h
    exact h.mpr (abs_integral_ladderOuterRemainder_le la hp hpq hT hY hx).1
  have hJ (la : ℝ) : ∫ z in Ioi (0 : ℝ), E la z = J la :=
    photonTail_eq_Ioi (ladderOuterRemainder R la Y x) c
  have ee : (fun z => ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =ᵐ[volume.restrict (Ioi 0)]
      fun z => (W * L z + E p z) - E q z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have ha : 0 < z + c := add_pos hz hc
    rw [ladderDressedRadial_outer_eq R p hx ha, ladderDressedRadial_outer_eq R q hx ha]
    simp only [W, L, E, add_comm c z, s, A, B]
    ring
  rw [integral_congr_ae ee]
  have he : (∫ z in Ioi (0 : ℝ), (W * L z + E p z) - E q z) =
      ((∫ z in Ioi (0 : ℝ), W * L z) + ∫ z in Ioi (0 : ℝ), E p z) - ∫ z in Ioi (0 : ℝ), E q z :=
    (integral_sub (hL.add (hE p)) (hE q)).trans
      (congrArg (· - ∫ z in Ioi (0 : ℝ), E q z) (integral_add hL (hE p)))
  rw [he, hJ, hJ, integral_const_mul]
  unfold ladderOuterLeadingCentered H L W
  ring

private theorem integral_add_add_sub {f g h k : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hh : IntegrableOn h s) (hk : IntegrableOn k s) :
    (∫ x in s, f x + g x + h x - k x) =
      (∫ x in s, f x) + (∫ x in s, g x) + (∫ x in s, h x) - ∫ x in s, k x :=
  (integral_sub ((hf.add hg).add hh) hk).trans
    (congrArg (· - ∫ x in s, k x) ((integral_add (hf.add hg) hh).trans
      (congrArg (· + ∫ x in s, h x) (integral_add hf hg))))

/-- The normalized outer placement minus its heavy logarithm is uniformly
bounded by `167 / sqrt T` with the actual dressed Pauli coefficient. -/
theorem abs_uBDT_ladder_outer_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 0 p q T).re -
      Real.log b / 2 * F| ≤ 167 / √T := by
  intro a b F
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hpos := zero_lt_one.trans_le hT
  let R := vpPhotonT 1 a b T
  let L := ladderOuterLeadingCentered a b T
  let H := fun Y x => Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log b)
  let J := fun la Y x => ∫ z in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x z
  have hEq := uBDT_ladder_eq_integral_ladderDressedRadial P he hm true hp hpq hpos hpT hqT
  change _ = (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) at hEq
  simp only [↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨hLx, hLy, hL⟩ := abs_integral_ladderOuterLeadingCentered_le ha hpa hqb hT
  obtain ⟨hAx, hAy, hA⟩ := abs_integral_integral_ladderOuterRemainder_le a ha hab hpos
  obtain ⟨hBx, hBy, hB⟩ := abs_integral_integral_ladderOuterRemainder_le b ha hab hpos
  let K := fun x => x ^ 2 * R (shellArg 1 x) * Real.log b
  have hK : IntegrableOn K (Ioo 0 1) := by
    have hmR : Measurable R := (measurable_vpPhotonT 1 a b).comp
      (measurable_const.prodMk measurable_id)
    have hKmeas : Measurable K := by
      unfold K
      exact ((measurable_id.pow_const (2 : ℕ)).mul (hmR.comp (measurable_shellArg 1))).mul_const _
    refine Measure.integrableOn_of_bounded (M := |Real.log b| / T) (by simp)
      hKmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := shellArg_nonneg 1 (Ioo_subset_Icc_self hx)
    have hR := vpPhotonT_nonneg ha (ha.trans_le hab) hpos one_pos hs
    have hR' := vpPhotonT_le_single one_pos ha hab hpos hs
    change 0 ≤ R (shellArg 1 x) at hR
    change R (shellArg 1 x) ≤ _ at hR'
    rw [one_pow, mul_one] at hR'
    unfold K
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    have ht := hR'.trans (one_div_le_one_div_of_le hpos (le_add_of_nonneg_left hs))
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hR (pow_le_one₀ hx.1.le hx.2.le)).trans ht)
      (abs_nonneg _)).trans_eq (by ring)
  have eh (Y x : ℝ) : H Y x = Y * K x := by unfold H K; ring
  have hHx (Y : ℝ) : IntegrableOn (H Y) (Ioo 0 1) := by
    rw [show H Y = fun x => Y * K x from funext (eh Y)]
    exact hK.const_mul Y
  have hHy : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, H Y x) (Ioo 0 1) := by
    simp_rw [eh, integral_const_mul]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  let I := fun f : ℝ → ℝ → ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x
  have eH : I H = Real.log b / 2 * F := by
    simpa only [I, H, F, R, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] using integral_ladderOuter_log_coefficient a b T
  have eI : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =
      (I L + I H + I (J a)) - I (J b) := by
    have e : (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =ᵐ[
          volume.restrict (Ioo 0 1)] fun Y =>
          ((∫ x in Ioo (0 : ℝ) 1, L Y x) + (∫ x in Ioo (0 : ℝ) 1, H Y x) +
            ∫ x in Ioo (0 : ℝ) 1, J a Y x) - ∫ x in Ioo (0 : ℝ) 1, J b Y x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
      calc
        _ = ∫ x in Ioo (0 : ℝ) 1, (L Y x + H Y x + J a Y x) - J b Y x :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx => ladderOuter_slice_eq ha hab hpos hY hx
        _ = _ := integral_add_add_sub (hLx Y hY) (hHx Y) (hAx Y hY) (hBx Y hY)
    rw [integral_congr_ae e]
    exact integral_add_add_sub hLy hHy hAy hBy
  rw [eI, eH, show I L + Real.log b / 2 * F + I (J a) - I (J b) - Real.log b / 2 * F =
    I L + (I (J a) - I (J b)) by ring]
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right (Real.sqrt_nonneg _) h
      _ = T := Real.mul_self_sqrt hpos.le
  have h81 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 81 by norm_num) (Real.sqrt_pos.2 hpos) hST
  refine (abs_add_le _ _).trans
    ((add_le_add hL ((abs_sub _ _).trans (add_le_add (hA.trans h81) (hB.trans h81)))).trans_eq ?_)
  ring
/-- Both actual ladder placements and the fixed vertex counterterm, with the common tail removed. -/
theorem abs_uBDT_ladder_pair_charge_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    |64 * π ^ 6 / P.e ^ 6 *
        ((1 / Complex.I) * (uBDT P 0 p q T + uBDT P 1 p q T + cbVPKer P p q T)).re -
      (oneLoopF2 1 a - oneLoopF2 1 b) / 4 * photonTail (vpPhotonT 1 a b T) 0| ≤ 234 / √T := by
  intro a b
  have h₀ := abs_uBDT_ladder_outer_centered_le P he hm hp hpq hT hpa hqb hpT hqT
  have h₁ := abs_uBDT_ladder_inner_centered_le P he hm hp hpq hT hpa hqb hpT hqT
  dsimp only at h₀ h₁
  simp only [mul_add, Complex.add_re]
  rw [normalized_cbVPKer_eq_ladderDeltaOne he hm hp hpq (zero_lt_one.trans_le hT) hpT hqT]
  refine (le_of_eq (congrArg abs (by ring))).trans
    ((abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring)))

end QED.ChainProof.SetCUnitM

end
