/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSelfFiber
public import QED.TwoLoop.UnitSCReduceSChengWu
public import QED.TwoLoop.UnitSCLimitSMasters
import QED.ChainProof.SetCRegBndLadderFrame

/-!
# The dressed self-energy placements in radial coordinates

The frame and substitution are those of
`QED/TwoLoop/UnitSCReduceSChengWu.lean`. The two placements share one
formula for each dressed photon slot and keep the ordinary mass difference
inside the integral.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitVPLink (photonVar)
open QED.WickModel QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce (selfN1 selfN2 selfDocF)
open QED.TwoLoop.UnitSCLimit (selfK1 selfK2)
open QED.TwoLoop.UnitLLink
open QED.TwoLoop.MassScaling (massScale)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu
open QED.ChainProof.SetCUnitM (selfCoef1 selfCoef2 selfE repBSlot)

/-- The coefficient of the double resolvent in the Cheng–Wu frame. -/
noncomputable def selfDocA2 (Y a za : ℝ) : ℝ :=
  (a - Y * (1 - Y)) ^ 2 / 2 * za *
    (-(a ^ 2 * (2 * (a + za) + za * (1 - Y))) / (2 * (a + za) ^ 6))

/-- The coefficient of the single resolvent in the Cheng–Wu frame. -/
noncomputable def selfDocA1 (Y a za : ℝ) : ℝ :=
  (a - Y * (1 - Y)) ^ 2 / 2 * za *
    ((3 * Y * (a + za) + 2 * za * (1 - Y)) / (a + za) ^ 5)

/-- The self-energy integrand in the frame (Y+z_b=1) with one dressed photon. -/
noncomputable def selfDocDressed (R : ℝ → ℝ) (outer : Bool) (μ Y a za : ℝ) : ℝ :=
  let D₀ := Y ^ 2 + a ^ 2 / (a + za)
  let W := if outer then za else 1 - Y
  let H := if outer then 1 - Y else za
  let s := (D₀ + μ * H) / W
  (-(selfDocA2 Y a za / W ^ 2) * deriv R s + selfDocA1 Y a za / W * R s)

/-- The dressed integrand after substituting for the outer photon parameter,
including the Jacobian. -/
noncomputable def selfDressedRadial (R : ℝ → ℝ) (outer : Bool) (μ Y x z : ℝ) : ℝ :=
  let a := z + Y * (1 - Y)
  selfDocDressed R outer μ Y a (a * (1 - x) / x) * (a / x ^ 2)

/-- A single massive propagator recovers the undressed self-energy formula. -/
theorem selfDocDressed_inv (outer : Bool) {μ M Y a za : ℝ}
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hY : Y ∈ Ioo 0 1) (ha : 0 < a) (hza : 0 < za) :
    selfDocDressed (fun s => 1 / (s + M)) outer μ Y a za =
      selfDocF Y a za (if outer then M else μ) (if outer then μ else M) := by
  let W := if outer then za else 1 - Y
  let H := if outer then 1 - Y else za
  let D := Y ^ 2 + a ^ 2 / (a + za)
  let s := (D + μ * H) / W
  have hd : 0 < 1 - Y := sub_pos.mpr hY.2
  have hW : 0 < W := by cases outer <;> first | exact hza | exact hd
  have hH : 0 < H := by cases outer <;> first | exact hza | exact hd
  have hD : 0 < D := by dsimp [D]; positivity
  have hs : 0 < s := div_pos (by positivity) hW
  have hsM : 0 < s + M := add_pos_of_pos_of_nonneg hs hM
  have e := ((hasDerivAt_id s).add_const M).inv hsM.ne'
  have e' : deriv (fun s => 1 / (s + M)) s = -1 / (s + M) ^ 2 := by
    simpa only [one_div, id_eq, Pi.inv_def] using e.deriv
  change -(selfDocA2 Y a za / W ^ 2) * deriv (fun s => 1 / (s + M)) s +
      selfDocA1 Y a za / W * (1 / (s + M)) = _
  rw [e']
  have harg : W * (s + M) = D + μ * H + M * W := by
    dsimp only [s]
    field_simp [hW.ne']
  rw [show -(selfDocA2 Y a za / W ^ 2) * (-1 / (s + M) ^ 2) +
      selfDocA1 Y a za / W * (1 / (s + M)) =
      selfDocA2 Y a za / (W * (s + M)) ^ 2 + selfDocA1 Y a za / (W * (s + M)) by
    field_simp [hW.ne', hsM.ne'], harg]
  cases outer <;>
    simp only [W, H, Bool.false_eq_true, ite_false, ite_true]
  · have ed : D + μ * za + M * (1 - Y) =
        Y ^ 2 + (1 - Y) * M + a ^ 2 / (a + za) + μ * za := by dsimp [D]; ring
    rw [ed]
    simp only [selfDocA1, selfDocA2, selfDocF]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · have ed : D + μ * (1 - Y) + M * za =
        Y ^ 2 + (1 - Y) * μ + a ^ 2 / (a + za) + M * za := by dsimp [D]; ring
    rw [ed]
    simp only [selfDocA1, selfDocA2, selfDocF]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private theorem selfDressedTerm_smul (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    selfDressedTerm R outer μ (t • w) = (t ^ 4)⁻¹ * selfDressedTerm R outer μ w := by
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
  have e₁ : selfN1 (t * A) (t * B) (t * a) (t * b) = t ^ 8 * selfN1 A B a b := by
    unfold selfN1 gU ga gS gc
    ring
  have e₂ : selfN2 (t * A) (t * B) (t * a) (t * b) = t ^ 5 * selfN2 A B a b := by
    unfold selfN2 gU ga gS gc
    ring
  have eW : (if outer then t * a else t * b) = t * W := by cases outer <;> rfl
  have eH : (if outer then t * b else t * a) = t * H := by cases outer <;> rfl
  have es : (t * gE A B a b + μ * (t * H)) / (t * W) =
      (gE A B a b + μ * H) / W := by
    field_simp [ht.ne', hW.ne']
  have eE := gE_smul (A := A) (B := B) (a := a) (b := b) ht hU.ne'
  simp only [selfDressedTerm, selfE, selfCoef1, selfCoef2, Pi.smul_apply, smul_eq_mul]
  rw [eU, e₁, e₂, eW, eH, eE, es]
  dsimp only [A, B, a, b, H, W] at hW ⊢
  field_simp [ht.ne', hU.ne', hW.ne']

private theorem self_fiber_prefactor (g : ℝ) (hg : g ≠ 0) :
    π ^ 4 * g / 4 * (((g : ℂ) ^ 2 / kConst).im / g ^ 3) = 1 := by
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

private theorem uBDT_self_eq_integral_selfDressedFrame (P : Params) (he : P.e ≠ 0)
    (hm : 0 < P.m) (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 6 else 7) else (if outer then 10 else 11)
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    let f := fun w : Fin 3 → ℝ =>
      selfDressedTerm R outer (a ^ 2) (Fin.snoc w (1 - w 1)) -
        selfDressedTerm R outer (b ^ 2) (Fin.snoc w (1 - w 1))
    IntegrableOn f (chengWuSet 1) ∧
      64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
        ∫ w in chengWuSet (1 : Fin 3), f w := by
  intro i a b R f
  let N := { massScale (1 / P.m) { P with e := 1 } with mγ := a, Λ := b }
  let g := b ^ 2 - a ^ 2
  let k := ((g : ℂ) ^ 2 / kConst).im
  let F := fun w => selfDressedTerm R outer (a ^ 2) w - selfDressedTerm R outer (b ^ 2) w
  have ha : 0 < a := div_pos hp hm
  have hab : a < b := div_lt_div_of_pos_right hpq hm
  have hab2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
  have hi : i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 11 := by cases mirror <;> cases outer <;> decide
  have hslot : (repBSlot i == 4) = outer := by cases mirror <;> cases outer <;> rfl
  obtain ⟨hI, hEq⟩ :=
    uBDT_self_eq_integral_selfPhotonPF P he hm i hi hp hpq hT hpT hqT
  have hPoint (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
      π ^ 4 * g / 4 * selfPhotonPF N outer w a b T = F w := by
    rw [selfPhotonPF_eq_vpPhotonT N outer ha (ha.trans hab) hT.le hab2.ne hpT hqT hw]
    change π ^ 4 * g / 4 * ((k / g ^ 3) * F w) = _
    rw [← mul_assoc, self_fiber_prefactor g (sub_ne_zero.mpr hab2.ne'), one_mul]
  have e : (fun x => π ^ 4 * g / 4 *
      selfPhotonPF N (repBSlot i == 4) (simplexPoint x) a b T) =ᵐ[
        volume.restrict (simplexSet 3)] fun x => F (simplexPoint x) := by
    filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with x hx
    rw [hslot]
    exact hPoint _ hx
  have hF : ∀ w : Fin 4 → ℝ, (∀ j, 0 < w j) → ∀ t : ℝ, 0 < t →
      F (t • w) = (t ^ 4)⁻¹ • F w := by
    intro w hw t ht
    simp only [F, selfDressedTerm_smul _ _ _ hw ht, smul_eq_mul, mul_sub]
  refine ⟨(integrableOn_simplex_chengWu_iff (1 : Fin 3) F hF).mp (hI.congr e), ?_⟩
  rw [hEq, integral_congr_ae e, integral_simplex_chengWu (1 : Fin 3) F hF]

private theorem selfDressedTerm_frame (R : ℝ → ℝ) (outer : Bool) (μ : ℝ) (Y z v : ℝ)
    (hY : Y ∈ Ioo 0 1) (hz : 0 < z) (hv : 0 < v) :
    selfDressedTerm R outer μ ![z, Y, v, 1 - Y] =
      selfDocDressed R outer μ Y (z + Y * (1 - Y)) v := by
  let d := 1 - Y
  let a := z + Y * d
  let W := if outer then v else d
  let H := if outer then d else v
  have hd : 0 < d := sub_pos.mpr hY.2
  have ha : 0 < a := add_pos hz (mul_pos hY.1 hd)
  have eS : gS Y d = 1 := by dsimp [gS, d]; ring
  have ea : ga z Y d = a := by rw [ga, eS, one_mul]; rfl
  have eU : gU z Y v d = a + v := by rw [gU, ea, eS, one_mul]
  have eE : gE z Y v d = Y ^ 2 + a ^ 2 / (a + v) := by
    rw [gE, eU, ea]
    field_simp [(add_pos ha hv).ne']
    dsimp [a, d]
    ring
  change z ^ 2 / 2 * (-((selfN1 z Y v d / (6 * gU z Y v d ^ 6)) / W ^ 2) *
      deriv R ((gE z Y v d + μ * H) / W) +
    selfN2 z Y v d / (2 * gU z Y v d ^ 5) / W * R ((gE z Y v d + μ * H) / W)) = _
  simp only [selfN1, selfN2, eU, ea, eS, mul_one]
  rw [eE]
  unfold selfDocDressed selfDocA1 selfDocA2
  change _ = -( _ / W ^ 2) * deriv R ((Y ^ 2 + a ^ 2 / (a + v) + μ * H) / W) +
    _ / W * R ((Y ^ 2 + a ^ 2 / (a + v) + μ * H) / W)
  rw [show a - Y * (1 - Y) = z by dsimp [a, d]; ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem substT_selfDressedTerm (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    substT (fun A v => selfDressedTerm R outer μ ![A, Y, v, 1 - Y])
        (Y * (1 - Y)) z x = selfDressedRadial R outer μ Y x z := by
  simp only [substT, selfDressedRadial]
  rw [selfDressedTerm_frame _ _ _ _ _ _ hY hz]
  have hd : 0 < 1 - x := sub_pos.mpr hx.2
  have hy : 0 < 1 - Y := sub_pos.mpr hY.2
  exact div_pos (mul_pos (add_pos hz (mul_pos hY.1 hy)) hd) hx.1

/-- Both normalized self-energy placements in the radial variables. -/
theorem uBDT_self_eq_integral_selfDressedRadial (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 6 else 7) else (if outer then 10 else 11)
    let a := p / P.m
    let b := q / P.m
    let R := vpPhotonT 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P i p q T).re =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        selfDressedRadial R outer (a ^ 2) Y x z - selfDressedRadial R outer (b ^ 2) Y x z := by
  intro i a b R
  let F := fun Y A v =>
    selfDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y] -
      selfDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y]
  obtain ⟨hI, hEq⟩ :=
    uBDT_self_eq_integral_selfDressedFrame P he hm mirror outer hp hpq hT hpT hqT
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
    unfold Function.uncurry F selfDressedTerm
    simp only [show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 0 = A from
        fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 2 = v from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 3 = 1 - Y from fun _ _ => rfl]
    unfold selfE selfCoef1 selfCoef2 selfN1 selfN2 gE gU ga gS gc
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  rw [(integral_subst_swap (mul_pos hY.1 (sub_pos.mpr hY.2)) hF hYI).2]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  calc
    _ = substT (fun A v => selfDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x -
        substT (fun A v => selfDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x := by simp only [substT, F, sub_mul]
    _ = _ := by rw [substT_selfDressedTerm R outer (a ^ 2) hY hx hz,
      substT_selfDressedTerm R outer (b ^ 2) hY hx hz]

private theorem selfDocRadial_coefficients {Y a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    let v := a * (1 - x) / x
    let r := Y * (1 - Y) / a
    selfDocA1 Y a v * (a / x ^ 2) = (1 - r) ^ 2 * selfK1 Y x ∧
    selfDocA2 Y a v * (a / x ^ 2) = (1 - r) ^ 2 * (a * selfK2 Y x) := by
  intro v r
  have e : a + v = a / x := by dsimp [v]; field_simp [hx.ne']; ring
  constructor
  · unfold selfDocA1 selfK1
    rw [e]
    dsimp only [v, r]
    field_simp [ha.ne', hx.ne']
    ring
  · unfold selfDocA2 selfK2
    rw [e]
    dsimp only [v, r]
    field_simp [ha.ne', hx.ne']
    ring

/-- The two radial coefficients separate the electron width from the
linear and quadratic resolvents. -/
theorem selfDressedRadial_eq (R : ℝ → ℝ) (outer : Bool) (μ : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    let d := 1 - Y
    let c := Y * d
    let a := z + c
    let v := a * (1 - x) / x
    let W := if outer then v else d
    let H := if outer then d else v
    let s := (Y ^ 2 + a * x + μ * H) / W
    selfDressedRadial R outer μ Y x z =
      (1 - c / a) ^ 2 * (selfK1 Y x / W * R s - (a * selfK2 Y x / W ^ 2) * deriv R s) := by
  intro d c a v W H s
  have ha : 0 < a := add_pos hz (mul_pos hY.1 (sub_pos.mpr hY.2))
  have e : a + v = a / x := by dsimp only [v]; field_simp [hx.1.ne']; ring
  have earg : (Y ^ 2 + a ^ 2 / (a + v) + μ * H) / W = s := by
    dsimp only [s]
    rw [e, show a ^ 2 / (a / x) = a * x by field_simp [ha.ne', hx.1.ne']]
  obtain ⟨e₁, e₂⟩ := selfDocRadial_coefficients (Y := Y) ha hx.1
  change (-(selfDocA2 Y a v / W ^ 2) * deriv R ((Y ^ 2 + a ^ 2 / (a + v) + μ * H) / W) +
    selfDocA1 Y a v / W * R ((Y ^ 2 + a ^ 2 / (a + v) + μ * H) / W)) * (a / x ^ 2) = _
  rw [earg]
  calc
    _ = (selfDocA1 Y a v * (a / x ^ 2)) / W * R s -
          (selfDocA2 Y a v * (a / x ^ 2)) / W ^ 2 * deriv R s := by ring
    _ = _ := by
      change selfDocA1 Y a v * (a / x ^ 2) = (1 - c / a) ^ 2 * selfK1 Y x at e₁
      change selfDocA2 Y a v * (a / x ^ 2) = (1 - c / a) ^ 2 * (a * selfK2 Y x) at e₂
      rw [e₁, e₂]
      ring

/-- The single and double resolvent weights on one compact radial slice. -/
noncomputable def selfOuterPhotonSlice (R : ℝ → ℝ) (Y x s : ℝ) : ℝ :=
  x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 * R s +
    x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x)) * deriv R s

/-- The dressed outer slice is bounded by the spectral propagator when
its argument is at least the shell value. -/
theorem abs_selfOuterPhotonSlice_le {p q T Y x s : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hs : shellArg 1 x ≤ s) :
    |selfOuterPhotonSlice (vpPhotonT 1 p q T) Y x s| ≤ (4 * x ^ 2) / (s + T) := by
  let d := 1 - Y
  let e := 1 - x
  let u := shellArg 1 x
  have hd : 0 < d := sub_pos.mpr hY.2
  have he : 0 < e := sub_pos.mpr hx.2
  have he₁ : e ≤ 1 := sub_le_self _ hx.1.le
  have hed : e * d ≤ d := mul_le_of_le_one_left hd.le he₁
  have hed₁ : e * d ≤ 1 := hed.trans (sub_le_self _ hY.1.le)
  have hY₀ := hY.1.le
  have hx₀ := hx.1.le
  have eu : u = x ^ 2 / e := by simp [u, shellArg, photonVar, e]
  have hu : 0 < u := eu ▸ div_pos (sq_pos_of_pos hx.1) he
  have hs₀ := hu.trans_le hs
  have hR₀ := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs₀.le
  have hR : vpPhotonT 1 p q T s ≤ 1 / (s + T) := by
    simpa only [one_pow, mul_one] using vpPhotonT_le_single one_pos hp hpq hT hs₀.le
  have hD : u * |deriv (vpPhotonT 1 p q T) s| ≤ 3 / (s + T) := by
    refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
    simpa only [one_pow, mul_one] using mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs₀
  let A := x ^ 2 * (3 * Y + 2 * (e * d)) / 2
  let B := x ^ 4 * (2 + e * d) / (4 * e)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hA : A ≤ 3 / 2 * x ^ 2 := by
    have H : 3 * Y + 2 * (e * d) ≤ 3 := by dsimp only [d] at hed; linarith only [hed, hY.2]
    have := mul_le_mul_of_nonneg_left H (sq_nonneg x)
    dsimp only [A]
    nlinarith only [this]
  have hB : B ≤ (3 / 4 * x ^ 2) * u := by
    rw [eu]
    dsimp only [B]
    apply (div_le_iff₀ (by positivity : 0 < 4 * e)).2
    have h := mul_le_mul_of_nonneg_left (show 2 + e * d ≤ 3 by linarith only [hed₁])
      (pow_nonneg hx₀ 4)
    convert h using 1
    field_simp [he.ne']
  change |A * vpPhotonT 1 p q T s + B * deriv (vpPhotonT 1 p q T) s| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA₀, abs_of_nonneg hB₀, abs_of_nonneg hR₀]
  calc
    _ ≤ (3 / 2 * x ^ 2) * (1 / (s + T)) + (3 / 4 * x ^ 2) * (3 / (s + T)) := by
      refine add_le_add (mul_le_mul hA hR hR₀ (by positivity)) ?_
      calc
        _ ≤ ((3 / 4 * x ^ 2) * u) * |deriv (vpPhotonT 1 p q T) s| :=
          mul_le_mul_of_nonneg_right hB (abs_nonneg _)
        _ = (3 / 4 * x ^ 2) * (u * |deriv (vpPhotonT 1 p q T) s|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (15 / 4 * x ^ 2) / (s + T) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) (add_pos hs₀ hT).le


/-- The heavy-log coefficient of the outer radial form for one mirror. -/
theorem integral_selfOuterPhotonSlice_coefficient {p q T : ℝ}
    (hp : 0 < p) (hreg : p ≤ q) (hT : 0 < T) :
    let R := vpPhotonT 1 p q T
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    let L := fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (shellArg 1 u.2)
    Integrable L (ν.prod ν) ∧ (∫ u, L u ∂ν.prod ν) =
      (3 * (∫ x in (0 : ℝ)..1, x * deriv (fun s => s * R s) (shellArg 1 x)) -
        ∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 := by
  intro R ν L
  let s := shellArg 1
  let Q := fun x => R (s x)
  let D := fun x => deriv R (s x)
  let W := fun x => x * (Q x + s x * D x)
  let F := fun x => x ^ 2 * Q x
  let U := fun x => x ^ 2 * (5 - 2 * x) / 4 * Q x + x ^ 4 * (5 - x) / (8 * (1 - x)) * D x
  let g := fun x : ℝ => x ^ 2 * ((1 - x) * (3 - x)) / 2
  have hs {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < s x := by
    simpa only [s, shellArg, photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hR : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hS : Measurable s := by unfold s shellArg photonVar; fun_prop
  have hL : Measurable L := by
    change Measurable (fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (s u.2))
    unfold selfOuterPhotonSlice
    fun_prop
  have hQ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ‖Q x‖ ≤ 1 / T := by
    rw [show Q x = R (s x) by rfl, Real.norm_of_nonneg
      (vpPhotonT_nonneg hp (hp.trans_le hreg) hT one_pos (hs hx).le)]
    refine (show R (s x) ≤ 1 / (s x + T) by
      simpa only [one_pow, mul_one] using vpPhotonT_le_single one_pos hp hreg hT (hs hx).le
      ).trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left (hs hx).le))
  have hLI : Integrable L (ν.prod ν) := by
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 4 / T) (by simp [ν])
      hL.aestronglyMeasurable ?_
    simp only [Measure.restrict_univ, ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    rw [Real.norm_eq_abs]
    have h := abs_selfOuterPhotonSlice_le hp hreg hT hu.1 hu.2 le_rfl
    refine h.trans ((div_le_div_of_nonneg_right ?_ (add_pos (hs hu.2) hT).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left (hs hu.2).le)))
    nlinarith only [pow_le_one₀ hu.2.1.le hu.2.2.le (n := 2)]
  have hw {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      x * deriv (fun u => u * R u) (s x) = W x := by
    have hd := (hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hreg) hT (hs hx))
    have hDR : HasDerivAt R (D x) (s x) := hd.differentiableAt.hasDerivAt
    have H := (hasDerivAt_id' (s x)).mul hDR
    change HasDerivAt (fun u => u * R u) (1 * Q x + s x * D x) (s x) at H
    simpa only [W, one_mul] using congrArg (x * ·) H.deriv
  have hFI : IntervalIntegrable F volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp)
      (show Measurable F from by unfold F Q; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [show F x = x ^ 2 * Q x by rfl, norm_mul, Real.norm_of_nonneg (sq_nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg (Q x)) (pow_le_one₀ hx.1.le hx.2.le)).trans (hQ hx)
  have hWI : IntervalIntegrable W volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine Measure.integrableOn_of_bounded (M := 4 / T) (by simp)
      (show Measurable W from by unfold W Q D; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_abs_deriv_vpPhotonT_le one_pos hp hreg hT (hs hx)
    have h' : s x * ‖D x‖ ≤ 3 / T := by
      rw [Real.norm_eq_abs]
      exact (by simpa only [one_pow, mul_one] using h : _ ≤ 3 / (s x + T)).trans
        (div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left (hs hx).le))
    have hs₀ := (hs hx).le
    rw [show W x = x * (Q x + s x * D x) by rfl, norm_mul, Real.norm_of_nonneg hx.1.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx.2.le).trans (norm_add_le _ _ |>.trans ?_)
    rw [norm_mul, Real.norm_of_nonneg hs₀]
    exact (add_le_add (hQ hx) h').trans_eq (by ring)
  have eU (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (∫ Y, L (Y, x) ∂ν) = U x := by
    let A := x ^ 2 * (1 + 2 * x) / 2 * Q x - x ^ 4 / 4 * D x
    let B := x ^ 2 * (1 - x) * Q x + x ^ 4 * (3 - x) / (4 * (1 - x)) * D x
    have hx' := (sub_pos.mpr hx.2).ne'
    have e (Y : ℝ) : L (Y, x) = A * Y + B := by
      unfold L selfOuterPhotonSlice
      change x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 * Q x +
        x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x)) * D x = _
      dsimp only [A, B]
      field_simp [hx']
      ring
    simp_rw [e]
    change (∫ Y in Ioo (0 : ℝ) 1, A * Y + B) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (f := fun Y : ℝ => A * Y)
        ((continuous_id.const_mul A).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    norm_num only [one_pow, zero_pow, sub_zero, sub_self, smul_eq_mul, one_mul]
    dsimp only [A, B, U]
    have hn : 4 - x * 4 ≠ 0 := by linarith only [hx.2]
    field_simp [hx', hn]
    ring
  have heU : (fun x => ∫ Y, L (Y, x) ∂ν) =ᵐ[ν] U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using eU x hx
  have hUI : IntervalIntegrable U volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hLI.integral_prod_right.congr heU)
  have hg : Continuous g := by unfold g; fun_prop
  have hlim {b : ℝ} {l : Filter ℝ} (hb : Tendsto id l (nhds b))
      (h : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1) (hgb : g b = 0) :
      Tendsto (fun x => g x * Q x) l (nhds 0) := by
    apply squeeze_zero_norm' ?_
      (show Tendsto (fun x => ‖g x‖ * (1 / T)) l (nhds 0) by
        simpa only [hgb, norm_zero, zero_mul, Function.comp_def, id_eq] using
          ((hg.continuousAt.tendsto.comp hb).norm.mul_const (1 / T)))
    filter_upwards [h] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hQ hx) (norm_nonneg _)
  have hdiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => g x * Q x) (3 * W x - F x - 4 * U x) x := by
    have hx' := (sub_pos.mpr hx.2).ne'
    have hId := hasDerivAt_id' x
    have h₀ : HasDerivAt s (x * (2 - x) / (1 - x) ^ 2) x := by
      rw [show s = fun v => v ^ 2 / (1 - v) by funext v; simp [s, shellArg, photonVar]]
      have H := (hId.pow 2).div (hId.const_sub 1) hx'
      convert H using 1
      simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have h₁ : HasDerivAt g (3 * x - 6 * x ^ 2 + 2 * x ^ 3) x := by
      have H := ((hId.pow 2).mul ((hId.const_sub 1).mul (hId.const_sub 3))).div_const 2
      convert H using 1
      simp only [Pi.mul_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hd := hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hreg) hT (hs hx)
    have hDR : HasDerivAt R (D x) (s x) := hd.differentiableAt.hasDerivAt
    have H := h₁.mul (hDR.comp x h₀)
    change HasDerivAt (fun x => g x * Q x)
      ((3 * x - 6 * x ^ 2 + 2 * x ^ 3) * Q x + g x * (D x * (x * (2 - x) / (1 - x) ^ 2))) x at H
    convert H using 1
    dsimp only [W, F, U, g]
    have es : s x = x ^ 2 / (1 - x) := by simp [s, shellArg, photonVar]
    rw [es]
    field_simp [hx']
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0 : ℝ) < 1) hdiff
    (((hWI.const_mul 3).sub hFI).sub (hUI.const_mul 4))
    (hlim (tendsto_id.mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsGT zero_lt_one) (by norm_num [g]))
    (hlim (tendsto_id.mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsLT zero_lt_one) (by norm_num [g]))
  rw [intervalIntegral.integral_sub ((hWI.const_mul 3).sub hFI) (hUI.const_mul 4),
    intervalIntegral.integral_sub (hWI.const_mul 3) hFI,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  refine ⟨hLI, ?_⟩
  rw [← integral_prod_swap L, integral_prod (fun u => L u.swap) hLI.swap]
  simp only [Prod.swap_prod_mk]
  rw [integral_congr_ae heU]
  change (∫ x in Ioo (0 : ℝ) 1, U x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_congr_ae (f := fun x => x * deriv (fun u => u * R u) (s x))
    (g := W) (by
      filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
      rw [uIoc_of_le zero_le_one] at hx
      exact hw ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩)]
  linarith only [e]

end QED.ChainProof.SetCRegDisp

end
