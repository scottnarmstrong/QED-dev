/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8BubbleFamily
public import QED.ThreeLoopD.SetDMastersD8I8Fibers
public import QED.ThreeLoopD.SetDMastersI8RemAnalytic
import QED.ThreeLoopD.SetDMastersD8I8Angular
import QED.DimReg.ThreeLoopVal8D8AngularGaussian
import QED.DimReg.BetaPrimeNested
import QED.ThreeLoopD.SetDMastersI8Ang

/-!
# The two orders of integration for I₈

Integrating squared momentum and angle first gives the Symanzik Schwinger
integral. Integrating the Schwinger variables first gives the radial master.
-/

public section

open Complex Filter MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private noncomputable def i8Pairs : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 4)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)))).trans
      MeasurableEquiv.prodAssoc.symm

private theorem i8Pairs_preserving : MeasurePreserving i8Pairs volume volume := by
  exact volume_preserving_prodAssoc.symm.comp
    (((MeasurePreserving.id volume).prod
      (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 4)))

private noncomputable def i8Coordinates : (Fin 5 → ℝ) ≃ᵐ D8I8Params :=
  ((LPChange.splitLast 4).trans ((MeasurableEquiv.refl ℝ).prodCongr i8Pairs)).trans
    (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc)

private theorem i8Coordinates_preserving : MeasurePreserving i8Coordinates volume volume := by
  exact (volume_preserving_prodAssoc.comp Measure.measurePreserving_swap).comp
    (((MeasurePreserving.id volume).prod i8Pairs_preserving).comp
      (LPChange.measurePreserving_splitLast (m := 4)))

private theorem i8Coordinates_dom : i8Coordinates ⁻¹' d8I8ParamsDom = posOrthant 5 := by
  ext x
  rw [mem_posOrthant]
  change (0 < x 0 ∧ 0 < x 1) ∧ (0 < x 2 ∧ 0 < x 3) ∧ 0 < x 4 ↔ _
  constructor
  · intro hx i
    fin_cases i
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2.1.1
    · exact hx.2.1.2
    · exact hx.2.2
  · intro hx
    exact ⟨⟨hx 0, hx 1⟩, ⟨hx 2, hx 3⟩, hx 4⟩

private noncomputable def i8RateSum (p : D8I8Params) : ℝ :=
  p.2.2 + p.1.1 * p.1.2 / (p.1.1 + p.1.2) + p.2.1.1 * p.2.1.2 / (p.2.1.1 + p.2.1.2)

private noncomputable def i8BubbleConst (ε : ℂ) (p : D8I8Params) : ℂ :=
  ((p.1.1 + p.1.2 : ℝ) : ℂ) ^ (ε - 2) * ((p.2.1.1 + p.2.1.2 : ℝ) : ℂ) ^ (ε - 2) *
    exp (-((p.1.1 + p.1.2 + (p.2.1.1 + p.2.1.2) : ℝ) : ℂ))

private theorem i8Joint_eq_angular (ε : ℂ) (q : ℝ × ℝ) (p : D8I8Params) :
    d8I8Joint ε q p = i8BubbleConst ε p * d8AngularGaussian (2 - ε) (i8RateSum p) p.2.2 q := by
  unfold d8I8Joint d8I8RadialWt d8AngularGaussian d8BubbleRay d8I8Rate i8BubbleConst i8RateSum
  rw [show 2 - ε - 1 = 1 - ε by ring, show 2 - ε - 3 / 2 = 1 / 2 - ε by ring]
  let S := p.1.1 + p.1.2
  let T := p.2.1.1 + p.2.1.2
  let c := p.1.1 * p.1.2 / S
  let k := p.2.1.1 * p.2.1.2 / T
  let u := p.2.2
  let t := q.1
  let a := Real.sqrt t * q.2
  have E : -((S + t * c : ℝ) : ℂ) + (-((T + t * k : ℝ) : ℂ)) +
      (-((t : ℂ) - I * ((2 * Real.sqrt t * q.2 : ℝ) : ℂ)) * (u : ℂ)) =
      -((S + T : ℝ) : ℂ) + (-(((u + c + k) * t : ℝ) : ℂ)) + I * (2 * u : ℝ) * (a : ℝ) := by
    unfold a
    push_cast
    ring
  have H := congrArg Complex.exp E
  simp only [exp_add] at H
  generalize hS : ((S : ℝ) : ℂ) ^ (ε - 2) = s at ⊢
  generalize hT : ((T : ℝ) : ℂ) ^ (ε - 2) = v at ⊢
  change _ * (s * exp (-((S + t * c : ℝ) : ℂ)) *
    (v * exp (-((T + t * k : ℝ) : ℂ)) * _)) =
      (s * v * exp (-((S + T : ℝ) : ℂ))) * _
  linear_combination
    ((q.1 : ℂ) ^ (1 - ε) * ((1 - q.2 ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε) * s * v) * H

private theorem i8Schwinger_factor (ε : ℂ) {x : Fin 5 → ℝ} (hx : x ∈ posOrthant 5) :
    let p := i8Coordinates x
    (d8BubbleFamily true).schwIntegrand (fun _ => 1) (d8UnitDim ε) x =
      i8BubbleConst ε p * ((i8RateSum p : ℂ) ^ (-(2 - ε)) *
        exp (-((p.2.2 ^ 2 / i8RateSum p : ℝ) : ℂ))) := by
  dsimp only
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let v := x 4
  let S := a + b
  let T := c + d
  let W := v + a * b / S + c * d / T
  have h := mem_posOrthant.mp hx
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hd := h 3
  have hv := h 4
  have hS : 0 < S := add_pos ha hb
  have hT : 0 < T := add_pos hc hd
  have hW : 0 < W := by
    unfold W
    exact add_pos (add_pos hv (div_pos (mul_pos ha hb) hS)) (div_pos (mul_pos hc hd) hT)
  have hU : d8BubbleU x = S * T * W := by
    change S * T * v + a * b * T + c * d * S = _
    dsimp [W]
    field_simp [hS.ne', hT.ne']
  have hF : eval x (d8BubbleFamily true).F / d8BubbleU x = S + T + v ^ 2 / W := by
    rw [d8BubbleFamily_evalF, hU]
    change (S * T * W * (S + T) + S * T * v ^ 2) / (S * T * W) = _
    field_simp [hS.ne', hT.ne', hW.ne']
  unfold FeynmanFamily.schwIntegrand
  simp only [sub_self, cpow_zero, Finset.prod_const_one, one_mul, d8BubbleFamily_evalU]
  rw [hF, hU, show -(d8UnitDim ε / 2) = -(2 - ε) by unfold d8UnitDim; ring,
    cpow_ofReal_mul (mul_pos hS hT).le hW.le, cpow_ofReal_mul hS.le hT.le]
  change _ = (((S : ℂ) ^ (ε - 2) * (T : ℂ) ^ (ε - 2)) *
    exp (-((S + T : ℝ) : ℂ))) * ((W : ℂ) ^ (-(2 - ε)) * exp (-((v ^ 2 / W : ℝ) : ℂ)))
  rw [show -(2 - ε) = ε - 2 by ring,
    show -((S + T + v ^ 2 / W : ℝ) : ℂ) =
      -((S + T : ℝ) : ℂ) + (-((v ^ 2 / W : ℝ) : ℂ)) by push_cast; ring, exp_add]
  ring

private theorem i8RaySum_pos {p : D8I8Params} (hp : p ∈ d8I8ParamsDom) : 0 < i8RateSum p := by
  have h₀ : 0 < p.1.1 := hp.1.1
  have h₁ : 0 < p.1.2 := hp.1.2
  have h₂ : 0 < p.2.1.1 := hp.2.1.1
  have h₃ : 0 < p.2.1.2 := hp.2.1.2
  have h₄ : 0 < p.2.2 := hp.2.2
  unfold i8RateSum
  positivity

private theorem i8_integralBoth {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ε.re < 1 / 2) :
    Gamma (1 / 2) * Gamma (3 / 2 - ε) *
      (∫ x in posOrthant 5, (d8BubbleFamily true).schwIntegrand (fun _ => 1) (d8UnitDim ε) x) =
      Gamma ε ^ 2 * ∫ q in d8I8RadDom, d8I8RadialWt ε q * i13Bub ε q.1 ^ 2 / d8I8Rate q := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict d8I8RadDom
  let ν := (volume : Measure D8I8Params).restrict d8I8ParamsDom
  let f (z : (ℝ × ℝ) × D8I8Params) := d8I8Joint ε z.1 z.2
  have hI : Integrable f (μ.prod ν) := d8_integrable_i8Joint ha hb
  have hε : 0 < ε.re := (by norm_num : (0 : ℝ) < 1 / 3).trans ha
  have hRad :
      (∫ z, f z ∂μ.prod ν) =
        Gamma ε ^ 2 * ∫ q in d8I8RadDom, d8I8RadialWt ε q * i13Bub ε q.1 ^ 2 / d8I8Rate q := by
    rw [integral_prod f hI]
    change (∫ q in d8I8RadDom, ∫ p in d8I8ParamsDom, d8I8Joint ε q p) = _
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun q hq => d8_integral_i8Fiber hε hq), integral_const_mul]
  have hP : MeasurableSet d8I8ParamsDom :=
    (measurableSet_Ioi.prod measurableSet_Ioi).prod
      ((measurableSet_Ioi.prod measurableSet_Ioi).prod measurableSet_Ioi)
  have hD : 1 / 2 < (2 - ε).re := by norm_num [sub_re]; linarith
  have hAng :
      (∫ z, f z ∂μ.prod ν) =
        ∫ p in d8I8ParamsDom, Gamma (1 / 2) * Gamma (3 / 2 - ε) *
          (i8BubbleConst ε p * ((i8RateSum p : ℂ) ^ (-(2 - ε)) *
            exp (-((p.2.2 ^ 2 / i8RateSum p : ℝ) : ℂ)))) := by
    rw [integral_prod_symm f hI]
    refine setIntegral_congr_fun hP fun p hp => ?_
    change (∫ q in d8I8RadDom, d8I8Joint ε q p) = _
    simp_rw [i8Joint_eq_angular]
    rw [integral_const_mul, (d8_integral_angularGaussian hD (i8RaySum_pos hp) p.2.2).2,
      show 2 - ε - 1 / 2 = 3 / 2 - ε by ring]
    ring
  rw [hAng, ← i8Coordinates_preserving.setIntegral_preimage_emb i8Coordinates.measurableEmbedding,
    i8Coordinates_dom, integral_const_mul] at hRad
  refine Eq.trans ?_ hRad
  congr 1
  exact setIntegral_congr_fun (measurableSet_posOrthant 5) fun _ hx => i8Schwinger_factor ε hx

/-- On the common strip, the joint integral gives the I₈ radial prescription. -/
theorem d8_i8Schwinger_eq_radial {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    (∫ x in posOrthant 5, (d8BubbleFamily true).schwIntegrand (fun _ => 1) (d8UnitDim ε) x) =
      Gamma ε ^ 2 / Gamma (2 - ε) * ∫ t in Ioi (0 : ℝ), i8RemInt1 t ε := by
  have hε : ε.re < 1 / 2 := (re_le_norm ε).trans_lt hb
  let f (q : ℝ × ℝ) := d8I8RadialWt ε q * i13Bub ε q.1 ^ 2 / d8I8Rate q
  have hI := (d8_integrable_i8Joint ha hε).integral_prod_left
  have hNZ := Gamma_ne_zero_of_re_pos ((by norm_num : (0 : ℝ) < 1 / 3).trans ha)
  have hF : IntegrableOn f d8I8RadDom := by
    have H := hI.const_mul ((Gamma ε ^ 2)⁻¹)
    refine H.congr (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      fun q hq => ?_)
    change (Gamma ε ^ 2)⁻¹ * (∫ p in d8I8ParamsDom, d8I8Joint ε q p) = f q
    rw [d8_integral_i8Fiber ((by norm_num : (0 : ℝ) < 1 / 3).trans ha) hq, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hNZ), one_mul]
  have he := i8_integralBoth ha hε
  change _ = Gamma ε ^ 2 * ∫ q in d8I8RadDom, f q at he
  unfold IntegrableOn d8I8RadDom at hF
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  have hdir : (∫ q in d8I8RadDom, f q) =
      (Gamma (1 / 2) * Gamma (3 / 2 - ε) / Gamma (2 - ε)) *
        ∫ t in Ioi (0 : ℝ), i8RemInt1 t ε := by
    unfold d8I8RadDom
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod f hF]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have H (z : ℝ) : f (t, z) =
        ((t : ℂ) ^ (1 - ε) * i13Bub ε t ^ 2) * (i8Wt ε z * (d8I8Rate (t, z))⁻¹) := by
      unfold f d8I8RadialWt i8Wt
      simp only [div_eq_mul_inv]
      ring
    simp_rw [H]
    rw [integral_const_mul, d8_i8_angular_eq hb ht, i8RemInt1]
    ring
  rw [hdir] at he
  obtain ⟨_, _, h2, h3, h1⟩ := i8_Gamma_facts hb
  apply mul_left_cancel₀ (mul_ne_zero h1 h3)
  rw [he]
  ring

end QED.ThreeLoopD
