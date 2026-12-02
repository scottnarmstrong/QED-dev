/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I5Family
public import QED.ThreeLoopD.SetDMastersD8I5Fibers
public import QED.ThreeLoopD.SetDMastersI5RemTaylor
import QED.DimReg.ThreeLoopVal8D8AngularGaussian
import QED.DimReg.BetaPrimeNested
import QED.ThreeLoopD.SetDMastersI8Ang

/-!
# The two orders of integration for I₅

The Fourier Gaussian completes the outer square in the Symanzik
polynomials. Integrating the Schwinger variables first instead gives
the radial master with the massive bubble and on-shell triangle.
-/

public section

open Complex Filter MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private def i5Index : Fin 2 ⊕ (Fin 3 ⊕ Unit) → Fin 6 :=
  Sum.elim (fun i => ![4, 5] i) (Sum.elim (fun i => ![1, 3, 0] i) (fun _ => 2))

private noncomputable def i5IndexEquiv : (Fin 2 ⊕ (Fin 3 ⊕ Unit)) ≃ Fin 6 :=
  Equiv.ofBijective i5Index (by decide +kernel)

private noncomputable def i5Coordinates : (Fin 6 → ℝ) ≃ᵐ D8I5Params :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) i5IndexEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))).trans
      (MeasurableEquiv.finTwoArrow.prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).trans
          ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique Unit ℝ))))

private theorem i5Coordinates_preserving : MeasurePreserving i5Coordinates volume volume := by
  exact ((volume_preserving_finTwoArrow ℝ).prod
      (((MeasurePreserving.id volume).prod (volume_preserving_funUnique Unit ℝ)).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) i5IndexEquiv).symm)

private theorem i5Coordinates_dom : i5Coordinates ⁻¹' d8I5ParamsDom = posOrthant 6 := by
  ext x
  rw [mem_posOrthant]
  change i5Coordinates x ∈ d8I5ParamsDom ↔ _
  constructor
  · intro hx i
    have h := mem_posOrthant.mp hx.2.1
    fin_cases i
    · exact h 2
    · exact h 0
    · exact hx.2.2
    · exact h 1
    · exact hx.1.1
    · exact hx.1.2
  · intro hx
    refine ⟨⟨hx 4, hx 5⟩, mem_posOrthant.mpr ?_, hx 2⟩
    intro i
    fin_cases i
    · exact hx 1
    · exact hx 3
    · exact hx 0

private def i5TriSum (p : D8I5Params) : ℝ := p.2.1 2 + p.2.1 0 + p.2.1 1

private noncomputable def i5RateSum (p : D8I5Params) : ℝ :=
  p.2.2 + p.2.1 2 * (p.2.1 0 + p.2.1 1) / i5TriSum p + p.1.1 * p.1.2 / (p.1.1 + p.1.2)

private noncomputable def i5Fourier (p : D8I5Params) : ℝ :=
  p.2.2 + p.2.1 2 * p.2.1 1 / i5TriSum p

private noncomputable def i5SchwingerConst (ε : ℂ) (p : D8I5Params) : ℂ :=
  ((p.1.1 + p.1.2 : ℝ) : ℂ) ^ (ε - 2) * (i5TriSum p : ℂ) ^ (ε - 2) *
    exp (-((p.1.1 + p.1.2 + p.2.1 1 ^ 2 / i5TriSum p : ℝ) : ℂ))

private theorem i5RateSum_pos {p : D8I5Params} (hp : p ∈ d8I5ParamsDom) : 0 < i5RateSum p := by
  have ha := mem_posOrthant.mp hp.2.1 2
  have hb := mem_posOrthant.mp hp.2.1 0
  have hh := mem_posOrthant.mp hp.2.1 1
  have hc : 0 < p.2.2 := hp.2.2
  have h₀ : 0 < p.1.1 := hp.1.1
  have h₁ : 0 < p.1.2 := hp.1.2
  unfold i5RateSum i5TriSum
  positivity

private theorem i5Joint_eq_angular (ε : ℂ) (q : ℝ × ℝ) {p : D8I5Params} (hp : p ∈ d8I5ParamsDom) :
    d8I5Joint ε q p =
      i5SchwingerConst ε p * d8AngularGaussian (2 - ε) (i5RateSum p) (i5Fourier p) q := by
  let a := p.2.1 2
  let b := p.2.1 0
  let c := p.2.2
  let h := p.2.1 1
  let S := p.1.1 + p.1.2
  let L := i5TriSum p
  let k := p.1.1 * p.1.2 / S
  let t := q.1
  let z := q.2
  let T := i5RateSum p
  let C := i5Fourier p
  have hL : 0 < L := add_pos (add_pos (mem_posOrthant.mp hp.2.1 2)
    (mem_posOrthant.mp hp.2.1 0)) (mem_posOrthant.mp hp.2.1 1)
  have he :
      -((S + t * k : ℝ) : ℂ) +
        (-((((h ^ 2 + a * b * t : ℝ) : ℂ) + ((a * h : ℝ) : ℂ) * i5W t z) / (L : ℂ))) +
        (-(i5W t z) * (c : ℂ)) =
      -((S + h ^ 2 / L : ℝ) : ℂ) + (-((T * t : ℝ) : ℂ)) + I * (2 * C : ℝ) *
        (Real.sqrt t * z : ℝ) := by
    unfold T C i5RateSum i5Fourier i5W
    change _ = _ + (-(((c + a * (b + h) / L + k) * t : ℝ) : ℂ)) +
      I * (2 * (c + a * h / L) : ℝ) * (Real.sqrt t * z : ℝ)
    push_cast
    field_simp [ofReal_ne_zero.mpr hL.ne']
    ring
  have H := congrArg Complex.exp he
  simp only [exp_add] at H
  unfold d8I5Joint d8I8RadialWt d8AngularGaussian d8BubbleRay d8I5Triangle i5SchwingerConst
  rw [show 2 - ε - 1 = 1 - ε by ring, show 2 - ε - 3 / 2 = 1 / 2 - ε by ring]
  change _ * (((S : ℂ) ^ (ε - 2) * exp (-((S + t * k : ℝ) : ℂ))) *
    (((L : ℂ) ^ (ε - 2) *
      exp (-((((h ^ 2 + a * b * t : ℝ) : ℂ) + ((a * h : ℝ) : ℂ) * i5W t z) / (L : ℂ)))) *
      exp (-(i5W t z) * (c : ℂ)))) =
    ((S : ℂ) ^ (ε - 2) * (L : ℂ) ^ (ε - 2) * exp (-((S + h ^ 2 / L : ℝ) : ℂ))) *
      (_ * _ * exp (-((T * t : ℝ) : ℂ)) * exp (I * (2 * C : ℝ) * (Real.sqrt t * z : ℝ)))
  linear_combination
    ((t : ℂ) ^ (1 - ε) * ((1 - z ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε) *
      (S : ℂ) ^ (ε - 2) * (L : ℂ) ^ (ε - 2)) * H

private theorem i5Schwinger_factor (ε : ℂ) {x : Fin 6 → ℝ} (hx : x ∈ posOrthant 6) :
    let p := i5Coordinates x
    d8I5Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) x =
      i5SchwingerConst ε p * ((i5RateSum p : ℂ) ^ (-(2 - ε)) *
        exp (-((i5Fourier p ^ 2 / i5RateSum p : ℝ) : ℂ))) := by
  dsimp only
  let a := x 0
  let b := x 1
  let c := x 2
  let h := x 3
  let S := x 4 + x 5
  let L := a + b + h
  let T := c + a * (b + h) / L + x 4 * x 5 / S
  let p := i5Coordinates x
  have hP : p ∈ d8I5ParamsDom :=
    show x ∈ i5Coordinates ⁻¹' d8I5ParamsDom by rw [i5Coordinates_dom]; exact hx
  have H := mem_posOrthant.mp hx
  have hS : 0 < S := add_pos (H 4) (H 5)
  have hL : 0 < L := add_pos (add_pos (H 0) (H 1)) (H 3)
  have hT : 0 < T := i5RateSum_pos hP
  obtain ⟨hU,hF⟩ := d8I5Family_eval_form H
  change d8I5U x = S * L * T at hU
  change eval x d8I5Family.F / d8I5U x = S + h ^ 2 / L + (c + a * h / L) ^ 2 / T at hF
  unfold FeynmanFamily.schwIntegrand
  simp only [sub_self, cpow_zero, Finset.prod_const_one, one_mul, d8I5Family_evalU]
  rw [hF, hU, show -(d8UnitDim ε / 2) = ε - 2 by unfold d8UnitDim; ring,
    cpow_ofReal_mul (mul_pos hS hL).le hT.le, cpow_ofReal_mul hS.le hL.le]
  let C := c + a * h / L
  change _ = (↑S ^ (ε - 2) * ↑L ^ (ε - 2) * exp (-((S + h ^ 2 / L : ℝ) : ℂ))) *
    ((T : ℂ) ^ (-(2 - ε)) * exp (-((C ^ 2 / T : ℝ) : ℂ)))
  rw [show -(2 - ε) = ε - 2 by ring,
    show -((S + h ^ 2 / L + C ^ 2 / T : ℝ) : ℂ) =
      -((S + h ^ 2 / L : ℝ) : ℂ) + (-((C ^ 2 / T : ℝ) : ℂ)) by push_cast; ring, exp_add]
  ring

private noncomputable def i5AngularDensity (ε : ℂ) (q : ℝ × ℝ) : ℂ :=
  d8I8RadialWt ε q * i13Bub ε q.1 * i5Tri ε q.1 (i5W q.1 q.2) / i5W q.1 q.2

private theorem i5_integralBoth {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 40) :
    Gamma (1 / 2) * Gamma (3 / 2 - ε) *
      (∫ x in posOrthant 6, d8I5Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) x) =
      (Gamma ε * Gamma (1 + ε)) * ∫ q in d8I8RadDom, i5AngularDensity ε q := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict d8I8RadDom
  let ν := (volume : Measure D8I5Params).restrict d8I5ParamsDom
  let f (z : (ℝ × ℝ) × D8I5Params) := d8I5Joint ε z.1 z.2
  have hI : Integrable f (μ.prod ν) := d8_integrable_i5Joint ha hb
  have hn : ‖ε‖ ≤ 1 / 4 := hb.le.trans (by norm_num)
  have hRad :
      (∫ z, f z ∂μ.prod ν) =
        (Gamma ε * Gamma (1 + ε)) * ∫ q in d8I8RadDom, i5AngularDensity ε q := by
    rw [integral_prod f hI]
    change (∫ q in d8I8RadDom, ∫ p in d8I5ParamsDom, d8I5Joint ε q p) = _
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun q hq => d8_integral_i5Fiber ha hn hq), integral_const_mul]
    rfl
  have hP : MeasurableSet d8I5ParamsDom :=
    (measurableSet_Ioi.prod measurableSet_Ioi).prod
      ((measurableSet_posOrthant 3).prod measurableSet_Ioi)
  have hD : 1 / 2 < (2 - ε).re := by norm_num [sub_re]; linarith [re_le_norm ε]
  have hAng :
      (∫ z, f z ∂μ.prod ν) =
        ∫ p in d8I5ParamsDom, Gamma (1 / 2) * Gamma (3 / 2 - ε) *
          (i5SchwingerConst ε p * ((i5RateSum p : ℂ) ^ (-(2 - ε)) *
            exp (-((i5Fourier p ^ 2 / i5RateSum p : ℝ) : ℂ)))) := by
    rw [integral_prod_symm f hI]
    refine setIntegral_congr_fun hP fun p hp => ?_
    change (∫ q in d8I8RadDom, d8I5Joint ε q p) = _
    simp_rw [i5Joint_eq_angular ε _ hp]
    rw [integral_const_mul, (d8_integral_angularGaussian hD (i5RateSum_pos hp) (i5Fourier p)).2,
      show 2 - ε - 1 / 2 = 3 / 2 - ε by ring]
    ring
  rw [hAng, ← i5Coordinates_preserving.setIntegral_preimage_emb i5Coordinates.measurableEmbedding,
    i5Coordinates_dom, integral_const_mul] at hRad
  refine Eq.trans ?_ hRad
  congr 1
  exact setIntegral_congr_fun (measurableSet_posOrthant 6) fun _ hx => i5Schwinger_factor ε hx

private theorem i5Angular_fiber {ε : ℂ} (hb : ‖ε‖ < 1 / 2) (t : ℝ) :
    (∫ z in Ioo (-1 : ℝ) 1, i5AngularDensity ε (t, z)) =
      Gamma (1 / 2) * Gamma (3 / 2 - ε) / Gamma (2 - ε) * i5RemInt1 t ε := by
  have H (z : ℝ) : i5AngularDensity ε (t, z) =
      ((t : ℂ) ^ (1 - ε) * i13Bub ε t) *
        (((1 - z ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε) * i5Tri ε t (i5W t z) / i5W t z) := by
    unfold i5AngularDensity d8I8RadialWt
    simp only [div_eq_mul_inv]
    ring
  simp_rw [H]
  rw [integral_const_mul, i5RemInt1, i5Ker, i5Nrm]
  obtain ⟨_, _, h2, h3, h1⟩ := i8_Gamma_facts hb
  generalize Gamma (3 / 2 - ε) = G at *
  field_simp

/-- At positive real part, the I₅ Schwinger integral is the unsubtracted radial master. -/
theorem d8_i5Schwinger_eq_radial {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 40) :
    IntegrableOn (fun t => i5RemInt1 t ε) (Ioi 0) ∧
      (∫ x in posOrthant 6, d8I5Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) x) =
        Gamma ε * Gamma (1 + ε) / Gamma (2 - ε) * ∫ t in Ioi (0 : ℝ), i5RemInt1 t ε := by
  have hn : ‖ε‖ < 1 / 2 := hb.trans (by norm_num)
  let f := i5AngularDensity ε
  have hI := (d8_integrable_i5Joint ha hb).integral_prod_left
  have hΓ := Gamma_ne_zero_of_re_pos ha
  have hΓ' : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hF : IntegrableOn f d8I8RadDom := by
    have H := hI.const_mul ((Gamma ε * Gamma (1 + ε))⁻¹)
    refine H.congr (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      fun q hq => ?_)
    change (Gamma ε * Gamma (1 + ε))⁻¹ * (∫ p in d8I5ParamsDom, d8I5Joint ε q p) = f q
    rw [d8_integral_i5Fiber ha (hb.le.trans (by norm_num)) hq, ← mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hΓ hΓ'), one_mul]
    rfl
  have he := i5_integralBoth ha hb
  change _ = (Gamma ε * Gamma (1 + ε)) * ∫ q in d8I8RadDom, f q at he
  unfold IntegrableOn d8I8RadDom at hF
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  let G := Gamma (1 / 2) * Gamma (3 / 2 - ε)
  let C := G / Gamma (2 - ε)
  obtain ⟨_, _, h2, h3, h1⟩ := i8_Gamma_facts hn
  have hG : G ≠ 0 := mul_ne_zero h1 h3
  have hC : C ≠ 0 := div_ne_zero hG h2
  have hdir : (∫ q in d8I8RadDom, f q) = C * ∫ t in Ioi (0 : ℝ), i5RemInt1 t ε := by
    unfold d8I8RadDom
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod f hF, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => i5Angular_fiber hn t
  refine ⟨?_, ?_⟩
  · have H := hF.integral_prod_left.const_mul C⁻¹
    refine H.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
    change C⁻¹ * (∫ z in Ioo (-1 : ℝ) 1, f (t, z)) = i5RemInt1 t ε
    have h : (∫ z in Ioo (-1 : ℝ) 1, f (t, z)) = C * i5RemInt1 t ε := i5Angular_fiber hn t
    rw [h, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  · apply mul_left_cancel₀ hG
    rw [he, hdir]
    unfold C
    ring

end QED.ThreeLoopD
