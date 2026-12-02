/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I15Family
public import QED.ThreeLoopD.SetDMastersI15Def
import QED.DimReg.ThreeLoopVal8D8SunriseChange
import QED.DimReg.BetaPrimeNested

/-!
# The Schwinger sunrise integral in Feynman coordinates

The positive ray in `QED/DimReg/ThreeLoopVal8D8SunriseChange.lean`
integrates to the Gamma factor of the unsubtracted sunrise.
-/

public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private def i15c (x : ℝ) : ℝ := x * (1 - x)

private noncomputable def i15RayCoeff (x u : ℝ) : ℝ := i9Poly x u 1 / i15c x

private theorem i15c_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < i15c x :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

private theorem i15RayCoeff_pos {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < i15RayCoeff x u := by
  have hc := i15c_pos hx
  have hu₀ := hu.1
  unfold i15RayCoeff i9Poly
  change 0 < (i15c x * (1 - u) ^ 2 + u * 1) / i15c x
  positivity

private noncomputable def i15RayDensity (ε : ℂ) (x u r : ℝ) : ℂ :=
  ((i15c x : ℂ) ^ (-ε) * (u : ℂ) ^ (ε - 1)) *
    ((r : ℂ) ^ (2 * ε - 1 - 1) * exp (-((i15RayCoeff x u * r : ℝ) : ℂ)))

private theorem d8I15Sunrise_pull (ε : ℂ) {y : Fin 3 → ℝ} (hy : y ∈ d8SunriseDom) :
    (y 2 ^ 2 * y 1 / (y 0 * (1 - y 0)) ^ 2 : ℝ) •
      d8I15SunriseSchwinger (2 - ε) (d8SunriseMap y) = i15RayDensity ε (y 0) (y 1) (y 2) := by
  let x := y 0
  let u := y 1
  let r := y 2
  let c := i15c x
  let a := r * u / (1 - x)
  let b := r * u / x
  let z := r * (1 - u)
  have hx : 0 < x := hy.1.1
  have hx' : 0 < 1 - x := sub_pos.mpr hy.1.2
  have hu : 0 < u := hy.2.1.1
  have hr : 0 < r := hy.2.2
  have hc : 0 < c := i15c_pos hy.1
  have hab : a + b = r * u / c := by
    dsimp [a, b, c, i15c]
    field_simp [hx.ne', hx'.ne']
    ring
  have hU : d8I15SunriseU (d8SunriseMap y) = r ^ 2 * u / c := by
    change a * b + (a + b) * z = _
    rw [hab]
    dsimp [a, b, z, c, i15c]
    field_simp [hx.ne', hx'.ne']
    ring
  have hR : a + b + (a + b) * z ^ 2 / d8I15SunriseU (d8SunriseMap y) =
      i15RayCoeff x u * r := by
    rw [hab, hU]
    dsimp [z, i15RayCoeff, i9Poly]
    change r * u / c + (r * u / c) * (r * (1 - u)) ^ 2 / (r ^ 2 * u / c) =
      (c * (1 - u) ^ 2 + u * 1) / c * r
    field_simp [hc.ne', hr.ne', hu.ne']
    ring
  unfold d8I15SunriseSchwinger i15RayDensity
  change (r ^ 2 * u / c ^ 2 : ℝ) •
    (↑(d8I15SunriseU (d8SunriseMap y)) ^ (-(2 - ε)) *
      exp (-((a + b + (a + b) * z ^ 2 / d8I15SunriseU (d8SunriseMap y) : ℝ) : ℂ))) = _
  rw [hR, hU, Complex.real_smul]
  rw [show -(2 - ε) = ε - 2 by ring,
    show r ^ 2 * u / c = r ^ 2 * u * c⁻¹ by rw [div_eq_mul_inv],
    ofReal_mul_inv_cpow (by positivity) hc]
  rw [cpow_ofReal_mul (pow_nonneg hr.le _) hu.le]
  have hsq (v : ℝ) (hv : 0 < v) (d : ℂ) :
      ((v ^ 2 : ℝ) : ℂ) ^ d = (v : ℂ) ^ (2 * d) := by
    rw [pow_two, cpow_ofReal_mul hv.le hv.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hv.ne')]
    congr 1
    ring
  rw [hsq r hr]
  push_cast
  rw [div_eq_mul_inv]
  let R : ℂ := r
  let U : ℂ := u
  let C : ℂ := c
  have h1 : R ^ (2 : ℕ) * R ^ (2 * (ε - 2)) = R ^ (2 * ε - 1 - 1) := by
    rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne')]
    congr 1
    push_cast
    ring
  have h2 : U * U ^ (ε - 2) = U ^ (ε - 1) := by
    nth_rw 1 [← cpow_one U]
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]
    congr 1
    ring
  have h3 : (C ^ (2 : ℕ))⁻¹ * C ^ (-(ε - 2)) = C ^ (-ε) := by
    rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne')]
    congr 1
    push_cast
    ring
  rw [← h1, ← h2, ← h3]
  ring

private theorem i15Ray_set_preimage :
    LPChange.splitLast 2 ⁻¹'
        (Ioi (0 : ℝ) ×ˢ {x : Fin 2 → ℝ | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}) =
      d8SunriseDom := by
  ext y
  rw [mem_preimage, LPChange.splitLast_apply]
  change ((0 < y 2) ∧ (y 0 ∈ Ioo 0 1 ∧ y 1 ∈ Ioo 0 1)) ↔
    (y 0 ∈ Ioo 0 1 ∧ y 1 ∈ Ioo 0 1 ∧ 0 < y 2)
  tauto

private theorem i15Ray_integral {ε : ℂ} (ha : 1 / 2 < ε.re)
    {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ r in Ioi (0 : ℝ), i15RayDensity ε x u r) =
      Gamma (2 * ε - 1) * (i15Wt ε x u * (i9Poly x u 1 : ℂ) ^ (1 - 2 * ε)) := by
  have hc := i15c_pos hx
  have hP : 0 < i9Poly x u 1 := by
    change 0 < i15c x * (1 - u) ^ 2 + u * 1
    have hu₀ := hu.1
    positivity
  have hA : 0 < (2 * ε - 1).re := by norm_num [sub_re, mul_re]; linarith
  unfold i15RayDensity
  rw [integral_const_mul, SchwingerProj.integral_ray hA (i15RayCoeff_pos hx hu), i15RayCoeff,
    div_eq_mul_inv, ofReal_mul_inv_cpow hP.le hc, show -(2 * ε - 1) = 1 - 2 * ε by ring]
  unfold i15Wt
  have h : (i15c x : ℂ) ^ (-ε) * (i15c x : ℂ) ^ (-(1 - 2 * ε)) =
      (i15c x : ℂ) ^ (ε - 1) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne')]
    congr 1
    ring
  change _ = Gamma (2 * ε - 1) *
    ((i15c x : ℂ) ^ (ε - 1) * (u : ℂ) ^ (ε - 1) * (i9Poly x u 1 : ℂ) ^ (1 - 2 * ε))
  rw [← h]
  ring

/-- At absolutely convergent dimensions the Schwinger sunrise gives the unsubtracted
two-dimensional integral in the definition of I₁₅. -/
theorem d8I15Sunrise_eq_i15Feyn {ε : ℂ} (ha : 1 / 2 < ε.re)
    (hI : IntegrableOn (d8I15SunriseSchwinger (2 - ε)) (posOrthant 3)) :
    (∫ x in posOrthant 3, d8I15SunriseSchwinger (2 - ε) x) =
      Gamma (2 * ε - 1) * i15Feyn ε := by
  let A : Set (Fin 2 → ℝ) := {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}
  let f (z : ℝ × (Fin 2 → ℝ)) := i15RayDensity ε (z.2 0) (z.2 1) z.1
  let e := LPChange.splitLast 2
  have hm : MeasurePreserving e volume (volume.prod volume) :=
    LPChange.measurePreserving_splitLast (m := 2)
  have hmp : e ⁻¹' (Ioi (0 : ℝ) ×ˢ A) = d8SunriseDom := i15Ray_set_preimage
  have he (y : Fin 3 → ℝ) (hy : y ∈ d8SunriseDom) :
      (y 2 ^ 2 * y 1 / (y 0 * (1 - y 0)) ^ 2 : ℝ) •
        d8I15SunriseSchwinger (2 - ε) (d8SunriseMap y) = f (e y) := d8I15Sunrise_pull ε hy
  have h := (d8_integrableOn_sunrise_change _).mp hI
  have h' := h.congr_fun he measurableSet_d8SunriseDom
  change IntegrableOn (f ∘ e) d8SunriseDom at h'
  rw [← hmp, hm.integrableOn_comp_preimage e.measurableEmbedding] at h'
  rw [d8_integral_sunrise_change, setIntegral_congr_fun measurableSet_d8SunriseDom he,
    ← hmp, hm.setIntegral_preimage_emb e.measurableEmbedding]
  unfold IntegrableOn at h'
  rw [← Measure.prod_restrict] at h' ⊢
  rw [integral_prod_symm _ h']
  have hA : MeasurableSet A := ((measurable_pi_apply 0) measurableSet_Ioo).inter
    ((measurable_pi_apply 1) measurableSet_Ioo)
  have hQ : (∫ x in A, ∫ r in Ioi (0 : ℝ), f (r, x)) =
      ∫ x in A, Gamma (2 * ε - 1) *
        (i15Wt ε (x 0) (x 1) * (i9Poly (x 0) (x 1) 1 : ℂ) ^ (1 - 2 * ε)) :=
    setIntegral_congr_fun hA fun x hx => i15Ray_integral ha hx.1 hx.2
  rw [hQ, integral_const_mul]
  congr 1
  let p : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving p volume volume := volume_preserving_finTwoArrow ℝ
  have hpA : p ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) = A := rfl
  rw [← hpA]
  exact hp.setIntegral_preimage_emb p.measurableEmbedding
    (fun z : ℝ × ℝ => i15Wt ε z.1 z.2 * (i9Poly z.1 z.2 1 : ℂ) ^ (1 - 2 * ε)) _

end QED.ThreeLoopD
