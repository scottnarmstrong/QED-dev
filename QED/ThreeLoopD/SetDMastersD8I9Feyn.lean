/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8BubbleFamily
public import QED.ThreeLoopD.SetDMastersI9Def
import QED.DimReg.ThreeLoopVal8D8I9Change
import QED.ThreeLoopD.SetDMastersI9Analytic
import QED.DimReg.BetaPrimeNested

/-!
# Reduction of the I₉ Schwinger integral

The scale contributes a Gamma function. The massless bubble fraction
contributes a Beta function. The three remaining coordinates give
`i9Feyn` from `QED/ThreeLoopD/SetDMastersI9Def.lean`.
-/

public section

open Complex MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private def i9C (x : ℝ) : ℝ := x * (1 - x)

private noncomputable def i9Angle (ε : ℂ) (k : ℝ) : ℂ := (i9C k : ℂ) ^ (-ε)

private noncomputable def i9Ray (ε : ℂ) (x k y w r : ℝ) : ℂ :=
  (i9Angle ε k * ((i9C x : ℂ) ^ (-ε) * (w : ℂ) ^ (2 * ε - 1) * i9WtY ε y)) *
    ((r : ℂ) ^ (3 * ε - 1 - 1) * exp (-((i9Poly x w y / i9C x * r : ℝ) : ℂ)))

private theorem i9Pair_sum {u x : ℝ} (hx : x ∈ Ioo 0 1) :
    u / (1 - x) + u / x = u / i9C x := by
  unfold i9C
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem i9Pair_mul {u x : ℝ} (hx : x ∈ Ioo 0 1) :
    (u / (1 - x)) * (u / x) = u ^ 2 / i9C x := by
  unfold i9C
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']

private theorem i9_natPow {t : ℝ} (ht : 0 < t) (n : ℕ) (s : ℂ) :
    ((t ^ n : ℝ) : ℂ) ^ s = (t : ℂ) ^ ((n : ℂ) * s) := by
  simpa only [Real.rpow_natCast, ofReal_natCast] using
    (cpow_mul_ofReal_nonneg ht.le (n : ℝ) s).symm

private theorem i9_pow_shift {t : ℝ} (ht : 0 < t) (n : ℕ) (a b : ℂ)
    (h : (n : ℂ) + a = b) : (t : ℂ) ^ n * (t : ℂ) ^ a = (t : ℂ) ^ b := by
  rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), h]

private theorem i9_cpow_pull (ε : ℂ) {c k y w r : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hy : 0 < y) (hy' : 0 < 1 - y) (hw : 0 < w) (hr : 0 < r) :
    ((r ^ 4 * w ^ 3 * y * (1 - y) / (c * k) ^ 2 : ℝ) : ℂ) *
      ((r ^ 3 * w ^ 2 * y * (1 - y) / (c * k) : ℝ) : ℂ) ^ (ε - 2) =
    (k : ℂ) ^ (-ε) * ((c : ℂ) ^ (-ε) * (w : ℂ) ^ (2 * ε - 1) * i9WtY ε y) *
      (r : ℂ) ^ (3 * ε - 1 - 1) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hcp : (↑(c * k) : ℂ) ^ (-(ε - 2)) =
      (c : ℂ) ^ (2 - ε) * (k : ℂ) ^ (2 - ε) := by
    rw [cpow_ofReal_mul hc.le hk.le, show -(ε - 2) = 2 - ε by ring]
  rw [show r ^ 3 * w ^ 2 * y * (1 - y) / (c * k) =
    r ^ 3 * w ^ 2 * y * (1 - y) * (c * k)⁻¹ by rw [div_eq_mul_inv],
    ofReal_mul_inv_cpow (by positivity) (mul_pos hc hk), hcp,
    cpow_ofReal_mul (by positivity) hy'.le, cpow_ofReal_mul (by positivity) hy.le,
    cpow_ofReal_mul (by positivity) (by positivity), i9_natPow hr, i9_natPow hw]
  push_cast
  let R : ℂ := r
  let W : ℂ := w
  let Y : ℂ := y
  let V : ℂ := 1 - (y : ℂ)
  let C : ℂ := c
  let K : ℂ := k
  change R ^ 4 * W ^ 3 * Y * V / (C * K) ^ 2 *
    (((R ^ ((3 : ℂ) * (ε - 2)) * W ^ ((2 : ℂ) * (ε - 2))) *
      Y ^ (ε - 2) * V ^ (ε - 2)) * (C ^ (2 - ε) * K ^ (2 - ε))) =
    K ^ (-ε) * (C ^ (-ε) * W ^ (2 * ε - 1) * i9WtY ε y) * R ^ (3 * ε - 1 - 1)
  have hc'' : C ^ (2 - ε) / C ^ 2 = C ^ (-ε) := by
    rw [← cpow_natCast, ← cpow_sub _ _ hc']
    congr 1
    ring
  have hk'' : K ^ (2 - ε) / K ^ 2 = K ^ (-ε) := by
    rw [← cpow_natCast, ← cpow_sub _ _ hk']
    congr 1
    ring
  have hR := i9_pow_shift hr 4 (3 * (ε - 2)) (3 * ε - 1 - 1) (by push_cast; ring)
  have hW := i9_pow_shift hw 3 (2 * (ε - 2)) (2 * ε - 1) (by push_cast; ring)
  have hY := i9_pow_shift hy 1 (ε - 2) (ε - 1) (by push_cast; ring)
  have hV := i9_pow_shift hy' 1 (ε - 2) (ε - 1) (by push_cast; ring)
  simp only [pow_one, ofReal_sub, ofReal_one] at hY hV
  unfold i9WtY
  push_cast
  change _ = K ^ (-ε) * (C ^ (-ε) * W ^ (2 * ε - 1) *
    (Y ^ (ε - 1) * V ^ (ε - 1))) * R ^ (3 * ε - 1 - 1)
  rw [← hR, ← hW, ← hY, ← hV, ← hc'', ← hk'', mul_pow]
  ring

private theorem i9Ray_pull (ε : ℂ) {p : Fin 5 → ℝ} (hp : p ∈ d8I9Dom) :
    d8I9Jac p • (d8BubbleFamily false).schwIntegrand (fun _ => 1) (d8UnitDim ε) (d8I9Map p) =
      i9Ray ε (p 0) (p 1) (p 2) (p 3) (p 4) := by
  let x := p 0
  let k := p 1
  let y := p 2
  let w := p 3
  let r := p 4
  let c := i9C x
  let e := i9C k
  let u := r * w * y
  let v := r * w * (1 - y)
  let t := r * (1 - w)
  let q := d8I9Map p
  obtain ⟨hx, hk, hy, hw, hr⟩ := hp
  have hc : 0 < c := i9_c_pos hx
  have he : 0 < e := i9_c_pos hk
  have hy₀ : 0 < y := hy.1
  have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
  have hw₀ : 0 < w := hw.1
  have hr₀ : 0 < r := hr
  have ha : q 0 + q 1 = u / c := i9Pair_sum hx
  have hb : q 2 + q 3 = v / e := i9Pair_sum hk
  have hA : q 0 * q 1 = u ^ 2 / c := i9Pair_mul hx
  have hB : q 2 * q 3 = v ^ 2 / e := i9Pair_mul hk
  have ht : q 4 = t := rfl
  have hU : d8BubbleU q = r ^ 3 * w ^ 2 * y * (1 - y) / (c * e) := by
    rw [d8BubbleU, ha, hb, hA, hB, ht]
    field_simp [hc.ne', he.ne']
    dsimp [t, u, v]
    ring
  have hF : eval q (d8BubbleFamily false).F / d8BubbleU q = i9Poly x w y / c * r := by
    rw [d8BubbleFamily_evalF]
    simp only [Bool.false_eq_true, ite_false]
    rw [ha, hb, ht, hU]
    unfold i9Poly
    change (r ^ 3 * w ^ 2 * y * (1 - y) / (c * e) * (u / c) + u / c * (v / e) * t ^ 2) /
      (r ^ 3 * w ^ 2 * y * (1 - y) / (c * e)) = (c * (1 - w) ^ 2 + w * y) / c * r
    field_simp [hc.ne', he.ne', hr₀.ne', hw₀.ne', hy₀.ne', hy₁.ne']
    dsimp [u, v, t]
    ring
  unfold FeynmanFamily.schwIntegrand
  simp only [sub_self, cpow_zero, Finset.prod_const_one, one_mul, d8BubbleFamily_evalU]
  change d8I9Jac p •
    ((d8BubbleU q : ℂ) ^ (-(d8UnitDim ε / 2)) *
      exp (-((eval q (d8BubbleFamily false).F / d8BubbleU q : ℝ) : ℂ))) = _
  rw [hF, hU, show -(d8UnitDim ε / 2) = ε - 2 by unfold d8UnitDim; ring, Complex.real_smul]
  unfold i9Ray i9Angle
  change _ = _ * (_ * exp (-((i9Poly x w y / c * r : ℝ) : ℂ)))
  rw [← mul_assoc, ← mul_assoc]
  change (((r ^ 4 * w ^ 3 * y * (1 - y) / (c * e) ^ 2 : ℝ) : ℂ) * _) * _ = _
  rw [i9_cpow_pull ε hc he hy₀ hy₁ hw₀ hr₀]

private theorem i9Ray_integral {ε : ℂ} (ha : 1 / 3 < ε.re)
    {x k y w : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) :
    (∫ r in Ioi (0 : ℝ), i9Ray ε x k y w r) =
      i9Angle ε k * (Gamma (3 * ε - 1) *
        (i9Wt ε x w * i9WtY ε y * (i9Poly x w y : ℂ) ^ (1 - 3 * ε))) := by
  have hc : 0 < i9C x := i9_c_pos hx
  have hP : 0 < i9Poly x w y := by
    unfold i9Poly
    have H := mul_nonneg hc.le (sq_nonneg (1 - w))
    exact add_pos_of_nonneg_of_pos H (mul_pos hw.1 hy.1)
  have hA : 0 < (3 * ε - 1).re := by norm_num [sub_re, mul_re]; linarith
  unfold i9Ray
  rw [integral_const_mul, SchwingerProj.integral_ray hA (div_pos hP hc), div_eq_mul_inv,
    ofReal_mul_inv_cpow hP.le hc, show -(3 * ε - 1) = 1 - 3 * ε by ring]
  unfold i9Wt
  have h : (i9C x : ℂ) ^ (-ε) * (i9C x : ℂ) ^ (-(1 - 3 * ε)) =
      (i9C x : ℂ) ^ (2 * ε - 1) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne')]
    congr 1
    ring
  change _ = i9Angle ε k * (Gamma (3 * ε - 1) *
    (((i9C x : ℂ) ^ (2 * ε - 1) * (w : ℂ) ^ (2 * ε - 1)) * i9WtY ε y *
      (i9Poly x w y : ℂ) ^ (1 - 3 * ε)))
  rw [← h]
  ring

private theorem i9Angle_integral {ε : ℂ} (hε : ε.re < 1) :
    (∫ k in Ioo (0 : ℝ) 1, i9Angle ε k) = i9Beta (1 - ε) (1 - ε) := by
  have h : 0 < (1 - ε).re := by simp; linarith
  have he (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) 1) :
      i9Angle ε k = (k : ℂ) ^ (1 - ε - 1) * (1 - k : ℂ) ^ (1 - ε - 1) := by
    unfold i9Angle i9C
    rw [show 1 - ε - 1 = -ε by ring, cpow_ofReal_mul hk.1.le (sub_pos.mpr hk.2).le]
    push_cast
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ h h, i9Beta]

private noncomputable def i9Fractions : (Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (1 : Fin 4)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm))))

private theorem i9Fractions_preserving : MeasurePreserving i9Fractions volume volume := by
  exact ((MeasurePreserving.id volume).prod
      (((MeasurePreserving.id volume).prod
        (Measure.measurePreserving_swap.comp (volume_preserving_finTwoArrow ℝ))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (1 : Fin 4))

private abbrev i9Angles : Set (ℝ × (ℝ × ℝ × ℝ)) :=
  Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1))

/-- The absolutely convergent family at I₉ is the massless Beta factor times the master integral. -/
theorem d8_i9Schwinger_eq_i9Feyn {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ε.re < 1)
    (hI : IntegrableOn ((d8BubbleFamily false).schwIntegrand (fun _ => 1) (d8UnitDim ε))
      (posOrthant 5)) :
    (∫ q in posOrthant 5, (d8BubbleFamily false).schwIntegrand (fun _ => 1) (d8UnitDim ε) q) =
      i9Beta (1 - ε) (1 - ε) * (Gamma (3 * ε - 1) * i9Feyn ε) := by
  let f := (d8BubbleFamily false).schwIntegrand (fun _ => 1) (d8UnitDim ε)
  let e := (LPChange.splitLast 4).trans ((MeasurableEquiv.refl ℝ).prodCongr i9Fractions)
  let g (z : ℝ × (ℝ × (ℝ × ℝ × ℝ))) := i9Ray ε z.2.2.1 z.2.1 z.2.2.2.2 z.2.2.2.1 z.1
  have hm : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod i9Fractions_preserving).comp
      (LPChange.measurePreserving_splitLast (m := 4))
  have hmp : e ⁻¹' (Ioi (0 : ℝ) ×ˢ i9Angles) = d8I9Dom := by
    ext z
    change (0 < z 4 ∧ z 1 ∈ Ioo 0 1 ∧ z 0 ∈ Ioo 0 1 ∧
      z 3 ∈ Ioo 0 1 ∧ z 2 ∈ Ioo 0 1) ↔ _
    simp only [d8I9Dom, mem_ofPred_eq]
    tauto
  have he (z : Fin 5 → ℝ) (hz : z ∈ d8I9Dom) :
      d8I9Jac z • f (d8I9Map z) = g (e z) := i9Ray_pull ε hz
  have hI' := ((d8_i9_change f).1.mp hI).congr_fun he measurableSet_d8I9Dom
  change IntegrableOn (g ∘ e) d8I9Dom at hI'
  rw [← hmp, hm.integrableOn_comp_preimage e.measurableEmbedding] at hI'
  change (∫ z in posOrthant 5, f z) = _
  rw [(d8_i9_change f).2, setIntegral_congr_fun measurableSet_d8I9Dom he,
    ← hmp, hm.setIntegral_preimage_emb e.measurableEmbedding g]
  unfold IntegrableOn at hI'
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hI' ⊢
  rw [integral_prod_symm _ hI']
  have hA : MeasurableSet i9Angles :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hQ : (∫ z in i9Angles, ∫ r in Ioi (0 : ℝ), g (r, z)) =
      ∫ z in i9Angles, i9Angle ε z.1 * (Gamma (3 * ε - 1) *
        (i9Wt ε z.2.1 z.2.2.1 * i9WtY ε z.2.2.2 *
          (i9Poly z.2.1 z.2.2.1 z.2.2.2 : ℂ) ^ (1 - 3 * ε))) :=
    setIntegral_congr_fun hA fun z hz => i9Ray_integral (k := z.1) ha hz.2.1 hz.2.2.2 hz.2.2.1
  rw [hQ, Measure.volume_eq_prod, setIntegral_prod_mul (i9Angle ε)
    (fun z : ℝ × ℝ × ℝ => Gamma (3 * ε - 1) *
      (i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 * (i9Poly z.1 z.2.1 z.2.2 : ℂ) ^ (1 - 3 * ε))),
    i9Angle_integral hb, integral_const_mul]
  rfl

end QED.ThreeLoopD
