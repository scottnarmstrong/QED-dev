/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Unsplit
public import QED.ThreeLoopD.SetDMastersI3BananaProjective
import QED.DimReg.Tadpole

/-!
# The angular integral and the unsplit I₁₂ representation

In the open absolute convergence strip, four terms reduce to
separable Beta integrals. The two remaining terms are the unsplit
subtractions, which are holomorphic across the positive strip.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

/-- The first four Beta products in the on-shell representation. -/
noncomputable def i12Closed4 (ε : ℂ) : ℂ :=
  i9Beta (2 * ε - 1) (2 * ε - 1) * i9Beta (1 - ε) (1 - ε) * i9Beta (2 - 2 * ε) ε +
  i9Beta (1 - ε) (1 - ε) * i9Beta (2 * ε - 1) (1 - ε) * i9Beta ε (2 - 2 * ε) -
  (2 - 3 * ε) * (i9Beta (2 * ε) (2 * ε) * i9Beta (1 - ε) (1 - ε) *
    i9Beta (2 - 2 * ε) (1 + ε) + i9Beta (1 - ε) (1 - ε) *
    i9Beta (2 * ε) (1 - ε) * i9Beta (1 + ε) (2 - 2 * ε))

/-- The I₁₂ parameter continuation with both subtractions left unsplit. -/
noncomputable def i12WideBracket (ε : ℂ) : ℂ :=
  i12Closed4 ε + i12R1 ε + i12R0 ε

theorem meromorphicAt_i12Beta_comp {f g : ℂ → ℂ} {ε : ℂ}
    (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :
    MeromorphicAt (fun z => i9Beta (f z) (g z)) ε :=
  ((meromorphicAt_Gamma_comp hf).mul (meromorphicAt_Gamma_comp hg)).div
    (meromorphicAt_Gamma_comp (hf.add hg))

theorem meromorphicAt_i12Closed4 (ε : ℂ) : MeromorphicAt i12Closed4 ε := by
  have B (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :=
    meromorphicAt_i12Beta_comp hf hg
  unfold i12Closed4
  refine MeromorphicAt.sub (MeromorphicAt.add ?_ ?_) (MeromorphicAt.mul
    ((show AnalyticAt ℂ (fun z : ℂ => 2 - 3 * z) ε by fun_prop).meromorphicAt)
    (MeromorphicAt.add ?_ ?_))
  all_goals
    refine MeromorphicAt.mul (MeromorphicAt.mul ?_ ?_) ?_
    all_goals exact B _ _ (by fun_prop) (by fun_prop)

theorem meromorphicOn_i12WideBracket : MeromorphicOn i12WideBracket i12CompareStrip := by
  intro ε hε
  exact ((meromorphicAt_i12Closed4 ε).add
    (analyticOnNhd_i12Unsplit.2 ε hε).meromorphicAt).add
    (analyticOnNhd_i12Unsplit.1 ε hε).meromorphicAt

private noncomputable def i12WideDensity (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2 *
    (((i12CompareX z + i12CompareY z - i12CompareX z * i12CompareY z : ℝ) : ℂ) ^ (2 - 3 * ε) /
      ((i12CompareX z * i12CompareY z : ℝ) : ℂ))

private theorem bananaAngularDensity_eq_i12WideDensity (ε : ℂ) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ i12CompareCube) :
    bananaAngularDensity false ε ((z.1,z.2.1),z.2.2) = i12WideDensity ε z := by
  let c := i12CompareFrac z.1
  let t := z.2.1
  let u := z.2.2
  let C := c * t
  let v := u * (1 - u)
  let N := i12CompareX z + i12CompareY z - i12CompareX z * i12CompareY z
  have hc : 0 < c := i12CompareFrac_pos hz.1
  have ht : 0 < t := hz.2.1.1
  have ht' : 0 < 1 - t := sub_pos.mpr hz.2.1.2
  have hC : 0 < C := mul_pos hc ht
  have hv : 0 < v := mul_pos hz.2.2.1 (sub_pos.mpr hz.2.2.2)
  have he : bananaCombine false z.1 t u = N * C⁻¹ := by
    change u / c + (1 - u) * (1 / t) - u * (1 - u) =
      (u * t + (1 - u) * c - (u * t) * ((1 - u) * c)) * (c * t)⁻¹
    field_simp [hc.ne', ht.ne']
  have hN : 0 ≤ N := by
    have H := bananaCombine_pos false hz.1 hz.2.1 hz.2.2
    rw [he] at H
    exact (pos_of_mul_pos_left H (inv_nonneg.mpr hC.le)).le
  have hXY : i12CompareX z * i12CompareY z = C * v := by
    unfold i12CompareX i12CompareY C c t v u
    ring
  have hcomb : bananaFractionProduct z.1 * bananaFractionProduct t = C * (1 - t) := by
    unfold C c bananaFractionProduct i12CompareFrac
    ring
  unfold bananaAngularDensity i12WideDensity
  change _ ^ (-ε) * (v : ℂ) ^ (ε - 1) * (bananaCombine false z.1 t u : ℂ) ^ (2 - 3 * ε) = _
  rw [hcomb, he, cpow_ofReal_mul hC.le ht'.le, ofReal_mul_inv_cpow hN hC]
  change _ = _ * ((N : ℂ) ^ (2 - 3 * ε) / ((i12CompareX z * i12CompareY z : ℝ) : ℂ))
  conv_rhs => arg 2; arg 2; rw [hXY, ofReal_mul]
  have C₀ : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC.ne'
  have v₀ : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have C₁ : (C : ℂ) ^ (2 * ε - 2) * (C : ℂ) = (C : ℂ) ^ (2 * ε - 1) := by
    nth_rw 2 [← cpow_one (C : ℂ)]
    rw [← cpow_add _ _ C₀]
    congr 1
    ring
  have v₁ : (v : ℂ) ^ (ε - 1) * (v : ℂ) = (v : ℂ) ^ ε := by
    nth_rw 2 [← cpow_one (v : ℂ)]
    rw [← cpow_add _ _ v₀, sub_add_cancel]
  have e : (C : ℂ) ^ (-ε) * (C : ℂ) ^ (-(2 - 3 * ε)) = (C : ℂ) ^ (2 * ε - 2) := by
    rw [← cpow_add _ _ C₀]
    congr 1
    ring
  change _ = (C : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε) * (v : ℂ) ^ ε *
    ((N : ℂ) ^ (2 - 3 * ε) / ((C : ℂ) * (v : ℂ)))
  rw [← C₁, ← v₁, ← e]
  field_simp

private noncomputable def i12Shift (ε p q : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2 * (i12CompareX z : ℂ) ^ p * (i12CompareY z : ℂ) ^ q

private theorem i12WideDensity_decomp (ε : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    i12WideDensity ε z =
      i12Shift ε (1 - 3 * ε) (-1) z + i12Shift ε (-1) (1 - 3 * ε) z -
      (2 - 3 * ε) * (i12Shift ε (1 - 3 * ε) 0 z + i12Shift ε 0 (1 - 3 * ε) z) +
      i12UnsplitDensity i12Phi1 ε z + i12UnsplitDensity i12Phi0 ε z := by
  obtain ⟨hX,hY,_⟩ := i12CompareXY hz
  have hx : (i12CompareX z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have hy : (i12CompareY z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have H (t : ℂ) (ht : t ≠ 0) : t ^ (1 - 3 * ε) * t = t ^ (2 - 3 * ε) := by
    nth_rw 2 [← cpow_one t]
    rw [← cpow_add _ _ ht]
    congr 1
    ring
  unfold i12WideDensity i12Shift i12UnsplitDensity i12Phi0 i12Phi1
  simp only [cpow_neg_one, cpow_zero, mul_one, ofReal_mul]
  rw [← H _ hx, ← H _ hy]
  field_simp
  ring

private theorem i12Shift_integral {ε p q : ℂ}
    (h1 : -1 < (2 * ε - 1 + q).re) (h2 : -1 < (2 * ε - 1 + p).re)
    (h3 : -1 < (-ε).re) (h4 : -1 < (ε + p).re) (h5 : -1 < (ε + q).re) :
    IntegrableOn (i12Shift ε p q) i12CompareCube ∧
      (∫ z in i12CompareCube, i12Shift ε p q z) =
      i9Beta (2 * ε - 1 + q + 1) (2 * ε - 1 + q + 1) *
        i9Beta (2 * ε - 1 + p + 1) (-ε + 1) * i9Beta (ε + p + 1) (ε + q + 1) := by
  obtain ⟨hi,hE⟩ := integral_i12WeightC h1 h2 h3 h4 h5
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  exact ⟨hi.congr_fun (fun _ hz => (i12WeightC_shift ε p q hz).symm) hm,
    (setIntegral_congr_fun hm (fun _ hz => i12WeightC_shift ε p q hz)).trans hE⟩

private theorem integral_i12WideDensity {ε : ℂ} (hε : 1 / 2 < ε.re) (hε' : ε.re < 1) :
    (∫ z in i12CompareCube, i12WideDensity ε z) = i12WideBracket ε := by
  have h31 : -1 < (-ε).re := by simp; linarith
  obtain ⟨hA,hAv⟩ := i12Shift_integral (ε := ε) (p := 1 - 3 * ε) (q := -1)
    (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
    h31 (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re]; linarith)
  obtain ⟨hB,hBv⟩ := i12Shift_integral (ε := ε) (p := -1) (q := 1 - 3 * ε)
    (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
    h31 (by norm_num [add_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
  obtain ⟨hC,hCv⟩ := i12Shift_integral (ε := ε) (p := 1 - 3 * ε) (q := 0)
    (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
    h31 (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re]; linarith)
  obtain ⟨hD,hDv⟩ := i12Shift_integral (ε := ε) (p := 0) (q := 1 - 3 * ε)
    (by norm_num [add_re,sub_re,mul_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
    h31 (by norm_num [add_re]; linarith) (by norm_num [add_re,sub_re,mul_re]; linarith)
  obtain ⟨hP,hQ⟩ := integrable_i12Unsplit (ε := ε) ⟨by linarith, hε'⟩
  let f := i12Shift ε (1 - 3 * ε) (-1) + i12Shift ε (-1) (1 - 3 * ε)
  let g (z : ℝ × ℝ × ℝ) := (2 - 3 * ε) *
    (i12Shift ε (1 - 3 * ε) 0 z + i12Shift ε 0 (1 - 3 * ε) z)
  have hF : IntegrableOn f i12CompareCube := hA.add hB
  have hG : IntegrableOn g i12CompareCube := (hC.add hD).const_mul _
  have E₀ := integral_add ((hF.sub hG).add hQ) hP
  have E₁ := integral_add (hF.sub hG) hQ
  have E₂ := integral_sub hF hG
  have E₃ := integral_add hA hB
  have E₄ := integral_add hC hD
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have E : (∫ z in i12CompareCube, i12WideDensity ε z) =
      ∫ z in i12CompareCube, ((f - g) + i12UnsplitDensity i12Phi1 ε +
        i12UnsplitDensity i12Phi0 ε) z :=
    setIntegral_congr_fun hm fun _ hz => i12WideDensity_decomp ε hz
  simp only [Pi.add_apply, Pi.sub_apply] at E E₀ E₁ E₃
  rw [E, E₀, E₁, E₂]
  change (∫ z in i12CompareCube, i12Shift ε (1 - 3 * ε) (-1) z +
    i12Shift ε (-1) (1 - 3 * ε) z) - (∫ z in i12CompareCube, g z) + _ + _ = _
  rw [E₃]
  unfold g
  rw [integral_const_mul]
  rw [E₄, hAv, hBv, hCv, hDv, i12WideBracket, i12Closed4]
  change _ + i12R1 ε + i12R0 ε = _
  rw [show 2 * ε - 1 + -1 + 1 = 2 * ε - 1 by ring,
    show 2 * ε - 1 + (1 - 3 * ε) + 1 = 1 - ε by ring,
    show 2 * ε - 1 + 0 + 1 = 2 * ε by ring, show -ε + 1 = 1 - ε by ring,
    show ε + (1 - 3 * ε) + 1 = 2 - 2 * ε by ring,
    show ε + -1 + 1 = ε by ring, show ε + 0 + 1 = 1 + ε by ring]

/-- On the absolute convergence strip, the on-shell angular integral is the
sum of the four Beta products and the two unsplit subtractions. -/
theorem bananaAngular_onshell_eq_i12WideBracket {ε : ℂ} (hε : 1 / 2 < ε.re) (hε' : ε.re < 1) :
    bananaAngular false ε = i12WideBracket ε := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e (volume.restrict i12CompareCube)
      (bananaAngles.prod bananaAngle) := by
    change MeasurePreserving e
      (((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube) _
    unfold i12CompareCube bananaAngles bananaAngle
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    exact (measurePreserving_prodAssoc _ _ _).symm
  unfold bananaAngular
  rw [← he.integral_comp' (bananaAngularDensity false ε)]
  refine (setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    (fun z hz => ?_)).trans (integral_i12WideDensity hε hε')
  exact bananaAngularDensity_eq_i12WideDensity ε hz

end QED.ThreeLoopD
