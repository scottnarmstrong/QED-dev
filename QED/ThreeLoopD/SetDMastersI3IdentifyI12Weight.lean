/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12Def
public import QED.DimReg.BetaPrimeNested
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Separable unit-cube weights for the I₁₂ parameter integral

Products of powers in the two bubble fractions and the Feynman
parameter are integrated against three ordinary Beta functions.
A common real weight supplies local integrable domination.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

/-- The order of parameters in the on-shell representation is `(y, t, u)`. -/
abbrev i12CompareCube : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

/-- The product (x(1-x)) in the equal-mass bubble. -/
def i12CompareFrac (x : ℝ) : ℝ := x * (1 - x)

theorem i12CompareFrac_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < i12CompareFrac x := mul_pos hx.1 (sub_pos.mpr hx.2)

theorem i12CompareFrac_le_one {x : ℝ} (_hx : x ∈ Ioo (0 : ℝ) 1) :
    i12CompareFrac x ≤ 1 := by
  unfold i12CompareFrac
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- A product of powers of the five positive bases in the open cube. -/
noncomputable def i12WeightC (a b c d e : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  (i12CompareFrac z.1 : ℂ) ^ a * (z.2.1 : ℂ) ^ b * ((1 - z.2.1 : ℝ) : ℂ) ^ c *
    (z.2.2 : ℂ) ^ d * ((1 - z.2.2 : ℝ) : ℂ) ^ e

/-- The real product of powers in the same order. -/
noncomputable def i12WeightR (a b c d e : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  i12CompareFrac z.1 ^ a * z.2.1 ^ b * (1 - z.2.1) ^ c * z.2.2 ^ d * (1 - z.2.2) ^ e

theorem norm_i12WeightC {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) (a b c d e : ℂ) :
    ‖i12WeightC a b c d e z‖ = i12WeightR a.re b.re c.re d.re e.re z := by
  obtain ⟨hy, ht, hu⟩ := hz
  simp only [i12WeightC, i12WeightR, norm_mul,
    norm_cpow_eq_rpow_re_of_pos (i12CompareFrac_pos hy), norm_cpow_eq_rpow_re_of_pos ht.1,
    norm_cpow_eq_rpow_re_of_pos hu.1, norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hu.2)]

theorem i12WeightR_nonneg {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) (a b c d e : ℝ) :
    0 ≤ i12WeightR a b c d e z := by
  obtain ⟨hy, ht, hu⟩ := hz
  have ha := i12CompareFrac_pos hy
  have hb := ht.1
  have hc := sub_pos.mpr ht.2
  have hd := hu.1
  have he := sub_pos.mpr hu.2
  unfold i12WeightR
  positivity

theorem i12WeightR_le {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) {p a b c d e : ℝ}
    (ha : p ≤ a) (hb : p ≤ b) (hc : p ≤ c) (hd : p ≤ d) (he : p ≤ e) :
    i12WeightR a b c d e z ≤ i12WeightR p p p p p z := by
  obtain ⟨hy, ht, hu⟩ := hz
  have A := i12CompareFrac_pos hy
  have B := ht.1
  have C := sub_pos.mpr ht.2
  have D := hu.1
  have E := sub_pos.mpr hu.2
  unfold i12WeightR
  have hA := Real.rpow_le_rpow_of_exponent_ge A (i12CompareFrac_le_one hy) ha
  have hB := Real.rpow_le_rpow_of_exponent_ge B ht.2.le hb
  have hC := Real.rpow_le_rpow_of_exponent_ge C (by linarith) hc
  have hD := Real.rpow_le_rpow_of_exponent_ge D hu.2.le hd
  have hE := Real.rpow_le_rpow_of_exponent_ge E (by linarith) he
  gcongr

noncomputable def i12BetaDens (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ a * ((1 - t : ℝ) : ℂ) ^ b

theorem i12BetaDens_int {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    IntegrableOn (i12BetaDens a b) (Ioo (0 : ℝ) 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, i12BetaDens a b t) = i9Beta (a + 1) (b + 1) := by
  have ha' : 0 < (a + 1).re := by simp; linarith
  have hb' : 0 < (b + 1).re := by simp; linarith
  have hI := (betaIntegral_convergent ha' hb').1.mono_set Ioo_subset_Ioc_self
  refine ⟨?_, ?_⟩
  · unfold i12BetaDens
    simpa only [add_sub_cancel_right, ofReal_sub, ofReal_one] using hI
  · rw [i9Beta, ← betaIntegral_eq_Gamma_mul_div _ _ ha' hb', betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [i12BetaDens, add_sub_cancel_right, ofReal_sub, ofReal_one]

/-- On the cube the product of powers is integrable when all its exponents exceed `-1`. -/
theorem integral_i12WeightC {a b c d e : ℂ} (ha : -1 < a.re) (hb : -1 < b.re)
    (hc : -1 < c.re) (hd : -1 < d.re) (he : -1 < e.re) :
    IntegrableOn (i12WeightC a b c d e) i12CompareCube ∧
      (∫ z in i12CompareCube, i12WeightC a b c d e z) =
        i9Beta (a + 1) (a + 1) * i9Beta (b + 1) (c + 1) * i9Beta (d + 1) (e + 1) := by
  obtain ⟨hA,hAv⟩ := i12BetaDens_int ha ha
  obtain ⟨hB,hBv⟩ := i12BetaDens_int hb hc
  obtain ⟨hC,hCv⟩ := i12BetaDens_int hd he
  let f (z : ℝ × ℝ × ℝ) := i12BetaDens a a z.1 * (i12BetaDens b c z.2.1 * i12BetaDens d e z.2.2)
  have heq (z : ℝ × ℝ × ℝ) (hz : z ∈ i12CompareCube) : i12WeightC a b c d e z = f z := by
    obtain ⟨hy, _, _⟩ := hz
    unfold f i12WeightC i12BetaDens i12CompareFrac
    rw [cpow_ofReal_mul hy.1.le (sub_nonneg.mpr hy.2.le)]
    simp only [mul_assoc]
  have hi : IntegrableOn f i12CompareCube := by
    change Integrable f (((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube)
    rw [i12CompareCube, ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact hA.smul_prod (hB.smul_prod hC)
  have hf : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  refine ⟨hi.congr_fun (fun z hz => (heq z hz).symm) hf, ?_⟩
  rw [setIntegral_congr_fun hf heq]
  change (∫ z in i12CompareCube, f z ∂((volume : Measure ℝ).prod (volume.prod volume))) = _
  rw [i12CompareCube, ← Measure.prod_restrict, ← Measure.prod_restrict]
  unfold f
  rw [integral_prod_mul (i12BetaDens a a) (fun z : ℝ × ℝ =>
    i12BetaDens b c z.1 * i12BetaDens d e z.2),
    integral_prod_mul (i12BetaDens b c) (i12BetaDens d e), hAv, hBv, hCv, mul_assoc]

/-- A single integrable weight bounds all separated powers with exponents at least `p`. -/
theorem integrable_i12WeightR {p : ℝ} (hp : -1 < p) :
    IntegrableOn (i12WeightR p p p p p) i12CompareCube := by
  have h : -1 < (p : ℂ).re := by simpa only [ofReal_re]
  have h' := (integral_i12WeightC h h h h h).1.norm
  change IntegrableOn (fun z => ‖i12WeightC p p p p p z‖) i12CompareCube at h'
  exact h'.congr_fun (fun z hz => by simpa only [ofReal_re] using norm_i12WeightC hz p p p p p)
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

/-- First argument of the I₁₂ subtractions in cube coordinates. -/
def i12CompareX (z : ℝ × ℝ × ℝ) : ℝ := z.2.2 * z.2.1

/-- Second argument of the I₁₂ subtractions in cube coordinates. -/
def i12CompareY (z : ℝ × ℝ × ℝ) : ℝ := (1 - z.2.2) * i12CompareFrac z.1

theorem i12CompareXY {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    0 < i12CompareX z ∧ 0 < i12CompareY z ∧ i12CompareX z + i12CompareY z ≤ 1 := by
  obtain ⟨hy, ht, hu⟩ := hz
  have hc := i12CompareFrac_pos hy
  have hU := sub_pos.mpr hu.2
  refine ⟨mul_pos hu.1 ht.1, mul_pos hU hc, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left ht.2.le hu.1.le
  have h2 := mul_le_mul_of_nonneg_left (i12CompareFrac_le_one hy) hU.le
  unfold i12CompareX i12CompareY
  linarith

/-- Multiplication by parameter powers shifts four of the five exponents. -/
theorem i12WeightC_shift (ε p q : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2 *
      (i12CompareX z : ℂ) ^ p * (i12CompareY z : ℂ) ^ q =
    i12WeightC (2 * ε - 1 + q) (2 * ε - 1 + p) (-ε) (ε + p) (ε + q) z := by
  obtain ⟨hy, ht, hu⟩ := hz
  have hy' := i12CompareFrac_pos hy
  have hu' := sub_pos.mpr hu.2
  unfold i12Wt i12CompareX i12CompareY i12WeightC
  rw [cpow_ofReal_mul hy'.le ht.1.le, cpow_ofReal_mul hu.1.le hu'.le,
    cpow_ofReal_mul hu.1.le ht.1.le, cpow_ofReal_mul hu'.le hy'.le,
    cpow_add _ _ (ofReal_ne_zero.mpr hy'.ne'), cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
    cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_add _ _ (ofReal_ne_zero.mpr hu'.ne')]
  ring

end QED.ThreeLoopD
