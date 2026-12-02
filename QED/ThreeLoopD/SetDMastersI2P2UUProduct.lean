/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUShape
import QED.ThreeLoopD.SetDMastersI2P1USub

/-!
# The product variable for the squared log-𝒰 moment

On the unit square, exchange integrations and set (p=s t).
The boundary variable ranges over (0<z<p), and the remaining square
coordinate ranges over (p<s<1). This separates the integrations
needed for the logarithmic moments.
-/

@[expose] public section

open Set MeasureTheory Function
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2UU_square_product {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (uncurry g)) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, g s (s * t)) =
      ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo p 1, ENNReal.ofReal (1 / s) * g s p := by
  have hm : Measurable (uncurry fun t s : ℝ => g s (s * t)) :=
    hg.comp (f := fun p : ℝ × ℝ => (p.2, p.2 * p.1)) (by fun_prop)
  rw [i2P1US_swap hm, ← i2P1US_lower_swap (g := fun s p => ENNReal.ofReal (1 / s) * g s p)
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1)).mul hg)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [i2P1US_scale hs.1]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.1.le, mul_one_div_cancel hs.1.ne',
    ENNReal.ofReal_one, one_mul]

/-- The product (A=alpha_1alpha_2) in the coordinates (p=s t), (s). -/
noncomputable def i2P2UUProductA (p s : ℝ) : ℝ :=
  p * (1 - s) * (1 - p / s) / (1 - p) ^ 2

/-- The squared log-𝒰 moment with independent inner limits once (p) is fixed. -/
theorem lintegral_i2P2UU_eq_product :
    (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2UU z)) =
      3 * ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo p 1, ∫⁻ z in Ioo 0 p,
        ENNReal.ofReal (i2P2UUPoly (i2P2UUProductA p s) z /
          (s * p * (1 - p) * (1 - z))) := by
  let g (s p : ℝ) : ℝ≥0∞ :=
    ∫⁻ z in Ioo 0 p, ENNReal.ofReal (i2P2UUPoly (i2P2UUProductA p s) z /
      (p * (1 - p) * (1 - z)))
  have hg : Measurable (uncurry g) := by
    let f (p : (ℝ × ℝ) × ℝ) := ENNReal.ofReal
      (i2P2UUPoly (i2P2UUProductA p.1.2 p.1.1) p.2 / (p.1.2 * (1 - p.1.2) * (1 - p.2)))
    have fm : Measurable f := by unfold f i2P2UUPoly i2P2UUProductA; fun_prop
    have e : uncurry g = fun p => ∫⁻ z in Ioi (0 : ℝ), if z < p.2 then f (p, z) else 0 := by
      funext p
      change ∫⁻ z in Ioo 0 p.2, f (p, z) =
        ∫⁻ z in Ioi (0 : ℝ), (Iio p.2).indicator (fun z => f (p, z)) z
      rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    rw [e]
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => if p.2 < p.1.2 then f p else 0) :=
      fm.ite (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)) measurable_const
    exact hm.lintegral_prod_right'
  rw [lintegral_i2P2UU_eq_square]
  congr 1
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, g s (s * t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have e : s * t / s = t := by rw [mul_comm, mul_div_cancel_right₀ _ hs.1.ne']
      simp only [g, i2P2UUProductA, e]
    _ = _ := by
      rw [i2P2UU_square_product hg]
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hs0 : 0 < s := hp.1.trans hs.1
      unfold g
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hs0.le)]
      congr 1
      rw [mul_comm (1 / s), ← div_eq_mul_one_div, div_div]
      congr 1
      ring

end QED.ThreeLoopD
