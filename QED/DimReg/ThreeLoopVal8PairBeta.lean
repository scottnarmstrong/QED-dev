/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8PairCone
import QED.DimReg.BetaPrimeNested

/-!
# A radial Beta integral on the positive quadrant

The identity separates the total radius from the ratio of the two
positive parameters. It is the last integration for the I₁₄ face after
the two massless parameters have been integrated out.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.DimReg

/-- The two-parameter weight with a power of the sum and a power of one plus the sum. -/
noncomputable def pairBetaWeight (a b n d : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (a - 1) * (p.2 : ℂ) ^ (b - 1) *
    ((p.1 + p.2 : ℝ) : ℂ) ^ (-n) * ((1 + p.1 + p.2 : ℝ) : ℂ) ^ (-d)

private theorem pairCone_pairBetaWeight (a b n d : ℂ) {p : ℝ × ℝ}
    (hs : 0 < p.1) (hx : p.2 ∈ Ioo (0 : ℝ) 1) :
    pairCone (pairBetaWeight a b n d) p =
      betaPrimeIntegrand (a + b - n) (d - (a + b - n)) 1 p.1 *
        ((p.2 : ℂ) ^ (a - 1) * ((1 - p.2 : ℝ) : ℂ) ^ (b - 1)) := by
  have hx' : 0 < 1 - p.2 := sub_pos.mpr hx.2
  have h : p.1 * p.2 + p.1 * (1 - p.2) = p.1 := by ring
  have h' : 1 + p.1 * p.2 + p.1 * (1 - p.2) = 1 + p.1 := by ring
  unfold pairCone pairBetaWeight betaPrimeIntegrand
  simp only [Complex.real_smul, h, h', one_mul]
  rw [cpow_ofReal_mul hs.le hx.1.le, cpow_ofReal_mul hs.le hx'.le,
    show a + b - n + (d - (a + b - n)) = d by ring]
  let r : ℂ := p.1
  have hr : r ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [show (p.1 : ℂ) * ((p.1 : ℂ) ^ (a - 1) * (p.2 : ℂ) ^ (a - 1) *
      ((p.1 : ℂ) ^ (b - 1) * ((1 - p.2 : ℝ) : ℂ) ^ (b - 1)) *
      (p.1 : ℂ) ^ (-n) * ((1 + p.1 : ℝ) : ℂ) ^ (-d)) =
      (r * r ^ (a - 1) * r ^ (b - 1) * r ^ (-n)) *
      ((1 + p.1 : ℝ) : ℂ) ^ (-d) *
      ((p.2 : ℂ) ^ (a - 1) * ((1 - p.2 : ℝ) : ℂ) ^ (b - 1)) by
      dsimp only [r]; ring]
  nth_rw 1 [← cpow_one r]
  rw [← cpow_add _ _ hr, ← cpow_add _ _ hr, ← cpow_add _ _ hr]
  congr 3
  ring

/-- The absolutely convergent quadrant integral and its two Beta factors. -/
theorem integral_pairBetaWeight {a b n d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hz : 0 < (a + b - n).re) (hd : 0 < (d - (a + b - n)).re) :
    IntegrableOn (pairBetaWeight a b n d) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∧
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), pairBetaWeight a b n d p) =
      (Gamma (a + b - n) * Gamma (d - (a + b - n)) / Gamma d) *
      (Gamma a * Gamma b / Gamma (a + b)) := by
  let f := betaPrimeIntegrand (a + b - n) (d - (a + b - n)) 1
  let g (x : ℝ) := (x : ℂ) ^ (a - 1) * ((1 - x : ℝ) : ℂ) ^ (b - 1)
  have hms : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hf : IntegrableOn f (Ioi 0) := integrableOn_betaPrime hz hd one_pos
  have hg : IntegrableOn g (Ioo 0 1) := by
    have H := (betaIntegral_convergent ha hb).1
    simpa [g, ofReal_sub] using H.mono_set Ioo_subset_Ioc_self
  have hi : IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.2)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    change Integrable (fun p : ℝ × ℝ => f p.1 * g p.2)
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
    rw [← Measure.prod_restrict]
    exact hf.smul_prod hg
  have he (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :
      pairCone (pairBetaWeight a b n d) p = f p.1 * g p.2 :=
    pairCone_pairBetaWeight a b n d hp.1 hp.2
  refine ⟨(integrableOn_pairCone_iff _).1 (hi.congr_fun (fun p hp => (he p hp).symm) hms), ?_⟩
  rw [integral_eq_pairCone, setIntegral_congr_fun hms he]
  change (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
    f p.1 * g p.2 ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul]
  have hG : (∫ x in Ioo (0 : ℝ) 1, g x) = Gamma a * Gamma b / Gamma (a + b) := by
    rw [← betaIntegral_eq_Gamma_mul_div a b ha hb, betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [g, ofReal_sub, ofReal_one]
  rw [hG, show (∫ s in Ioi (0 : ℝ), f s) =
      (1 : ℂ) ^ (-(a + b - n)) * (Gamma (a + b - n) * Gamma (d - (a + b - n)) /
        Gamma (a + b - n + (d - (a + b - n)))) from integral_betaPrime hz hd one_pos,
    one_cpow, one_mul, show a + b - n + (d - (a + b - n)) = d by ring]

end QED.DimReg
