/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeAnalytic
public import QED.DimReg.BetaPrime
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Ring

/-!
# Beta integrals of the ladder UV and outer-soft faces

The two subtractions of \`QED/DimReg/LadderBridgeSubtractions.lean\`
separate into three scalar factors in the normalized radial variable.
On the common convergence region, each factor is a beta integral.
The resulting Gamma quotients continue the two face terms in the
auxiliary line variable.
-/

public section

open MeasureTheory Set Complex

namespace QED.DimReg.LadderBridge

/-- The projective beta integrand. -/
@[expose] noncomputable def ladderBetaKernel (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)

/-- The meromorphic beta function expressed as a Gamma quotient. -/
@[expose] noncomputable def ladderBeta (a b : ℂ) : ℂ := Gamma a * Gamma b / Gamma (a + b)

private theorem ladderBetaKernel_integrable {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (ladderBetaKernel a b) (Ioo (0 : ℝ) 1) :=
  (betaIntegral_convergent ha hb).1.mono_set Ioo_subset_Ioc_self

private theorem ladderBetaKernel_integral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t in Ioo (0 : ℝ) 1, ladderBetaKernel a b t = ladderBeta a b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact betaIntegral_eq_Gamma_mul_div a b ha hb

private theorem ladderBetaPrime_integral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t in Ioi (0 : ℝ), betaPrimeIntegrand a b 1 t = ladderBeta a b := by
  rw [integral_betaPrime ha hb one_pos]
  simp [ladderBeta]

/-- UV face density after assigning its leading behavior to the full radial axis. -/
@[expose] noncomputable def ladderUVFace (d l : ℂ) (Y x u : ℝ) : ℂ :=
  let e := ladderEpsilon d
  Gamma (1 + 2 * e + 6 * l) * (1 - e) ^ 2 / 2 *
    (ladderBetaKernel (2 - 2 * e - l) (1 + 6 * l) Y *
      ((ladderBetaKernel (1 - 2 * e + 8 * l) (2 + 3 * l) x +
        e * ladderBetaKernel (2 - 2 * e + 8 * l) (1 + 3 * l) x) *
        betaPrimeIntegrand (1 + e) (e + 6 * l) 1 u))

/-- Outer-soft face density after assigning the \(x=0\) coefficient to the full radial axis. -/
@[expose] noncomputable def ladderOuterFace (d l : ℂ) (Y x u : ℝ) : ℂ :=
  let e := ladderEpsilon d
  (-Gamma (2 + 2 * e + 6 * l)) *
    ((ladderBetaKernel (1 - 2 * e - l) (2 + 6 * l) Y +
        e * ladderBetaKernel (2 - 2 * e - l) (1 + 6 * l) Y) *
      (ladderBetaKernel (-2 * e + 8 * l) (4 + 3 * l) x *
        betaPrimeIntegrand (1 + e) (1 + e + 6 * l) 1 u))

/-- The UV face value on the auxiliary line. -/
@[expose] noncomputable def ladderUVFaceValue (d l : ℂ) : ℂ :=
  let e := ladderEpsilon d
  Gamma (1 + 2 * e + 6 * l) * (1 - e) ^ 2 / 2 *
    (ladderBeta (2 - 2 * e - l) (1 + 6 * l) *
      ((ladderBeta (1 - 2 * e + 8 * l) (2 + 3 * l) +
        e * ladderBeta (2 - 2 * e + 8 * l) (1 + 3 * l)) *
        ladderBeta (1 + e) (e + 6 * l)))

/-- The outer-soft face value on the auxiliary line. -/
@[expose] noncomputable def ladderOuterFaceValue (d l : ℂ) : ℂ :=
  let e := ladderEpsilon d
  (-Gamma (2 + 2 * e + 6 * l)) *
    ((ladderBeta (1 - 2 * e - l) (2 + 6 * l) +
        e * ladderBeta (2 - 2 * e - l) (1 + 6 * l)) *
      (ladderBeta (-2 * e + 8 * l) (4 + 3 * l) *
        ladderBeta (1 + e) (1 + e + 6 * l)))

private theorem ladderFaceBounds {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    |(ladderEpsilon d).re| ≤ 1 / 100 ∧ |l.re| ≤ 1 / 1000 ∧
      0 < (ladderEpsilon d + 6 * l).re ∧
      0 < (-2 * ladderEpsilon d + 8 * l).re := by
  have he : |(ladderEpsilon d).re| ≤ 1 / 100 := (abs_re_le_norm _).trans hd
  have hl' : |l.re| ≤ 1 / 1000 := (abs_re_le_norm _).trans hl
  have hp : 0 < l.re := lt_of_le_of_lt (by positivity) hc
  refine ⟨he, hl', ?_, ?_⟩ <;>
    simp only [ladderEpsilon, sub_re, add_re, mul_re, div_ofNat_re, re_ofNat, im_ofNat, neg_re,
      neg_im, zero_mul, sub_zero] <;>
    linarith [neg_abs_le (d.re - 4), le_abs_self (d.re - 4)]

private theorem ladderIntegral_prod_three (f g h : ℝ → ℂ) :
    (∫ p : ℝ × ℝ × ℝ, f p.1 * (g p.2.1 * h p.2.2) ∂ladderRadialMeasure) =
      (∫ Y in Ioo (0 : ℝ) 1, f Y) *
        ((∫ x in Ioo (0 : ℝ) 1, g x) * ∫ u in Ioi (0 : ℝ), h u) := by
  unfold ladderRadialMeasure
  rw [integral_prod_mul f (fun p : ℝ × ℝ => g p.1 * h p.2), integral_prod_mul g h]

theorem ladderUVFace_integrable {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    Integrable (fun p : ℝ × ℝ × ℝ => ladderUVFace d l p.1 p.2.1 p.2.2)
      ladderRadialMeasure := by
  obtain ⟨he, hl', hv, _⟩ := ladderFaceBounds hd hl hc
  have hY : IntegrableOn (ladderBetaKernel (2 - 2 * ladderEpsilon d - l) (1 + 6 * l))
      (Ioo 0 1) := by
    apply ladderBetaKernel_integrable <;>
      simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
      linarith [(abs_le.mp he).2, (abs_le.mp hl').1, (abs_le.mp hl').2]
  have hX1 : IntegrableOn (ladderBetaKernel (1 - 2 * ladderEpsilon d + 8 * l) (2 + 3 * l))
      (Ioo 0 1) := by
    apply ladderBetaKernel_integrable <;>
      simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1]
  have hX2 : IntegrableOn (ladderBetaKernel (2 - 2 * ladderEpsilon d + 8 * l) (1 + 3 * l))
      (Ioo 0 1) := by
    apply ladderBetaKernel_integrable <;>
      simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1]
  have hU := integrableOn_betaPrime (a := 1 + ladderEpsilon d) (c := 1)
    (by simp only [add_re, one_re]; linarith [(abs_le.mp he).1]) hv one_pos
  exact (hY.mul_prod ((hX1.add (hX2.const_mul (ladderEpsilon d))).mul_prod hU)).const_mul _

theorem ladderUVFace_integral {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    ∫ p, ladderUVFace d l p.1 p.2.1 p.2.2 ∂ladderRadialMeasure = ladderUVFaceValue d l := by
  obtain ⟨he, hl', hv, _⟩ := ladderFaceBounds hd hl hc
  have hX1 : IntegrableOn (ladderBetaKernel (1 - 2 * ladderEpsilon d + 8 * l) (2 + 3 * l))
      (Ioo 0 1) := by
    apply ladderBetaKernel_integrable <;>
      simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1]
  have hX2 : IntegrableOn (ladderBetaKernel (2 - 2 * ladderEpsilon d + 8 * l) (1 + 3 * l))
      (Ioo 0 1) := by
    apply ladderBetaKernel_integrable <;>
      simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1]
  unfold ladderUVFace ladderUVFaceValue
  dsimp only
  rw [integral_const_mul, ladderIntegral_prod_three _
    (fun x => ladderBetaKernel (1 - 2 * ladderEpsilon d + 8 * l) (2 + 3 * l) x +
      ladderEpsilon d * ladderBetaKernel (2 - 2 * ladderEpsilon d + 8 * l) (1 + 3 * l) x) _,
    integral_add hX1 (hX2.const_mul _),
    integral_const_mul, ladderBetaKernel_integral, ladderBetaKernel_integral,
    ladderBetaKernel_integral, ladderBetaPrime_integral]
  all_goals
    first
    | exact hv
    | simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1, (abs_le.mp hl').2]

private theorem ladderOuterFace_y1 {d l : ℂ}
    (he : |(ladderEpsilon d).re| ≤ 1 / 100) (hl : |l.re| ≤ 1 / 1000) :
    IntegrableOn (ladderBetaKernel (1 - 2 * ladderEpsilon d - l) (2 + 6 * l)) (Ioo 0 1) := by
  apply ladderBetaKernel_integrable <;>
    simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
    linarith [(abs_le.mp he).2, (abs_le.mp hl).1, (abs_le.mp hl).2]

private theorem ladderOuterFace_y2 {d l : ℂ}
    (he : |(ladderEpsilon d).re| ≤ 1 / 100) (hl : |l.re| ≤ 1 / 1000) :
    IntegrableOn (ladderBetaKernel (2 - 2 * ladderEpsilon d - l) (1 + 6 * l)) (Ioo 0 1) := by
  apply ladderBetaKernel_integrable <;>
    simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] <;>
    linarith [(abs_le.mp he).2, (abs_le.mp hl).1, (abs_le.mp hl).2]

theorem ladderOuterFace_integrable {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    Integrable (fun p : ℝ × ℝ × ℝ => ladderOuterFace d l p.1 p.2.1 p.2.2)
      ladderRadialMeasure := by
  obtain ⟨he, hl', _, hv⟩ := ladderFaceBounds hd hl hc
  have hX : IntegrableOn (ladderBetaKernel (-2 * ladderEpsilon d + 8 * l) (4 + 3 * l))
      (Ioo 0 1) := ladderBetaKernel_integrable hv (by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp hl').1])
  have hU : IntegrableOn (betaPrimeIntegrand (1 + ladderEpsilon d)
      (1 + ladderEpsilon d + 6 * l) 1) (Ioi 0) := by
    apply integrableOn_betaPrime
    · simp only [add_re, one_re]; linarith [(abs_le.mp he).1]
    · simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
      linarith [(abs_le.mp he).1, (abs_le.mp hl').1]
    · exact one_pos
  exact (((ladderOuterFace_y1 he hl').add ((ladderOuterFace_y2 he hl').const_mul
    (ladderEpsilon d))).mul_prod (hX.mul_prod hU)).const_mul _

theorem ladderOuterFace_integral {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    ∫ p, ladderOuterFace d l p.1 p.2.1 p.2.2 ∂ladderRadialMeasure = ladderOuterFaceValue d l := by
  obtain ⟨he, hl', _, hv⟩ := ladderFaceBounds hd hl hc
  unfold ladderOuterFace ladderOuterFaceValue
  dsimp only
  rw [integral_const_mul, ladderIntegral_prod_three
    (fun Y => ladderBetaKernel (1 - 2 * ladderEpsilon d - l) (2 + 6 * l) Y +
      ladderEpsilon d * ladderBetaKernel (2 - 2 * ladderEpsilon d - l) (1 + 6 * l) Y) _ _,
    integral_add (ladderOuterFace_y1 he hl') ((ladderOuterFace_y2 he hl').const_mul _),
    integral_const_mul, ladderBetaKernel_integral, ladderBetaKernel_integral,
    ladderBetaKernel_integral, ladderBetaPrime_integral]
  all_goals
    first
    | exact hv
    | simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
      linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hl').1, (abs_le.mp hl').2]

end QED.DimReg.LadderBridge
