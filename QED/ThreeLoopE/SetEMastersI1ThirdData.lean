/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton

/-!
# Rational weights for the last photon

Express the two-photon kernel as one logarithm of a determinant ratio and
four logarithms of affine factors. The weights exhibit the denominators
that occur in the last partial fraction calculation.
-/

public section

open Real

namespace QED.ThreeLoopE

/-- The unscaled centered intercept of a denominator, before division by the numerator slope. -/
@[expose] def i1LastIntercept (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1

/-- The rational weight of the logarithm of the determinant ratio. -/
@[expose] noncomputable def i1LastEdgeWeight (a q : ℝ × ℝ) : ℝ :=
  (a.2*q.1 + a.1*q.2) / (2*q.2^2*q.1^2)

/-- The rational weight of an affine logarithm. The last denominator has an extra term. -/
@[expose] noncomputable def i1LastLogWeight (a l q : ℝ × ℝ) (e : ℝ) : ℝ :=
  (-a.2 * (l.2 / i1LastIntercept l q) +
    i1LastIntercept a q / 2 * (l.2 / i1LastIntercept l q)^2) / q.2^2 +
    e / i1LastIntercept l q

private theorem i1LastLogWeight_eq {a l q : ℝ × ℝ} (hm : q.2 ≠ 0) (e : ℝ) :
    (i1SecondResidue (i1Center a q) (i1Center l q) + e/(i1Center l q).1) / q.2 =
      i1LastLogWeight a l q e := by
  by_cases h : i1LastIntercept l q = 0
  · have hh : l.1*q.2-l.2*q.1 = 0 := h
    simp [i1LastLogWeight, i1LastIntercept, i1Center, i1SecondResidue, hh]
  · have hh : l.1*q.2-l.2*q.1 ≠ 0 := h
    unfold i1LastLogWeight i1LastIntercept i1Center i1SecondResidue
    dsimp only
    field_simp [hh]

private theorem i1LastEdgeWeight_eq {a q : ℝ × ℝ} (hn : q.1 ≠ 0) (hm : q.2 ≠ 0) :
    ((i1Center a q).2 / q.1 + (i1Center a q).1 / (2*q.1^2)) / q.2 =
      i1LastEdgeWeight a q := by
  unfold i1LastEdgeWeight i1Center
  dsimp only
  field_simp
  ring

private theorem i1LastCentered_at_intercept {p q : ℝ × ℝ} (hm : q.2 ≠ 0) :
    i1AffineAt (i1Center p q) q.1 = p.1 := by
  rw [i1Center_apply hm, sub_self, zero_div, i1AffineAt, mul_zero, zero_add]

private theorem i1LastCentered_slope_div {p q : ℝ × ℝ} (hm : q.2 ≠ 0) :
    i1AffineAt (i1Center p q) q.1 / (i1Center p q).2 = p.1*q.2/p.2 := by
  rw [i1LastCentered_at_intercept hm]
  unfold i1Center
  dsimp only
  by_cases hp : p.2 = 0
  · simp [hp]
  · field_simp

/-- The two-photon formula rearranged by the logarithms needed for the third integration. -/
theorem i1TwoPhotonKernel_eq_lastLog {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (h7 : 0 < y 7)
    (hn : (i1RawQ y).1 ≠ 0) :
    let a := i1RawA y
    let b := i1RawB y
    let c := i1RawC y
    let d := i1RawD y
    let q := i1RawQ y
    i1TwoPhotonKernel y =
      i1LastEdgeWeight a q * log (a.1*d.1/(b.1*c.1)) -
      i1LastLogWeight a a q 0 * log (a.1*q.2/a.2) +
      i1LastLogWeight a b q 0 * log (b.1*q.2/b.2) +
      i1LastLogWeight a c q 0 * log (c.1*q.2/c.2) -
      i1LastLogWeight a d q 1 * log (d.1*q.2/d.2) := by
  dsimp only
  let a := i1RawA y
  let b := i1RawB y
  let c := i1RawC y
  let d := i1RawD y
  let q := i1RawQ y
  obtain ⟨_, _, hb, _, hc, _, _, _, hm⟩ := i1Raw_positive h0 h1 h2 h3 h4 h7
  have hb' : i1AffineAt (i1Center b q) q.1 ≠ 0 := by
    rw [i1LastCentered_at_intercept hm.ne']
    exact hb.ne'
  have hc' : i1AffineAt (i1Center c q) q.1 ≠ 0 := by
    rw [i1LastCentered_at_intercept hm.ne']
    exact hc.ne'
  have hdet := i1SecondRaw_det y 0
  simp only [i1AffineAt, mul_zero, zero_add] at hdet
  have happly (p : ℝ × ℝ) :
      i1AffineAt (i1Center p q) q.1 = p.1 := i1LastCentered_at_intercept hm.ne'
  have hdiv (p : ℝ × ℝ) :
      p.1 / (i1Center p q).2 = p.1*q.2/p.2 := by
    calc
      _ = i1AffineAt (i1Center p q) q.1 / (i1Center p q).2 :=
        congrArg (· / (i1Center p q).2) (happly p).symm
      _ = _ := i1LastCentered_slope_div hm.ne'
  have hdet' : i1AffineAt (i1Center a q) q.1 * i1AffineAt (i1Center d q) q.1 -
      i1AffineAt (i1Center b q) q.1 * i1AffineAt (i1Center c q) q.1 = q.1^2 := by
    rw [happly, happly, happly, happly]
    exact hdet
  unfold i1TwoPhotonKernel i1SecondPrimitive
  dsimp only
  rw [i1SecondBoundary_eq hn hb' hc' hdet']
  simp only [q] at happly hdiv ⊢
  simp only [happly, hdiv]
  have haR := i1LastLogWeight_eq (a := a) (l := a) hm.ne' 0
  have hbR := i1LastLogWeight_eq (a := a) (l := b) hm.ne' 0
  have hcR := i1LastLogWeight_eq (a := a) (l := c) hm.ne' 0
  have hdR := i1LastLogWeight_eq (a := a) (l := d) hm.ne' 1
  have he := i1LastEdgeWeight_eq (a := a) hn hm.ne'
  simp only [zero_div, add_zero] at haR hbR hcR
  change _ = _ * log (a.1*d.1/(b.1*c.1)) - _ * log (a.1*q.2/a.2) +
    _ * log (b.1*q.2/b.2) + _ * log (c.1*q.2/c.2) - _ * log (d.1*q.2/d.2)
  simp only [a, b, c, d] at haR hbR hcR hdR he
  linear_combination log (a.1*d.1/(b.1*c.1))*he -
    log (a.1*q.2/a.2)*haR + log (b.1*q.2/b.2)*hbR +
    log (c.1*q.2/c.2)*hcR - log (d.1*q.2/d.2)*hdR

end QED.ThreeLoopE
