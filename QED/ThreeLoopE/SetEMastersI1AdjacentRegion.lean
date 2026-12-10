/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentPeriod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Pair fractions at fixed scale ratio

The ratio interval turns into one of two ordinary intervals in the
pair fraction. Its endpoints separate the chart from the zero of the
shape denominator. Both simple scale coefficients become derivatives
of rational functions in this fraction.
-/

public section

open Set

namespace QED.ThreeLoopE

/-- Pair fraction at which the positive radial variable reaches zero. -/
@[expose] noncomputable def i1AdjacentRatioThreshold (p q z : ℝ) : ℝ :=
  z*q/(p+z*q)

/-- Scale ratio at infinity, independent of the pair fraction. -/
@[expose] noncomputable def i1AdjacentRatioInfinity (p q : ℝ) : ℝ :=
  (1-q)/(1-p)

/-- Reorder the physical scale-ratio domain at fixed p, q and z. -/
theorem i1AdjacentRatioInterval_iff {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    {z : ℝ} (hz : 0 < z) :
    let A := w 0
    let p := w 1
    let q := w 2
    z ∈ i1AdjacentRatioInterval w ↔
      (i1AdjacentRatioInfinity p q < z ∧ i1AdjacentRatioThreshold p q z < A) ∨
      (z < i1AdjacentRatioInfinity p q ∧ A < i1AdjacentRatioThreshold p q z) := by
  let A := w 0
  let p := w 1
  let q := w 2
  have ha : A ∈ Ioo (0 : ℝ) 1 := hw 0
  have hp : p ∈ Ioo (0 : ℝ) 1 := hw 1
  have hq : q ∈ Ioo (0 : ℝ) 1 := hw 2
  have hD : 0 < (1-A)*q := mul_pos (sub_pos.mpr ha.2) hq.1
  have hP : 0 < p+z*q := add_pos hp.1 (mul_pos hz hq.1)
  have he : z < A*p/((1-A)*q) ↔ i1AdjacentRatioThreshold p q z < A := by
    rw [lt_div_iff₀ hD, i1AdjacentRatioThreshold, div_lt_iff₀ hP]
    constructor <;> intro H <;> linarith
  have he' : A*p/((1-A)*q) < z ↔ A < i1AdjacentRatioThreshold p q z := by
    rw [div_lt_iff₀ hD, i1AdjacentRatioThreshold, lt_div_iff₀ hP]
    constructor <;> intro H <;> linarith
  let v := i1AdjacentAmplitudes w
  have hI : v 2*(v 0+v 1)/(v 1*(v 2+v 3)) = i1AdjacentRatioInfinity p q := by
    change ((1-A)*(1-q)*(A*p+A*(1-p)))/(A*(1-p)*((1-A)*(1-q)+(1-A)*q)) = _
    rw [show A*p+A*(1-p)=A by ring, show (1-A)*(1-q)+(1-A)*q=1-A by ring]
    rw [show (1-A)*(1-q)*A = A*(1-A)*(1-q) by ring,
      show A*(1-p)*(1-A) = A*(1-A)*(1-p) by ring]
    exact i1ScaleMobius_adjacent_infty (q := q) ha.1 ha.2 hp.2
  change z ∈ Ioo (min (A*p/((1-A)*q)) _) (max (A*p/((1-A)*q)) _) ↔ _
  rw [hI, mem_Ioo]
  generalize i1AdjacentRatioInfinity p q = y
  rcases le_total (A*p/((1-A)*q)) y with h | h
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · exact fun hz => Or.inr ⟨hz.2,he'.mp hz.1⟩
    · rintro (⟨hy,hA⟩ | ⟨hy,hA⟩)
      · exact (not_lt_of_ge h (hy.trans (he.mpr hA))).elim
      · exact ⟨he'.mpr hA,hy⟩
  · rw [min_eq_right h,max_eq_left h]
    constructor
    · exact fun hz => Or.inl ⟨hz.1,he.mp hz.2⟩
    · rintro (⟨hy,hA⟩ | ⟨hy,hA⟩)
      · exact ⟨hy,he.mpr hA⟩
      · exact (not_lt_of_ge h ((he'.mpr hA).trans hy)).elim

/-- The gap has the same sign as the difference between the ratio and its infinite endpoint. -/
theorem i1AdjacentGap_sign {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    {z : ℝ} (hz : 0 < z) (hi : z ∈ i1AdjacentRatioInterval w) :
    let y := i1AdjacentRatioInfinity (w 1) (w 2)
    (y < z ∧ 0 < i1AdjacentGap w) ∨ (z < y ∧ i1AdjacentGap w < 0) := by
  let A := w 0
  let p := w 1
  let q := w 2
  have hp : p ∈ Ioo (0 : ℝ) 1 := hw 1
  have hq : q ∈ Ioo (0 : ℝ) 1 := hw 2
  have hP : 0 < p+z*q := add_pos hp.1 (mul_pos hz hq.1)
  have hT : 0 < p*(1-p)+q*(1-q) := add_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_pos hq.1 (sub_pos.mpr hq.2))
  let H (x : ℝ) := x*p*(1-p)-(1-x)*q*(1-q)
  have he : H (i1AdjacentRatioThreshold p q z) = p*q*(z*(1-p)-(1-q))/(p+z*q) := by
    unfold H i1AdjacentRatioThreshold
    field_simp [hP.ne']
    ring
  have hmono : StrictMono H := by
    intro x y hxy
    have H' : H y-H x = (y-x)*(p*(1-p)+q*(1-q)) := by unfold H; ring
    exact sub_pos.mp (H'.trans_gt (mul_pos (sub_pos.mpr hxy) hT))
  rcases (i1AdjacentRatioInterval_iff hw hz).mp hi with h | h
  · have hpos : 0 < z*(1-p)-(1-q) :=
      sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hp.2)).mp h.1)
    have hbound : 0 < H (i1AdjacentRatioThreshold p q z) := he ▸
      div_pos (mul_pos (mul_pos hp.1 hq.1) hpos) hP
    exact Or.inl ⟨h.1,hbound.trans (hmono h.2)⟩
  · have hneg : z*(1-p)-(1-q) < 0 :=
      sub_neg.mpr ((lt_div_iff₀ (sub_pos.mpr hp.2)).mp h.1)
    have hbound : H (i1AdjacentRatioThreshold p q z) < 0 := he ▸
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp.1 hq.1) hneg) hP
    exact Or.inr ⟨h.1,(hmono h.2).trans hbound⟩

/-- A fixed numerator over the square of the shape gap is a rational derivative. -/
theorem hasDerivAt_i1AdjacentGapPrimitive {A p q : ℝ} (k : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hH : A*p*(1-p)-(1-A)*q*(1-q) ≠ 0) :
    HasDerivAt (fun x : ℝ => -k /
      ((p*(1-p)+q*(1-q))*(x*p*(1-p)-(1-x)*q*(1-q))))
      (k/(A*p*(1-p)-(1-A)*q*(1-q))^2) A := by
  let T := p*(1-p)+q*(1-q)
  have hT : 0 < T := add_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_pos hq.1 (sub_pos.mpr hq.2))
  have hd : HasDerivAt (fun x : ℝ => x*p*(1-p)-(1-x)*q*(1-q)) T A := by
    have H := ((hasDerivAt_id' A).mul_const p |>.mul_const (1-p)).sub
      (((hasDerivAt_id' A).const_sub 1).mul_const q |>.mul_const (1-q))
    exact H.congr_deriv (by dsimp [T]; ring)
  have HD := ((hd.const_mul T).inv (mul_ne_zero hT.ne' hH)).const_mul (-k)
  simp only [div_eq_mul_inv]
  refine HD.congr_deriv ?_
  field_simp [hT.ne',hH]

end QED.ThreeLoopE
