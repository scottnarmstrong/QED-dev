/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2Red
public import QED.ThreeLoopD.SetDMastersI2P2UUBoundary
import QED.ThreeLoopD.SetDMastersI2P1FRect
import QED.ThreeLoopD.SetDMastersI2P1UTot

/-!
# The square-domain reduction of the squared log-𝒰 moment

All three radial chambers have the same integrated boundary term by
symmetry of the Feynman-parameter triangle. The established triangle to
square substitution sends the upper limit of the boundary integration to
the product of the two square coordinates.
-/

@[expose] public section

open Real Set MeasureTheory Function
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2UU_bound_symm {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    i2P2UUBoundary A B C = i2P2UUBoundary A C B := by
  rw [i2P2UUBoundary_eq hA hB hC, i2P2UUBoundary_eq hA hC hB, mul_comm (A + B) (A + C)]

private theorem i2P2UU_line_shift {x w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ y₄ in Ioi 0, ∫⁻ y₇ in Ioi 0, ∫⁻ y₈ in Ioi 0,
      ENNReal.ofReal (i2P2UU (x, w, y₄, y₇, y₈))) =
      ENNReal.ofReal (1 - w) *
        (i2P2UUBoundary ((1 - w) ^ 2 * x * (1 - x)) (w * (1 - w) * x)
            (w * (1 - w) * (1 - x)) +
         i2P2UUBoundary (w * (1 - w) * x) (w * (1 - w) * (1 - x))
            ((1 - w) ^ 2 * x * (1 - x)) +
         i2P2UUBoundary (w * (1 - w) * (1 - x)) ((1 - w) ^ 2 * x * (1 - x))
            (w * (1 - w) * x)) := by
  obtain ⟨hA, -, hB, -, hC, -⟩ := i2_lines_pos hx hw
  let A := w * (1 - w) * x
  let B := w * (1 - w) * (1 - x)
  let C := (1 - w) ^ 2 * x * (1 - x)
  let g (p : ℝ × ℝ × ℝ) := ENNReal.ofReal
    (log (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2 /
      (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2)
  change _ = ENNReal.ofReal (1 - w) *
    (i2P2UUBoundary C A B + i2P2UUBoundary A B C + i2P2UUBoundary B C A)
  rw [← i2P2UU_split_lines hC hA hB]
  change _ = ENNReal.ofReal (1 - w) * i2P2UULines C A B g
  unfold i2P2UULines
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← i2P1FRect_shift C]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₄ _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← i2P1FRect_shift A]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₇ _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← i2P1FRect_shift B]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₈ _ => ?_
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hw.2.le)]
  simp only [i2P2UU, i2U, i2LineA, i2LineB, i2LineC, A, B, C]
  have e : (y₄ + (1 - w) ^ 2 * x * (1 - x)) * (y₇ + w * (1 - w) * x) +
        (y₇ + w * (1 - w) * x) * (y₈ + w * (1 - w) * (1 - x)) +
        (y₈ + w * (1 - w) * (1 - x)) * (y₄ + (1 - w) ^ 2 * x * (1 - x)) =
      (y₇ + w * (1 - w) * x) * (y₈ + w * (1 - w) * (1 - x)) +
        (y₈ + w * (1 - w) * (1 - x)) * (y₄ + (1 - w) ^ 2 * x * (1 - x)) +
        (y₄ + (1 - w) ^ 2 * x * (1 - x)) * (y₇ + w * (1 - w) * x) := by ring
  rw [e]
  congr 1
  ring

private noncomputable def i2P2UUTri (u v : ℝ) : ℝ≥0∞ :=
  i2P2UUBoundary (u * v) (v * (1 - u - v)) ((1 - u - v) * u)

private theorem measurable_i2P2UUTri : Measurable (uncurry i2P2UUTri) := by
  let A (p : ℝ × ℝ) := p.1 * p.2
  let B (p : ℝ × ℝ) := p.2 * (1 - p.1 - p.2)
  let C (p : ℝ × ℝ) := (1 - p.1 - p.2) * p.1
  let Q (p : (ℝ × ℝ) × ℝ) :=
    A p.1 * (p.2 + B p.1) + (A p.1 + (p.2 + B p.1)) * C p.1
  let g (p : (ℝ × ℝ) × ℝ) := ENNReal.ofReal
    ((log (Q p) ^ 2 + 6 * log (Q p) + 14) / ((A p.1 + (p.2 + B p.1)) * Q p))
  have hg : Measurable g := by
    unfold g Q A B C
    fun_prop
  have e : uncurry i2P2UUTri = fun p => ENNReal.ofReal (A p) * ∫⁻ b in Ioi (0 : ℝ), g (p, b) := by
    funext p
    change i2P2UUBoundary (A p) (B p) (C p) = _
    unfold i2P2UUBoundary
    rw [← i2P1FRect_shift (B p)]
  rw [e]
  exact (by unfold A; fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (A p)).mul
    hg.lintegral_prod_right'

private theorem i2P2UU_tri_reflect :
    (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * (1 - x)) w) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u), i2P2UUTri u v := by
  rw [← i2P1US_xw_A measurable_i2P2UUTri]
  exact i2P1US_reflect 1 (fun x => ∫⁻ w in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * x) w)

private theorem i2P2UU_eq_triangle :
    (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2UU z)) =
      3 * ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u), i2P2UUTri u v := by
  have hm : Measurable (fun z => ENNReal.ofReal (i2P2UU z)) := by
    unfold i2P2UU i2U i2LineA i2LineB i2LineC
    fun_prop
  rw [i2P1U_lint_dom hm]
  let f1 (x w : ℝ) := ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * x) w
  let f2 (x w : ℝ) := ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * (1 - x)) w
  let f3 (x w : ℝ) := ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * x) ((1 - w) * (1 - x))
  have m1 : Measurable (uncurry f1) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - p.2)).mul
      (measurable_i2P2UUTri.comp (f := fun p : ℝ × ℝ => ((1 - p.2) * p.1, p.2)) (by fun_prop))
  have m2 : Measurable (uncurry f2) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - p.2)).mul
      (measurable_i2P2UUTri.comp
        (f := fun p : ℝ × ℝ => ((1 - p.2) * (1 - p.1), p.2)) (by fun_prop))
  have m12 : Measurable (uncurry fun x w => f1 x w + f2 x w) := m1.add m2
  have e x : (∫⁻ w in Ioo (0 : ℝ) 1, f1 x w + f2 x w + f3 x w) =
      (∫⁻ w in Ioo (0 : ℝ) 1, f1 x w) + (∫⁻ w in Ioo (0 : ℝ) 1, f2 x w) +
        ∫⁻ w in Ioo (0 : ℝ) 1, f3 x w := by
    have m12x : Measurable (fun w => f1 x w + f2 x w) := m12.comp measurable_prodMk_left
    have m1x : Measurable (f1 x) := m1.comp measurable_prodMk_left
    rw [lintegral_add_left m12x, lintegral_add_left m1x]
  have i1 : Measurable (fun x => ∫⁻ w in Ioo (0 : ℝ) 1, f1 x w) := m1.lintegral_prod_right'
  have i2 : Measurable (fun x => ∫⁻ w in Ioo (0 : ℝ) 1, f2 x w) := m2.lintegral_prod_right'
  have i12 : Measurable (fun x => (∫⁻ w in Ioo (0 : ℝ) 1, f1 x w) +
      (∫⁻ w in Ioo (0 : ℝ) 1, f2 x w)) := i1.add i2
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1, f1 x w + f2 x w + f3 x w := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
      rw [i2P2UU_line_shift hx hw]
      have hx0 := hx.1
      have hw0 := hw.1
      have hx1 := sub_pos.mpr hx.2
      have hw1 := sub_pos.mpr hw.2
      have e1 : 1 - (1 - w) * x - w = (1 - w) * (1 - x) := by ring
      have e2 : 1 - (1 - w) * (1 - x) - w = (1 - w) * x := by ring
      have e3 : 1 - (1 - w) * x - (1 - w) * (1 - x) = w := by ring
      simp only [f1, f2, f3, i2P2UUTri, e1, e2, e3]
      have h₁ : i2P2UUBoundary ((1 - w) * x * w) (w * ((1 - w) * (1 - x)))
            ((1 - w) * (1 - x) * ((1 - w) * x)) =
          i2P2UUBoundary (w * (1 - w) * x) (w * (1 - w) * (1 - x))
            ((1 - w) ^ 2 * x * (1 - x)) := by
        congr 1 <;> ring
      have h₂ : i2P2UUBoundary ((1 - w) * (1 - x) * w) (w * ((1 - w) * x))
            ((1 - w) * x * ((1 - w) * (1 - x))) =
          i2P2UUBoundary (w * (1 - w) * (1 - x)) ((1 - w) ^ 2 * x * (1 - x))
            (w * (1 - w) * x) := by
        rw [i2P2UU_bound_symm (by positivity) (by positivity) (by positivity)]
        congr 1 <;> ring
      have h₃ : i2P2UUBoundary ((1 - w) * x * ((1 - w) * (1 - x)))
          ((1 - w) * (1 - x) * w) (w * ((1 - w) * x)) =
          i2P2UUBoundary ((1 - w) ^ 2 * x * (1 - x)) (w * (1 - w) * x)
            (w * (1 - w) * (1 - x)) := by
        rw [i2P2UU_bound_symm (by positivity) (by positivity) (by positivity)]
        congr 1 <;> ring
      rw [h₁, h₂, h₃]
      ring
    _ = _ := by
      simp_rw [e]
      rw [lintegral_add_left i12, lintegral_add_left i1]
      change (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - w) * i2P2UUTri ((1 - w) * x) w) + _ + _ = _
      rw [i2P1US_xw_A measurable_i2P2UUTri, show (∫⁻ x in Ioo (0 : ℝ) 1,
          ∫⁻ w in Ioo (0 : ℝ) 1, f2 x w) = _ from i2P2UU_tri_reflect]
      rw [show (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1, f3 x w) = _
        from i2P1US_xw_C measurable_i2P2UUTri]
      ring

/-- The nonnegative quadratic numerator of the boundary integral. -/
noncomputable def i2P2UUPoly (a z : ℝ) : ℝ :=
  log (a ^ 2 * (1 - z) / z) ^ 2 + 6 * log (a ^ 2 * (1 - z) / z) + 14

/-- Reduction of the squared log-𝒰 moment to the unit square and the boundary variable. -/
theorem lintegral_i2P2UU_eq_square :
    (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2UU z)) =
      3 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo 0 (s * t),
        ENNReal.ofReal (i2P2UUPoly (s * t * (1 - s) * (1 - t) / (1 - s * t) ^ 2) z /
          ((s * t) * (1 - s * t) * (1 - z))) := by
  rw [i2P2UU_eq_triangle, i2P1US_tri_sq measurable_i2P2UUTri]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs0 := hs.1
  have ht0 := ht.1
  have hst : 0 < s * t := mul_pos hs0 ht0
  have h1st : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hs' : 0 < 1 - s := sub_pos.mpr hs.2
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  let u := s * (1 - t) / (1 - s * t)
  let v := t * (1 - s) / (1 - s * t)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < 1 - u - v := by
    unfold u v
    have e : 1 - s * (1 - t) / (1 - s * t) - t * (1 - s) / (1 - s * t) =
        ((1 - s) * (1 - t)) / (1 - s * t) := by field_simp; ring
    rw [e]
    positivity
  have ea : u * v = s * t * (1 - s) * (1 - t) / (1 - s * t) ^ 2 := by
    unfold u v
    field_simp [h1st.ne']
  have ez : (u * v) ^ 2 / ((u * v + v * (1 - u - v)) * (u * v + (1 - u - v) * u)) =
      s * t := by
    have e₁ : u * v + v * (1 - u - v) = v * (1 - v) := by ring
    have e₂ : u * v + (1 - u - v) * u = u * (1 - u) := by ring
    have e₃ : 1 - u = (1 - s) / (1 - s * t) := by
      unfold u
      field_simp [h1st.ne']
      ring
    have e₄ : 1 - v = (1 - t) / (1 - s * t) := by
      unfold v
      calc
        _ = ((1 - s * t) - t * (1 - s)) / (1 - s * t) := by
          rw [sub_div, div_self h1st.ne']
        _ = _ := by congr 1; ring
    rw [e₁, e₂, e₃, e₄]
    unfold u v
    field_simp [h1st.ne', hs.1.ne', ht.1.ne', hs'.ne', ht'.ne']
  change ENNReal.ofReal _ * i2P2UUTri u v = _
  unfold i2P2UUTri
  rw [i2P2UUBoundary_eq (mul_pos hu hv) (mul_pos hv hw) (mul_pos hw hu), ez,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← ea]
  change (1 - s) * (1 - t) / (1 - s * t) ^ 3 *
      (i2P2UUPoly (u * v) z / (u * v * (1 - z))) = _
  have e : (1 - s) * (1 - t) / (1 - s * t) ^ 3 / (u * v * (1 - z)) =
      1 / (s * t * (1 - s * t) * (1 - z)) := by
    rw [ea]
    field_simp [h1st.ne', hst.ne', hs'.ne', ht'.ne', hz1]
  calc
    _ = ((1 - s) * (1 - t) / (1 - s * t) ^ 3 / (u * v * (1 - z))) *
        i2P2UUPoly (u * v) z := by ring
    _ = _ := by rw [e]; ring

end QED.ThreeLoopD
