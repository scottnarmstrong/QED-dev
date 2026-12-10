/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdPrimitive
public import QED.ThreeLoopE.SetEMastersI1PartialFractions
import QED.ThreeLoopD.SetDMastersI3FValE3

/-!
# Last-photon logarithmic integral with negative poles

Each double pole contributes a finite endpoint. The logarithmic growth
of the simple poles cancels because the residues sum to zero.
-/

public section

open MeasureTheory Set Real Filter Topology Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Primitive for one affine logarithm times a rational function. -/
@[expose] noncomputable def i1ThirdOutsidePrimitive (r : ι → ℝ) (P : ℝ[X])
    (p s x : ℝ) : ℝ :=
  ∑ i, (i1SimplePole r P i * i1ThirdReciprocalPrim p (s + p*r i) (x-r i) +
    i1DoublePole r P i * i1ThirdDoublePrim p (s + p*r i) (x-r i))

/-- Translation preserves the positive-infinity filter. -/
theorem tendsto_i1Third_shift (r : ℝ) : Tendsto (fun x : ℝ => x - r) atTop atTop := by
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-r) tendsto_id

/-- Translating the logarithmic terms does not change the constant at infinity. -/
theorem tendsto_i1ThirdLogBaseline_shift (p r : ℝ) :
    Tendsto (fun x => i1ThirdLogBaseline p (x - r) - i1ThirdLogBaseline p x) atTop (𝓝 0) := by
  have h1 := (QED.ThreeLoopD.i3E_tendsto_log_sub (p := r) (q := 0)).const_mul (log p)
  have h2 : Tendsto (fun x => (log (x-r)^2 - log x^2) / 2) atTop (𝓝 0) := by
    rcases lt_trichotomy r 0 with hn | rfl | hp
    · have h := (QED.ThreeLoopD.i3E_tendsto_log_sq_sub (q := -r) (by linarith)).neg
      simp only [neg_zero] at h
      refine h.congr fun x => ?_
      rw [← sub_eq_add_neg]
      ring
    · simp
    · have h := (QED.ThreeLoopD.i3E_tendsto_log_sq_sub hp).comp (tendsto_i1Third_shift r)
      refine h.congr fun x => ?_
      simp only [Function.comp_apply, sub_add_cancel]
  have h := h1.add h2
  simp only [mul_zero, add_zero] at h
  refine h.congr fun x => ?_
  unfold i1ThirdLogBaseline
  ring

/-- The reciprocal primitive based at a translated pole has zero constant at infinity. -/
theorem tendsto_i1ThirdReciprocalPrim_shift {p : ℝ} (hp : 0 < p) (r q : ℝ) :
    Tendsto (fun x => i1ThirdReciprocalPrim p q (x-r) - i1ThirdLogBaseline p x)
      atTop (𝓝 0) := by
  have h1 := (tendsto_i1ThirdReciprocalPrim hp q).comp (tendsto_i1Third_shift r)
  have h2 := tendsto_i1ThirdLogBaseline_shift p r
  have h := h1.add h2
  rw [zero_add] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  ring

private theorem i1ThirdOutside_tendsto {r : ι → ℝ}
    (hinj : Function.Injective r) {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι)
    {p : ℝ} (hp : 0 < p) (s : ℝ) :
    Tendsto (i1ThirdOutsidePrimitive r P p s) atTop
      (𝓝 (∑ i, i1DoublePole r P i * -(p / (s + p*r i) * log p))) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_i1ThirdReciprocalPrim_shift hp (r i) (s + p*r i)).const_mul (i1SimplePole r P i)).add
      (((tendsto_i1ThirdDoublePrim hp (s + p*r i)).comp
        (tendsto_i1Third_shift (r i))).const_mul (i1DoublePole r P i))
  simp only [mul_zero, zero_add] at h
  refine h.congr fun x => ?_
  unfold i1ThirdOutsidePrimitive
  simp only [Function.comp_apply, mul_sub, sub_add_eq_add_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, i1_sum_simplePole_eq_zero hinj hP,
    zero_mul, sub_zero]

private theorem hasDerivAt_i1ThirdOutsidePrimitive {r : ι → ℝ} (hr : ∀ i, r i < 0)
    (hinj : Function.Injective r) {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι)
    {p s x : ℝ} (hp : 0 < p) (hs : 0 < s) (hx : 0 ≤ x) :
    HasDerivAt (i1ThirdOutsidePrimitive r P p s)
      (P.eval x / (∏ i, (x-r i)^2) * log (p*x+s)) x := by
  have hpos (i : ι) : 0 < x-r i := sub_pos.mpr ((hr i).trans_le hx)
  have hL : 0 < p*x+s := by positivity
  have hrepr (i : ι) : p * (x-r i) + (s+p*r i) = p*x+s := by ring
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
    have hg := (hasDerivAt_id' x).sub_const (r i)
    have hne : p * (x-r i) + (s+p*r i) ≠ 0 := (hrepr i) ▸ hL.ne'
    have hP1 := (hasDerivAt_i1ThirdReciprocalPrim hp (hpos i) (hrepr i ▸ hL)).comp x hg
    have hP2 := (hasDerivAt_i1ThirdDoublePrim (hpos i).ne' hne).comp x hg
    exact (hP1.const_mul (i1SimplePole r P i)).add (hP2.const_mul (i1DoublePole r P i))
  refine hd.congr_deriv ?_
  simp only [mul_one, hrepr]
  rw [i1_eval_div_prod_sq_eq_partialFractions hinj hP (fun i => (hpos i).ne' ∘ sub_eq_zero.mpr),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Integrate one logarithm times a rational function with distinct negative poles. -/
theorem integral_Ioi_i1ThirdOutside {r : ι → ℝ} (hr : ∀ i, r i < 0)
    (hinj : Function.Injective r) {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hint : IntegrableOn (fun x => P.eval x / (∏ i, (x-r i)^2) * log (p*x+s)) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), P.eval x / (∏ i, (x-r i)^2) * log (p*x+s)) =
      (∑ i, i1DoublePole r P i * -(p / (s + p*r i) * log p)) -
        i1ThirdOutsidePrimitive r P p s 0 :=
  integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => hasDerivAt_i1ThirdOutsidePrimitive hr hinj hP hp hs hx)
    hint (i1ThirdOutside_tendsto hinj hP hp s)

/-- Primitive for the constant logarithm case. -/
@[expose] noncomputable def i1ThirdConstantPrimitive (r : ι → ℝ) (P : ℝ[X])
    (s x : ℝ) : ℝ :=
  log s * ∑ i, (i1SimplePole r P i * log (x-r i) - i1DoublePole r P i / (x-r i))

/-- The rational primitive has zero constant at infinity after the residues cancel. -/
theorem tendsto_i1ThirdConstantPrimitive {r : ι → ℝ} (hinj : Function.Injective r)
    {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι) (s : ℝ) :
    Tendsto (i1ThirdConstantPrimitive r P s) atTop (𝓝 0) := by
  have H := tendsto_finsetSum Finset.univ fun i _ =>
    ((QED.ThreeLoopD.i3E_tendsto_log_sub (p := r i) (q := 0)).const_mul
      (i1SimplePole r P i)).sub
        (((tendsto_i1Third_shift (r i)).inv_tendsto_atTop).const_mul (i1DoublePole r P i))
  have h := H.const_mul (log s)
  simp only [mul_zero, sub_zero, Finset.sum_const_zero] at h
  refine h.congr fun x => ?_
  unfold i1ThirdConstantPrimitive
  congr 1
  simp only [mul_sub, Pi.inv_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    i1_sum_simplePole_eq_zero hinj hP, zero_mul, sub_zero, Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv]

/-- Differentiate the rational primitive for a constant logarithm. -/
theorem hasDerivAt_i1ThirdConstantPrimitive {r : ι → ℝ} (hr : ∀ i, r i < 0)
    (hinj : Function.Injective r) {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι)
    (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (i1ThirdConstantPrimitive r P s)
      (P.eval x / (∏ i, (x-r i)^2) * log s) x := by
  have hn (i : ι) : x - r i ≠ 0 := (sub_pos.mpr ((hr i).trans_le hx)).ne'
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
    have hg := (hasDerivAt_id' x).sub_const (r i)
    exact ((hg.log (hn i)).const_mul (i1SimplePole r P i)).sub
      ((hg.inv (hn i)).const_mul (i1DoublePole r P i))
  have H' : HasDerivAt (i1ThirdConstantPrimitive r P s)
      (log s * ∑ i, (i1SimplePole r P i * (1/(x-r i)) -
        i1DoublePole r P i * (-1/(x-r i)^2))) x := by
    convert H.const_mul (log s) using 1
    funext z
    simp only [i1ThirdConstantPrimitive, Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]
  refine H'.congr_deriv ?_
  simp only [neg_div, mul_one_div, mul_neg, sub_neg_eq_add]
  rw [i1_eval_div_prod_sq_eq_partialFractions hinj hP (fun i => hn i ∘ sub_eq_zero.mpr), mul_comm]

/-- Primitive admitting both constant and strictly increasing affine logarithms. -/
@[expose] noncomputable def i1ThirdAffinePrimitive (r : ι → ℝ) (P : ℝ[X])
    (p s : ℝ) : ℝ → ℝ :=
  if p = 0 then i1ThirdConstantPrimitive r P s else i1ThirdOutsidePrimitive r P p s

/-- The primitive has this finite value at infinity, also for constant logarithms. -/
@[expose] noncomputable def i1ThirdAffineEndpoint (r : ι → ℝ) (P : ℝ[X])
    (p s : ℝ) : ℝ :=
  ∑ i, i1DoublePole r P i * -(p / (s + p*r i) * log p)

/-- The finite endpoint of the unified primitive. -/
theorem tendsto_i1ThirdAffinePrimitive {r : ι → ℝ} (hinj : Function.Injective r)
    {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι) {p : ℝ} (hp : 0 ≤ p) (s : ℝ) :
    Tendsto (i1ThirdAffinePrimitive r P p s) atTop (𝓝 (i1ThirdAffineEndpoint r P p s)) := by
  rcases hp.eq_or_lt with rfl | h
  · simpa only [i1ThirdAffinePrimitive, i1ThirdAffineEndpoint, ite_true, eq_self,
      zero_div, zero_mul, neg_zero, mul_zero, Finset.sum_const_zero] using
      tendsto_i1ThirdConstantPrimitive hinj hP s
  simpa [i1ThirdAffinePrimitive, i1ThirdAffineEndpoint, h.ne'] using
    i1ThirdOutside_tendsto hinj hP h s

/-- The unified primitive differentiates to the affine logarithm times the partial fractions. -/
theorem hasDerivAt_i1ThirdAffinePrimitive {r : ι → ℝ} (hr : ∀ i, r i < 0)
    (hinj : Function.Injective r) {P : ℝ[X]} (hP : P.natDegree + 2 ≤ 2 * Fintype.card ι)
    {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (i1ThirdAffinePrimitive r P p s)
      (P.eval x / (∏ i, (x-r i)^2) * log (p*x+s)) x := by
  rcases hp.eq_or_lt with rfl | h
  · rw [i1ThirdAffinePrimitive, ite_eq_left (show (0 : ℝ) = 0 from rfl), zero_mul, zero_add]
    exact hasDerivAt_i1ThirdConstantPrimitive hr hinj hP s hx
  simpa [i1ThirdAffinePrimitive, h.ne'] using
    hasDerivAt_i1ThirdOutsidePrimitive hr hinj hP h hs hx

end QED.ThreeLoopE
