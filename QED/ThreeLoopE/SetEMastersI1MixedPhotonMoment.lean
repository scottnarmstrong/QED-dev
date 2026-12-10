/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet
import QED.ThreeLoopD.SetDMastersI3FValE3

/-!
# Photon moments from mixed pole coefficients

For a fixed affine logarithm, every negative simple pole has the same
baseline at infinity. A zero sum of its simple coefficients removes this
baseline. Double poles have a finite endpoint contribution on their own.
-/

public section

open Set Real Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The antiderivative attached to a negative pole. -/
@[expose] noncomputable def i1MixedOutsidePrimitive (p s r a b x : ℝ) : ℝ :=
  if p = 0 then log s * (a*log (x-r)-b/(x-r))
  else a*i1ThirdReciprocalPrim p (s+p*r) (x-r) +
    b*i1ThirdDoublePrim p (s+p*r) (x-r)

private noncomputable def i1MixedOutsideLimit (p s r b : ℝ) : ℝ :=
  if p = 0 then 0 else b * -(p/(s+p*r)*log p)

private noncomputable def i1MixedOutsideBaseline (p s x : ℝ) : ℝ :=
  if p = 0 then log s*log x else i1ThirdLogBaseline p x

/-- Differentiation gives the simple and double pole times the affine logarithm. -/
theorem hasDerivAt_i1MixedOutsidePrimitive {p s r x a b : ℝ}
    (hp : 0 ≤ p) (hs : 0 < s) (hr : r < 0) (hx : 0 ≤ x) :
    HasDerivAt (i1MixedOutsidePrimitive p s r a b)
      ((a/(x-r)+b/(x-r)^2)*log (p*x+s)) x := by
  have hn := sub_pos.mpr (hr.trans_le hx)
  have h := (hasDerivAt_id' x).sub_const r
  by_cases hp0 : p = 0
  · subst p
    have H := (((h.log hn.ne').const_mul a).sub
      ((h.inv hn.ne').const_mul b)).const_mul (log s)
    have hF : (fun y : ℝ => log s*(a*log (y-r)-b*(y-r)⁻¹)) = i1MixedOutsidePrimitive 0 s r a b :=
      funext fun y => by simp only [i1MixedOutsidePrimitive, ite_true, div_eq_mul_inv]
    rw [← hF]
    refine H.congr_deriv ?_
    simp only [zero_mul, zero_add, sub_neg_eq_add, mul_neg,
      div_eq_mul_inv, neg_mul]
    ring
  · have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
    have hpos : 0 < p*x+s := by positivity
    have he : p*(x-r)+(s+p*r)=p*x+s := by ring
    have h1 := (hasDerivAt_i1ThirdReciprocalPrim hp' hn (he ▸ hpos)).comp x h
    have h2 := (hasDerivAt_i1ThirdDoublePrim hn.ne' (he ▸ hpos.ne')).comp x h
    have H := (h1.const_mul a).add (h2.const_mul b)
    have hF : (fun y : ℝ => a*i1ThirdReciprocalPrim p (s+p*r) (y-r) +
        b*i1ThirdDoublePrim p (s+p*r) (y-r)) = i1MixedOutsidePrimitive p s r a b :=
      funext fun y => by simp only [i1MixedOutsidePrimitive, ite_eq_right hp0]
    rw [← hF]
    refine H.congr_deriv ?_
    simp only [mul_one, he]
    ring

private theorem tendsto_i1MixedOutsidePrimitive {p : ℝ} (hp : 0 ≤ p) (s r a b : ℝ) :
    Tendsto (fun x => i1MixedOutsidePrimitive p s r a b x -
      a*i1MixedOutsideBaseline p s x) atTop (𝓝 (i1MixedOutsideLimit p s r b)) := by
  by_cases hp0 : p = 0
  · subst p
    have h1 := QED.ThreeLoopD.i3E_tendsto_log_sub (p := r) (q := 0)
    have h2 := ((tendsto_i1Third_shift r).inv_tendsto_atTop).const_mul b
    have H := ((h1.const_mul a).sub h2).const_mul (log s)
    simp only [mul_zero, sub_zero, i1MixedOutsideLimit, ite_true] at H ⊢
    apply H.congr
    intro x
    simp only [i1MixedOutsidePrimitive, i1MixedOutsideBaseline, ite_true, Pi.inv_apply,
      div_eq_mul_inv]
    ring_nf
  · have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
    have h1 := (tendsto_i1ThirdReciprocalPrim_shift hp' r (s+p*r)).const_mul a
    have h2 := ((tendsto_i1ThirdDoublePrim hp' (s+p*r)).comp
      (tendsto_i1Third_shift r)).const_mul b
    have H := h1.add h2
    simp only [mul_zero, zero_add, i1MixedOutsideLimit, ite_eq_right hp0] at H ⊢
    apply H.congr
    intro x
    simp only [i1MixedOutsidePrimitive, i1MixedOutsideBaseline, Function.comp_apply,
      ite_eq_right hp0]
    ring

/-- The sum of the primitives for finitely many negative poles. -/
@[expose] noncomputable def i1MixedOutsideSum {ι : Type*} [Fintype ι]
    (p s : ℝ) (r a b : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, i1MixedOutsidePrimitive p s (r i) (a i) (b i) x

/-- Its derivative in terms of the mixed partial fractions. -/
theorem hasDerivAt_i1MixedOutsideSum {ι : Type*} [Fintype ι] {p s x : ℝ} {r : ι → ℝ}
    (a b : ι → ℝ) (hp : 0 ≤ p) (hs : 0 < s) (hr : ∀ i, r i < 0) (hx : 0 ≤ x) :
    HasDerivAt (i1MixedOutsideSum p s r a b)
      ((∑ i, (a i/(x-r i)+b i/(x-r i)^2))*log (p*x+s)) x := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_i1MixedOutsidePrimitive (a := a i) (b := b i) hp hs (hr i) hx).congr_deriv ?_
  rw [Finset.sum_mul]

/-- Subtracting the value at zero leaves exactly the finite photon endpoint. -/
theorem tendsto_i1MixedOutsideSum_sub_zero {ι : Type*} [Fintype ι] {p : ℝ}
    (s : ℝ) (r a b : ι → ℝ) (hp : 0 ≤ p) (hSum : ∑ i, a i = 0) :
    Tendsto (fun x => i1MixedOutsideSum p s r a b x - i1MixedOutsideSum p s r a b 0)
      atTop (𝓝 (∑ i, i1LastPoleMoment p s (r i) (a i) (b i))) := by
  have H := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
    tendsto_i1MixedOutsidePrimitive hp s (r i) (a i) (b i)
  have H' := H.sub_const (i1MixedOutsideSum p s r a b 0)
  rw [i1MixedOutsideSum, ← Finset.sum_sub_distrib] at H'
  have he (i : ι) : i1MixedOutsideLimit p s (r i) (b i) -
      i1MixedOutsidePrimitive p s (r i) (a i) (b i) 0 =
        i1LastPoleMoment p s (r i) (a i) (b i) := by
    by_cases h : p = 0
    · simp [i1MixedOutsideLimit, i1MixedOutsidePrimitive, i1LastPoleMoment, h]
      ring
    · simp only [i1MixedOutsideLimit, i1MixedOutsidePrimitive, i1LastPoleMoment,
        ite_eq_right h, zero_sub]
  simp only [he] at H'
  apply H'.congr
  intro x
  simp only [i1MixedOutsideSum, Finset.sum_sub_distrib, ← Finset.sum_mul, hSum, zero_mul, sub_zero]

end QED.ThreeLoopE
