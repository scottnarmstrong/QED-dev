/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Assembly
public import QED.FourLoop.SetThree.Num.Exist

/-!
# Exact relations in the form for the assembly

* `polyComb`: a relation `q v = Σ p_κ I(κ)` with polynomials `q`, `p_κ` in `d` and `T` gives `v`
  as a combination of labels, if `q` does not vanish (`re_eq_polyComb`). The counterterms and the
  derivatives of the products have this form, and so have labels (`Row.holds_polyComb`);
* `hasDerivAt_label`: the derivative of a label of `prob`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### Relations with polynomials in `d` and `T` -/

/-- The combination `E`, divided by `c` and by the product of the polynomials `F`. -/
noncomputable def polyComb (c : ℝ) (F : List (List (ℕ × ℕ × ℤ)))
    (E : List (ℕ × List (ℕ × ℕ × ℤ))) : Comb :=
  E.map fun u => (fun d T => evL u.2 d T / (c * (F.map fun f => evL f d T).prod), u.1)

/-- **An exact relation as a combination of labels.** -/
theorem re_eq_polyComb {P : Prob} {d T c : ℝ} {F : List (List (ℕ × ℕ × ℤ))}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} {v : ℂ} (hc : c ≠ 0)
    (hF : (F.map fun f => evL f (d : ℂ) (T : ℂ)).prod ≠ 0)
    (h : (F.map fun f => evL f (d : ℂ) (T : ℂ)).prod * (c * v) =
      (E.map fun u => evL u.2 (d : ℂ) (T : ℂ) * P.value d T u.1).sum) :
    v.re = (polyComb c F E).val P d T := by
  have e : (F.map fun f => evL f (d : ℂ) (T : ℂ)).prod =
      (((F.map fun f => evL f d T).prod : ℝ) : ℂ) := by
    simp only [evL_ofReal]
    clear hF h
    induction F with
    | nil => simp
    | cons f F ih => simp only [List.map_cons, List.prod_cons, ih, Complex.ofReal_mul]
  rw [e] at hF h
  have hF' : (F.map fun f => evL f d T).prod ≠ 0 := by exact_mod_cast hF
  have h1 := congrArg Complex.re h
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_sum] at h1
  have h2 : v.re = (E.map fun u => (evL u.2 (d : ℂ) (T : ℂ) * P.value d T u.1).re).sum /
      (c * (F.map fun f => evL f d T).prod) := by
    rw [← h1]
    field_simp
  rw [h2, Comb.val, polyComb, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [evL_ofReal, Complex.re_ofReal_mul]
  simp only [Function.comp_apply, labelVal]
  ring

/-- An exact relation for the label `κ` gives a row of each order. -/
theorem Row.holds_polyComb {P : Prob} {S : Finset ℝ} {κ : ℕ} {F : List (List (ℕ × ℕ × ℤ))}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} (w : ℤ)
    (h : Near S fun d T => (F.map fun f => evL f (d : ℂ) (T : ℂ)).prod ≠ 0 ∧
      (F.map fun f => evL f (d : ℂ) (T : ℂ)).prod * P.value d T κ =
        (E.map fun u => evL u.2 (d : ℂ) (T : ℂ) * P.value d T u.1).sum) :
    (ofLabel κ (polyComb 1 F E) w).Holds P S := by
  refine holds_ofLabel (BigO.zero.congr (h.mono fun d T ⟨h1, h2⟩ => ?_))
  rw [labelVal, re_eq_polyComb one_ne_zero h1 (by rw [Complex.ofReal_one, one_mul]; exact h2),
    sub_self]

/-! ### The derivative of a label -/

/-- In the sector of the label `κ` only the variable `i` depends on `T`; the powers off the lines
are not positive, and the power of `i` can be raised. -/
def slopeOk (κ i : ℕ) : Bool :=
  decide (κ / 16 ^ 9 < 31 ∧ i < 9 ∧ dgt κ i ≤ 14) && (List.range 9).all fun j =>
    decide (((prob.sec (κ / 16 ^ 9)).var j).b = if j = i then 1 else 0) &&
      (decide (j < (prob.sec (κ / 16 ^ 9)).N) || decide (dgt κ j ≤ 6))

/-- **The derivative of a label in the squared mass of the photon**: minus the power times the
label with the power raised by one. -/
theorem hasDerivAt_label {κ i : ℕ} (h : slopeOk κ i = true) {d T : ℝ} (hd : d ∈ Dims)
    (hT : 0 < T) : HasDerivAt (fun t => labelVal prob d t κ)
      (-(((dgt κ i : ℤ) - 6 : ℤ) : ℝ) * labelVal prob d T (κ + 16 ^ i)) T := by
  simp only [slopeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨h1, hi, h14⟩, h2⟩ := h
  refine hasDerivAt_labelVal ?_
  obtain ⟨k, hk⟩ : ∃ k, κ / 16 ^ 9 = k := ⟨_, rfl⟩
  rw [hk] at h1 h2
  have h9 := sec_nine k h1
  have hi' : i < (prob.sec k).N + (prob.sec k).M := by omega
  have h3 := (fams k h1).hasDerivAt_val rfl (irr_of_dims hd) (zero_lt_four.trans hd.1) hT
    (n := idx _ κ) fun b hb => by
      have h4 := (h2 b (by have := b.2; omega)).2.resolve_left fun h5 =>
        hb (mem_range_lines.2 h5)
      rw [idx]
      omega
  rw [Finset.sum_eq_single_of_mem (⟨i, hi'⟩ : Fin ((prob.sec k).N + (prob.sec k).M))
    (Finset.mem_univ _) fun b _ hbi => ?_] at h3
  · simp only [(h2 i hi).1, ite_true, Int.cast_one, one_mul] at h3
    rw [← idx_add h14 hi', ← prob.value_eq ((sec_add h14 hi).trans hk)] at h3
    exact h3.congr_of_eventuallyEq (.of_forall fun s => prob.value_eq hk)
  · rw [(h2 b (by have := b.2; omega)).1, ite_eq_right fun h => hbi (Fin.ext h)]
    simp

end QED.FourLoop.SetThree.Num

end
