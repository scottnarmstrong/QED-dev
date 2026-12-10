/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleChart
public import QED.ThreeLoopE.SetEMastersI1RadialHyperlog
import Mathlib.Algebra.BigOperators.Fin

/-!
# Monic affine factors of the electron period

Compose the two factor tables on the physical chart and normalize every
nonconstant affine factor to its real root. Constant factors are absorbed
in the prefactor, including when a source polynomial is identically zero.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- Multiply two affine products by concatenating their factor lists. -/
@[expose] noncomputable def i1ScaleMultiply (R S : ℝ × List (ℝ × ℝ)) :
    ℝ × List (ℝ × ℝ) :=
  (R.1*S.1, R.2++S.2)

private theorem i1ScaleAffineProduct_multiply (R S : ℝ × List (ℝ × ℝ)) (s : ℝ) :
    i1ScaleAffineProduct (i1ScaleMultiply R S) s =
      i1ScaleAffineProduct R s * i1ScaleAffineProduct S s := by
  simp only [i1ScaleAffineProduct, i1ScaleMultiply, List.map_append, List.prod_append]
  ring

/-- Affine factors of one homogeneous atom in the unit chart. -/
@[expose] noncomputable def i1ScaleAtomRow (w u v : ℝ) (i : Fin 30) :
    ℝ × List (ℝ × ℝ) :=
  let p := i1ScaleAtomFactors w u v i
  (p.1 / (u^2-v^2)^i1ScaleAtomDegree i, p.2)

private theorem i1ScaleAtomRow_eval {u v : ℝ} (hd : u^2-v^2 ≠ 0) (s w : ℝ) (i : Fin 30) :
    i1ScaleAffineProduct (i1ScaleAtomRow w u v i) s =
      i1ScaleAtom (i1ScaleUnitPoint s w u v) i := by
  rw [i1ScaleAtom_unit s w u v hd]
  simp only [i1ScaleAtomRow, i1ScaleAffineProduct]
  ring

/-- Compose the homogeneous factorization table with the radial factorization table. -/
@[expose] noncomputable def i1ScaleSourceRow (w u v : ℝ) (p : ℝ × List (Fin 30)) :
    ℝ × List (ℝ × ℝ) :=
  (p.2.map (i1ScaleAtomRow w u v)).foldr i1ScaleMultiply (p.1, [])

theorem i1ScaleSourceRow_eval {u v : ℝ} (hd : u^2-v^2 ≠ 0) (s w : ℝ)
    (p : ℝ × List (Fin 30)) :
    i1ScaleAffineProduct (i1ScaleSourceRow w u v p) s =
      i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) p := by
  obtain ⟨c, l⟩ := p
  induction l with
  | nil => simp [i1ScaleSourceRow, i1ScaleAffineProduct, i1ScaleAtomProduct]
  | cons i l ih =>
    change i1ScaleAffineProduct (i1ScaleMultiply (i1ScaleAtomRow w u v i)
      (i1ScaleSourceRow w u v (c,l))) s = _
    rw [i1ScaleAffineProduct_multiply, ih, i1ScaleAtomRow_eval hd]
    simp only [i1ScaleAtomProduct, List.map_cons, List.prod_cons]
    ring

/-- Normalize a list of affine factors, retaining constant factors in the prefactor. -/
@[expose] noncomputable def i1ScaleMonicTail : List (ℝ × ℝ) → ℝ × List ℝ
  | [] => (1, [])
  | (a,p)::xs =>
    let q := i1ScaleMonicTail xs
    if p = 0 then (a*q.1, q.2) else (p*q.1, (-a/p)::q.2)

/-- The leading factor and list of real roots, counting multiplicities. -/
@[expose] noncomputable def i1ScaleMonicRow (p : ℝ × List (ℝ × ℝ)) : ℝ × List ℝ :=
  let q := i1ScaleMonicTail p.2
  (p.1*q.1, q.2)

private theorem i1ScaleMonicTail_eval (l : List (ℝ × ℝ)) (s : ℝ) :
    (l.map (fun p => p.1 + p.2*s)).prod =
      (i1ScaleMonicTail l).1 * ((i1ScaleMonicTail l).2.map (fun r => s-r)).prod := by
  induction l with
  | nil => simp [i1ScaleMonicTail]
  | cons head l ih =>
    obtain ⟨a,p⟩ := head
    simp only [List.map_cons, List.prod_cons, ih]
    by_cases h : p = 0
    · simp [i1ScaleMonicTail, h, mul_assoc]
    · simp only [i1ScaleMonicTail, ite_eq_right h, List.map_cons, List.prod_cons]
      field_simp [h]
      ring

/-- Evaluate a product on the scale line in monic factor form. -/
theorem i1ScaleMonicRow_eval (p : ℝ × List (ℝ × ℝ)) (s : ℝ) :
    i1ScaleAffineProduct p s =
      (i1ScaleMonicRow p).1 * ∏ i : Fin (i1ScaleMonicRow p).2.length,
        (s-(i1ScaleMonicRow p).2[i.1]) := by
  rw [Fin.prod_univ_fun_getElem]
  simp only [i1ScaleMonicRow, i1ScaleAffineProduct, i1ScaleMonicTail_eval, mul_assoc]

/-- On an open interval avoiding the roots, the logarithm is a sum of single-letter integrals. -/
theorem i1ScaleAffineProduct_log {l u b : ℝ} (hb : b ∈ Ioo l u)
    (p : ℝ × List (ℝ × ℝ)) (h : i1ScaleAffineProduct p b ≠ 0)
    (hr : ∀ i : Fin (i1ScaleMonicRow p).2.length, (i1ScaleMonicRow p).2[i.1] ∉ Ioo l u) :
    (Ioo l u).EqOn (fun s => log (i1ScaleAffineProduct p s))
      (fun s => log (i1ScaleAffineProduct p b) +
        ∑ i : Fin (i1ScaleMonicRow p).2.length,
          i1RadialHyperlog b [(i1ScaleMonicRow p).2[i.1]] s) := by
  have hc : (i1ScaleMonicRow p).1 ≠ 0 := by
    intro hz
    exact h (by rw [i1ScaleMonicRow_eval, hz, zero_mul])
  intro s hs
  have H := i1RadialHyperlog_log_prod hb
    (fun i : Fin (i1ScaleMonicRow p).2.length => (i1ScaleMonicRow p).2[i.1])
    (fun _ => (1 : ℤ)) hc hr hs
  simpa only [zpow_one, Int.cast_one, one_mul, ← i1ScaleMonicRow_eval] using H


/-- The letters of a quotient, with the denominator letters in the right component. -/
@[expose] noncomputable def i1ScaleQuotientRoot (A B : ℝ × List (ℝ × ℝ)) :
    Fin (i1ScaleMonicRow A).2.length ⊕ Fin (i1ScaleMonicRow B).2.length → ℝ :=
  Sum.elim (fun i => (i1ScaleMonicRow A).2[i.1]) (fun i => (i1ScaleMonicRow B).2[i.1])

/-- The logarithmic multiplicity of a numerator or denominator factor. -/
@[expose] def i1ScaleQuotientSign {m n : ℕ} : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => -1)

private theorem i1ScaleAffineProduct_ne {l u b : ℝ}
    (p : ℝ × List (ℝ × ℝ)) (h : i1ScaleAffineProduct p b ≠ 0)
    (hr : ∀ i : Fin (i1ScaleMonicRow p).2.length, (i1ScaleMonicRow p).2[i.1] ∉ Ioo l u)
    {s : ℝ} (hs : s ∈ Ioo l u) : i1ScaleAffineProduct p s ≠ 0 := by
  have hc : (i1ScaleMonicRow p).1 ≠ 0 := by
    intro hz
    exact h (by rw [i1ScaleMonicRow_eval, hz, zero_mul])
  rw [i1ScaleMonicRow_eval]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hs (hr i)))

private theorem differentiable_i1ScaleAffineProduct (p : ℝ × List (ℝ × ℝ)) :
    Differentiable ℝ (i1ScaleAffineProduct p) := by
  unfold i1ScaleAffineProduct
  simp only [← Fin.prod_univ_fun_getElem]
  exact (differentiable_const p.1).mul (Differentiable.fun_finsetProd fun i _ =>
    ((differentiable_const p.2[i.1].1).add
      ((differentiable_const p.2[i.1].2).mul differentiable_id)))

/-- The logarithm of a quotient is the difference of the two affine letter sums. -/
theorem i1ScaleAffineProduct_log_div {l u b : ℝ} (hb : b ∈ Ioo l u)
    (A B : ℝ × List (ℝ × ℝ))
    (hA : i1ScaleAffineProduct A b ≠ 0) (hB : i1ScaleAffineProduct B b ≠ 0)
    (hr : ∀ i, i1ScaleQuotientRoot A B i ∉ Ioo l u) :
    (Ioo l u).EqOn (fun s => log (i1ScaleAffineProduct A s / i1ScaleAffineProduct B s))
      (fun s => log (i1ScaleAffineProduct A b / i1ScaleAffineProduct B b) +
        ∑ i, i1ScaleQuotientSign i * i1RadialHyperlog b [i1ScaleQuotientRoot A B i] s) := by
  intro s hs
  have hAr (i : Fin (i1ScaleMonicRow A).2.length) := hr (Sum.inl i)
  have hBr (i : Fin (i1ScaleMonicRow B).2.length) := hr (Sum.inr i)
  have hLA := i1ScaleAffineProduct_log hb A hA hAr hs
  have hLB := i1ScaleAffineProduct_log hb B hB hBr hs
  dsimp only at hLA hLB ⊢
  rw [Real.log_div (i1ScaleAffineProduct_ne A hA hAr hs) (i1ScaleAffineProduct_ne B hB hBr hs),
    Real.log_div hA hB, hLA, hLB, Fintype.sum_sum_type]
  simp only [i1ScaleQuotientSign, i1ScaleQuotientRoot, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_one_mul, Finset.sum_neg_distrib]
  ring

/-- When an affine quotient and its complement are factored, its dilogarithm has two letters. -/
theorem i1ScaleAffineProduct_dilog_div {l u b : ℝ} (hb : b ∈ Ioo l u)
    (A B C : ℝ × List (ℝ × ℝ))
    (hA : i1ScaleAffineProduct A b ≠ 0) (hB : i1ScaleAffineProduct B b ≠ 0)
    (hC : i1ScaleAffineProduct C b ≠ 0)
    (hr : ∀ i, i1ScaleQuotientRoot A B i ∉ Ioo l u)
    (hs : ∀ i, i1ScaleQuotientRoot C B i ∉ Ioo l u)
    (h1 : ∀ s ∈ Ioo l u, i1ScaleAffineProduct A s / i1ScaleAffineProduct B s < 1)
    (hc : ∀ s ∈ Ioo l u, i1ScaleAffineProduct C s =
      i1ScaleAffineProduct B s - i1ScaleAffineProduct A s) :
    let g (s : ℝ) := i1ScaleAffineProduct A s / i1ScaleAffineProduct B s
    (Ioo l u).EqOn (fun s => dilogI (g s)) (fun s => dilogI (g b) -
      ∑ i, i1ScaleQuotientSign i *
        (log (1-g b) * i1RadialHyperlog b [i1ScaleQuotientRoot A B i] s +
          ∑ j, i1ScaleQuotientSign j *
            i1RadialHyperlog b [i1ScaleQuotientRoot A B i, i1ScaleQuotientRoot C B j] s)) := by
  let g (s : ℝ) := i1ScaleAffineProduct A s / i1ScaleAffineProduct B s
  have hAr (i : Fin (i1ScaleMonicRow A).2.length) := hr (Sum.inl i)
  have hBr (i : Fin (i1ScaleMonicRow B).2.length) := hr (Sum.inr i)
  have hden (s : ℝ) (ht : s ∈ Ioo l u) := i1ScaleAffineProduct_ne B hB hBr ht
  have hg (s : ℝ) (ht : s ∈ Ioo l u) : HasDerivAt g (deriv g s) s :=
    (((differentiable_i1ScaleAffineProduct A s).div
      (differentiable_i1ScaleAffineProduct B s) (hden s ht))).hasDerivAt
  have hzero (s : ℝ) (ht : s ∈ Ioo l u) : g s ≠ 0 :=
    div_ne_zero (i1ScaleAffineProduct_ne A hA hAr ht) (hden s ht)
  have hcomp (s : ℝ) (ht : s ∈ Ioo l u) :
      1-g s = i1ScaleAffineProduct C s / i1ScaleAffineProduct B s := by
    unfold g
    rw [hc s ht, sub_div, div_self (hden s ht)]
  refine i1RadialHyperlog_dilog hb (i1ScaleQuotientRoot A B) i1ScaleQuotientSign
    (i1ScaleQuotientRoot C B) i1ScaleQuotientSign hg h1 hzero hr hs
    (i1ScaleAffineProduct_log_div hb A B hA hB hr) ?_
  intro s ht
  dsimp only
  rw [hcomp s ht, hcomp b hb]
  exact i1ScaleAffineProduct_log_div hb C B hC hB hs ht

end QED.ThreeLoopE
