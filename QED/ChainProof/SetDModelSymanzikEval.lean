/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopSym
public import Mathlib.Basic.Complex.Basic

/-!
# Evaluation of the sparse Schwinger polynomials

Sparse polynomial products and linear forms in
`QED/DimReg/Symanzik.lean` evaluate as products and finite sums even when
some Schwinger coordinates are zero.
-/

public section

open QED.Algebra.IBPCert QED.DimReg.Symanzik

namespace QED.ChainProof.SetDModel

/-- The nonnegative-exponent evaluation on a Schwinger parameter vector. -/
@[expose] noncomputable def sdModelSchwingerMonomial {N : ℕ} (z : Fin N → ℂ)
    (e : List ℤ) : ℂ :=
  ∏ i : Fin N, z i ^ (e.getD i.val 0).toNat

private theorem monomial_zipWith {N : ℕ} (z : Fin N → ℂ) {a b : List ℤ}
    (ha : a.length = N) (hb : b.length = N)
    (ha' : ∀ k ∈ a, 0 ≤ k) (hb' : ∀ k ∈ b, 0 ≤ k) :
    sdModelSchwingerMonomial z (a.zipWith (· + ·) b) =
      sdModelSchwingerMonomial z a * sdModelSchwingerMonomial z b := by
  rw [sdModelSchwingerMonomial, sdModelSchwingerMonomial, sdModelSchwingerMonomial,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : i.val < (List.zipWith (· + ·) a b).length := by
    simpa only [List.length_zipWith, ha, hb, min_self] using i.isLt
  have hia : i.val < a.length := by simpa only [ha] using i.isLt
  have hib : i.val < b.length := by simpa only [hb] using i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib, Option.getD_some,
    List.getElem_zipWith]
  rw [Int.toNat_add (ha' _ (List.getElem_mem hia)) (hb' _ (List.getElem_mem hib)), pow_add]

private theorem eval_preMul_right {N : ℕ} (z : Fin N → ℂ) (d : ℂ)
    (t : List ℤ × Poly) (ht : t.1.length = N ∧ ∀ k ∈ t.1, 0 ≤ k)
    (m : LinComb) (hm : ∀ r ∈ m, r.1.length = N ∧ ∀ k ∈ r.1, 0 ≤ k) :
    LinComb.eval (sdModelSchwingerMonomial z) d
        (m.map fun u => (List.zipWith (· + ·) t.1 u.1, Poly.mul t.2 u.2)) =
      (Poly.eval d t.2 * sdModelSchwingerMonomial z t.1) *
        LinComb.eval (sdModelSchwingerMonomial z) d m := by
  induction m with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hu₁, hu₂⟩ := hm u (List.mem_cons_self ..)
    simp only [List.map_cons, LinComb.eval_cons, Poly.eval_mul,
      monomial_zipWith z ht.1 hu₁ ht.2 hu₂]
    rw [ih (fun r hr => hm r (List.mem_cons_of_mem u hr))]
    ring

private theorem eval_schwinger_append {N : ℕ} (z : Fin N → ℂ) (d : ℂ)
    (l m : LinComb) :
    LinComb.eval (sdModelSchwingerMonomial z) d (l ++ m) =
      LinComb.eval (sdModelSchwingerMonomial z) d l +
        LinComb.eval (sdModelSchwingerMonomial z) d m := by
  induction l with
  | nil => simp
  | cons t ts ih => simp only [List.cons_append, LinComb.eval_cons, ih, add_assoc]

/-- Evaluation respects sparse multiplication for equal-length nonnegative exponent labels. -/
theorem sdModel_eval_schwinger_mul {N : ℕ} (z : Fin N → ℂ) (d : ℂ)
    {l m : LinComb} (hl : ∀ t ∈ l, t.1.length = N ∧ ∀ k ∈ t.1, 0 ≤ k)
    (hm : ∀ t ∈ m, t.1.length = N ∧ ∀ k ∈ t.1, 0 ≤ k) :
    LinComb.eval (sdModelSchwingerMonomial z) d (lcMul l m) =
      LinComb.eval (sdModelSchwingerMonomial z) d l *
      LinComb.eval (sdModelSchwingerMonomial z) d m := by
  simp only [lcMul, LinComb.eval_ofTerms]
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, eval_schwinger_append, LinComb.eval_cons]
    rw [eval_preMul_right z d t (hl t (List.mem_cons_self ..)) m hm,
      ih (fun r hr => hl r (List.mem_cons_of_mem t hr)), add_mul]

private theorem monomial_unitLabel {N : ℕ} (z : Fin N → ℂ) (a : Fin N) :
    sdModelSchwingerMonomial z (unitLabel N a) = z a := by
  rw [sdModelSchwingerMonomial]
  refine (Finset.prod_eq_single a (fun i _ h => ?_) (by simp)).trans ?_
  · have hi : i.val < (unitLabel N a).length := by
      simpa only [unitLabel, List.length_map, List.length_range] using i.isLt
    have hne : i.val ≠ a.val := fun hia => h (Fin.ext hia)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [unitLabel, hne]
  · have hi : a.val < (unitLabel N a).length := by
      simpa only [unitLabel, List.length_map, List.length_range] using a.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [unitLabel]

/-- Evaluation of a sparse linear form at complex Schwinger coordinates. -/
theorem sdModel_eval_schwinger_linear {N : ℕ} (z : Fin N → ℂ) (d : ℂ)
    (w : ℕ → ℤ) :
    LinComb.eval (sdModelSchwingerMonomial z) d (linForm N w) =
      ∑ i : Fin N, (w i.val : ℂ) * z i := by
  rw [linForm, LinComb.eval_ofTerms, LinComb.eval_eq_sum, List.map_map, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hjN : j < N := by simpa only [List.length_ofFn] using hj'
    change Poly.eval d [w j] * sdModelSchwingerMonomial z (unitLabel N j) =
      (w j : ℂ) * z ⟨j, hjN⟩
    rw [monomial_unitLabel z ⟨j, hjN⟩]
    simp [Poly.eval_cons]

end QED.ChainProof.SetDModel
