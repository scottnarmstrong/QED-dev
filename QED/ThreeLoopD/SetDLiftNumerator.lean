/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDLiftData
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The merged set (d) numerator and its highest weighted component

Multiplication by the common parent denominator gives the polynomial with
propagator exponents `νP - n`. The top weighted component is found by retaining
order-five terms and replacing each propagator by its purely loop-quadratic
part, using the routing in `QED/ThreeLoopD/SetDCertFamily.lean`.
-/

public section

namespace QED.ThreeLoopD.SetDLift

open QED.Algebra.IBPCert
open SetDCert (lbl)
open SetDCertFull (sdTarget)

/-- The completed numerator in propagator variables, with coefficients in `ℤ[d]`. -/
@[expose] noncomputable def sdMergedNumerator : List ((Fin 9 → ℕ) × Poly) :=
  (sdTarget ++ sdScaleless).map fun t =>
    (fun i => (sdParent i - toVec lbl.nProp t.1 i).toNat, t.2)

private def liftOrder (α : Fin 9 → ℕ) : ℕ := (List.ofFn α).sum

private theorem sdMerged_order_check :
    (sdMergedNumerator.all fun t => decide (liftOrder t.1 ≤ 5)) = true := by
  decide +kernel

/-- Each propagator monomial has degree at most five before scalar-product substitution. -/
theorem sdMerged_order_le : ∀ t ∈ sdMergedNumerator, (∑ i, t.1 i) ≤ 5 := by
  intro t ht
  have h := of_decide_eq_true (List.all_eq_true.mp sdMerged_order_check t ht)
  simpa only [liftOrder, List.sum_ofFn] using h

/-- The order-five monomials after retaining the quadratic parts of the propagators.
The six slots are the quadratic parts of D₀,D₁,D₂,D₅,D₆,D₇. -/
@[expose] noncomputable def sdMergedTopTerms : LinComb :=
  (sdMergedNumerator.filter fun t => (List.ofFn t.1).sum == 5).map fun (a, c) =>
    ([↑(a 0 + a 3), ↑(a 1), ↑(a 2 + a 4), ↑(a 5 + a 8), ↑(a 6), ↑(a 7)], c)

/-- The order-ten symbol vanishes coefficient by coefficient over `ℤ[d]`. -/
theorem sdMerged_weightedTop_zero : LinComb.ofTerms sdMergedTopTerms = [] := by
  decide +kernel

/-- The vanishing of the highest homogeneous component survives any monomial evaluation. -/
theorem sdMerged_topHomogeneous_zero {K : Type*} [CommRing K]
    (d : K) (z : List ℤ → K) : LinComb.eval z d sdMergedTopTerms = 0 := by
  rw [← LinComb.eval_ofTerms z d, sdMerged_weightedTop_zero, LinComb.eval_nil]

section WeightedDegree

open Polynomial

variable {K : Type*} [CommRing K]

/-- A propagator under loop scaling. The six quadratic coefficients follow the
identifications used in `sdMergedTopTerms`. -/
@[expose] noncomputable def sdWeightedDen (q : Fin 6 → K) (l c : Fin 9 → K) (i : Fin 9) :
    K[X] :=
  C (q (![0, 1, 2, 0, 2, 3, 4, 5, 3] i)) * X ^ 2 + C (l i) * X + C (c i)

private theorem weightedDen_degree (q : Fin 6 → K) (l c : Fin 9 → K) (i : Fin 9) :
    (sdWeightedDen q l c i).natDegree ≤ 2 := by
  unfold sdWeightedDen
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · simp

private theorem weightedDen_coeff (q : Fin 6 → K) (l c : Fin 9 → K) (i : Fin 9) :
    (sdWeightedDen q l c i).coeff 2 = q (![0, 1, 2, 0, 2, 3, 4, 5, 3] i) := by
  simp [sdWeightedDen, coeff_C_mul, coeff_X_pow]

private theorem weightedProduct_degree (P : Fin 9 → K[X]) (hP : ∀ i, (P i).natDegree ≤ 2)
    (s : Finset (Fin 9)) (a : Fin 9 → ℕ) :
    (∏ i ∈ s, P i ^ a i).natDegree ≤ ∑ i ∈ s, a i * 2 :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
    natDegree_pow_le_of_le _ (hP i))

private theorem weightedProduct_coeff (P : Fin 9 → K[X]) (hP : ∀ i, (P i).natDegree ≤ 2)
    (s : Finset (Fin 9)) (a : Fin 9 → ℕ) :
    (∏ i ∈ s, P i ^ a i).coeff (∑ i ∈ s, a i * 2) =
      ∏ i ∈ s, (P i).coeff 2 ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
        coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ (hP i))
          (weightedProduct_degree P hP s a),
        coeff_pow_of_natDegree_le (hP i), ih]

private theorem weightedTop_eval (q : Fin 6 → K) (d : K)
    (L : List ((Fin 9 → ℕ) × Poly)) :
    LinComb.eval (fun e => ∏ i : Fin 6, q i ^ (e.getD i 0).toNat) d
        (L.map fun (a, c) =>
          ([↑(a 0 + a 3), ↑(a 1), ↑(a 2 + a 4), ↑(a 5 + a 8), ↑(a 6), ↑(a 7)], c)) =
      (L.map fun t => Poly.eval d t.2 * ∏ i : Fin 9,
        q (![0, 1, 2, 0, 2, 3, 4, 5, 3] i) ^ t.1 i).sum := by
  induction L with
  | nil => rfl
  | cons t L ih =>
      rcases t with ⟨a, c⟩
      simp only [List.map_cons, LinComb.eval_cons, List.sum_cons, ih]
      congr 2
      simp [Fin.prod_univ_succ]
      simp only [← Int.natCast_add, Int.toNat_natCast, pow_add]
      ring

/-- After loop scaling, the completed parent numerator has weighted degree at most nine. -/
theorem sdMerged_weightedDegree_le (d : K) (q : Fin 6 → K) (l c : Fin 9 → K) :
    ((sdMergedNumerator.map fun t => C (Poly.eval d t.2) *
      ∏ i, sdWeightedDen q l c i ^ t.1 i).sum).natDegree ≤ 9 := by
  let P := sdWeightedDen q l c
  let term (t : (Fin 9 → ℕ) × Poly) := C (Poly.eval d t.2) * ∏ i, P i ^ t.1 i
  have hb (t) (ht : t ∈ sdMergedNumerator) : (term t).natDegree ≤ 10 := by
    refine (natDegree_C_mul_le _ _).trans
      ((weightedProduct_degree P (weightedDen_degree q l c) Finset.univ t.1).trans ?_)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right 2 (sdMerged_order_le t ht)
  change (sdMergedNumerator.map term).sum.natDegree ≤ 9
  apply natDegree_le_pred (n := 10)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_list_sum_map]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    exact coeff_eq_zero_of_natDegree_lt ((hb t ht).trans_lt hn)
  · rw [coeff_list_sum_map]
    have hfilter := weightedTop_eval q d
      (sdMergedNumerator.filter fun t => (List.ofFn t.1).sum == 5)
    change LinComb.eval _ d sdMergedTopTerms = _ at hfilter
    rw [sdMerged_topHomogeneous_zero] at hfilter
    refine Eq.trans ?_ hfilter.symm
    generalize hL : sdMergedNumerator = L
    have hbound : ∀ t ∈ L, (∑ i, t.1 i) ≤ 5 := by
      rw [← hL]
      exact sdMerged_order_le
    clear hL hb hfilter
    induction L with
    | nil => rfl
    | cons t L ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        have htail : ∀ u ∈ L, (∑ i, u.1 i) ≤ 5 :=
          fun u hu => hbound u (List.mem_cons_of_mem _ hu)
        rw [ih htail]
        simp only [List.sum_ofFn, beq_iff_eq]
        split
        · rename_i h
          have he : (∑ i, t.1 i * 2) = 10 := by simp [← Finset.sum_mul, h]
          rw [List.map_cons, List.sum_cons]
          dsimp only [term]
          rw [coeff_C_mul, ← he,
            weightedProduct_coeff P (weightedDen_degree q l c) Finset.univ t.1]
          simp only [P, weightedDen_coeff]
        · rename_i h
          have ht : (∑ i, t.1 i) < 5 :=
            lt_of_le_of_ne (hbound t List.mem_cons_self) h
          have hp : (∏ i, P i ^ t.1 i).natDegree < 10 := by
            refine (weightedProduct_degree P (weightedDen_degree q l c) Finset.univ t.1).trans_lt ?_
            rw [← Finset.sum_mul]
            omega
          simp [term, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hp]

end WeightedDegree

end QED.ThreeLoopD.SetDLift
