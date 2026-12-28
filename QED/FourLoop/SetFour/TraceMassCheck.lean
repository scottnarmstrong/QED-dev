/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceLists
public import QED.FourLoop.SetFour.TraceMassPack

/-!
# From the check of the run without inner photon to the list of labels

The entries of the lists are labels with lists of integers, as the program stores them.

* `oneFits_of_digits`: the conditions that the program checks give the conditions `OneFits`;
* `isOne_of_run`: **the comparison of the program gives the list for every real dimension and every
  mass**. Both sides of the comparison contain a power of `3`, which is a unit.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Table

namespace QED.FourLoop.TraceModel

/-- The coefficients of the polynomial of a list. -/
theorem coeff_poly (c : List ℤ) (j : ℕ) : (poly c).coeff j = c.getD j 0 := by
  have h : c = (List.range c.length).map fun i => c.getD i 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have h2 : poly c = ∑ i ∈ range c.length, Polynomial.monomial i (c.getD i 0) := by
    conv_lhs => rw [h]
    exact poly_range _ _
  rw [h2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h3
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h3)]
    rfl

/-- **The conditions that the program checks** give the conditions on the entries. The digits of
`165389795328` are the smallest ones of a label, those of `17322647943751624567` the largest. -/
theorem oneFits_of_digits {L : List (ℕ × List ℤ)} {b : ℕ} (hb : b ≤ 2 ^ 49)
    (h1 : ∀ e ∈ L, e.2.length ≤ 3 + 1 ∧
      (∀ a < 16, 165389795328 / 16 ^ a % 16 ≤ e.1 / 16 ^ a % 16 ∧
        e.1 / 16 ^ a % 16 ≤ 17322647943751624567 / 16 ^ a % 16) ∧
          ∑ a ∈ range 11, e.1 / 16 ^ a % 16 ≤ 79)
    (h2 : ∀ j, (L.map fun e => |e.2.getD j 0| *
      2 ^ (79 - ∑ a ∈ range 11, e.1 / 16 ^ a % 16)).sum < (b : ℤ)) :
    OneFits (L.map fun e => (e.1, poly e.2)) where
  digit := by
    intro e he j
    obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    have h3 : ∀ j : Fin 14, 17322647943751624567 / 16 ^ j.val % 16 = oneC (some j) := by decide
    exact (((h1 e h0).2.1 j (by omega)).2).trans_eq (h3 j)
  six := by
    intro e he
    obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    exact ((h1 e h0).2.1 6 (by norm_num)).1
  nine := by
    intro e he
    obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    exact ((h1 e h0).2.1 9 (by norm_num)).1
  degree := by
    intro e he
    obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    refine Nat.lt_succ_iff.2 (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    have h3 := (h1 e h0).1
    rw [coeff_poly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  size := by
    intro j
    refine le_trans (le_of_eq ?_) ((h2 j).le.trans (by exact_mod_cast hb))
    rw [List.map_map]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply, coeff_poly]
    rfl

/-- The sum of the labels of the entries. -/
noncomputable def oneEntries (L : List (ℕ × List ℤ)) : ℕ →₀ Polynomial ℤ :=
  (L.map fun e => Finsupp.single e.1 (poly e.2)).sum

/-- **The comparison of the program gives the list for every real dimension and every mass.** The
two sides of the comparison contain the same power of `3`. -/
theorem isOne_of_run {N : ℕ} (hN : 9800 < N) (ho : Odd N) {T : PolyM}
    (hT : T * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum)
    {L : List (ℕ × List ℤ)} (hL : OneFits (L.map fun e => (e.1, poly e.2))) {u e : ℕ}
    (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e)
    (h : AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) *
        packHom (2 ^ N - 1) oneKey oneWidth T =
      (L.map fun e => AddMonoidAlgebra.single (oneReader.key e.1)
        ((u : ZMod (2 ^ N - 1)) * 2 ^ oneReader.pos e.1 *
          (((poly e.2).eval ((2 ^ 50 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    IsOne d (oneEntries L) := by
  have h1 := isOne_of_packHom hN ho hT hL (d := d) ?_
  · have h2 : oneList (L.map fun e => (e.1, poly e.2)) = oneEntries L := by
      rw [oneList, oneEntries, List.map_map]
      rfl
    rwa [h2] at h1
  obtain ⟨v, hv⟩ := isUnit_three ho e
  have h3 : AddMonoidAlgebra.single (0 : ℕ) ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) *
      AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, hu, ← hv, Units.inv_mul]
    rfl
  have h4 := congrArg (AddMonoidAlgebra.single (0 : ℕ)
    ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) * ·) h
  simp only [← mul_assoc, h3, one_mul] at h4
  rw [h4, ← List.sum_map_mul_left, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, hu, ← hv, mul_assoc,
    ← mul_assoc, Units.inv_mul, one_mul]
  push_cast
  rfl

end QED.FourLoop.TraceModel

end
