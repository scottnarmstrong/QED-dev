/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableBare
public import QED.FourLoop.SetFour.TraceMassSum
public import QED.FourLoop.SetFour.TraceRead

/-!
# The list of the traces without inner photon at a real dimension and every mass

* `atReal d M`: the value of a polynomial at the real dimension `d` and the loop mass `M`, in the
  variables `X_a = 2 x_a` of the lines;
* `atReal_massSum`: the value of `massSum` is the sum over the words in `IsOne`;
* `atReal_readPoly`: the value of the polynomial of a list is the sum over the labels in `IsOne`;
* `isOne_of_poly`: **an equality of polynomials with integer coefficients gives `IsOne`** for every
  real dimension.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table

namespace QED.FourLoop.TraceModel

/-- The place of the digit of a variable: `15` for the mass. -/
def onePl (t : Option (Fin 14)) : ℕ := t.elim 15 Fin.val

/-- The largest exponents of the variables, plus `6` for the fourteen variables. -/
def oneC (t : Option (Fin 14)) : ℕ :=
  t.elim 15 ![7, 7, 7, 6, 7, 7, 8, 8, 6, 8, 8, 6, 6, 6]

/-- The bounds that a label has to satisfy. -/
def OneRead (κ : ℕ) : Prop := ∀ j : Fin 14, dgt κ j ≤ oneC (some j)

section Real

variable (d M : ℝ)

/-- The value at the dimension `d` and the loop mass `M`, in the variables `X_a = 2 x_a`. -/
noncomputable def atReal : PolyM →+* MvPolynomial (Fin 14) ℝ :=
  eval₂Hom (Int.castRingHom _) fun i => i.elim (C d) fun t => t.elim (C M) fun j =>
    if j.val < 11 then C (1 / 2) * X j else X j

theorem atReal_none : atReal d M (X none) = C d := eval₂Hom_X' ..

theorem atReal_mass : atReal d M massM = C M := eval₂Hom_X' ..

theorem atReal_some (j : Fin 14) : atReal d M (X (some (some j))) =
    if j.val < 11 then C (1 / 2) * X j else X j := eval₂Hom_X' ..

theorem two_half (j : Fin 14) : (2 : MvPolynomial (Fin 14) ℝ) * (C (1 / 2) * X j) = X j := by
  rw [← mul_assoc, show (2 : MvPolynomial (Fin 14) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
  norm_num

theorem atReal_gramM (a b : Fin 5) : atReal d M (gramM a b) = gramOf 0 M X a b := by
  rw [map_gramM (atReal d M) M (atReal_mass d M)]
  congr 1
  funext j
  rw [atReal_some]
  split_ifs
  · exact two_half j
  · rfl

/-- Twice the image of the variable of a line. -/
theorem atReal_line (i : Fin 3) : 2 * atReal d M (X (some (some (lineVar 0 (orderOne i))))) =
    X (lineVar 0 (orderOne i)) := by
  have h : ∀ i, (lineVar 0 (orderOne i)).val < 11 := by decide
  rw [atReal_some, ite_eq_left (h i), two_half]

/-- **The sum over the words** at the dimension `d` and the mass `M`. -/
theorem atReal_massSum : atReal d M (2 ^ 4 * massSum) =
    ∑ w : Fin 27, ∑ p ∈ onePlaces, (p.sign : MvPolynomial (Fin 14) ℝ) *
      powerOne (fun i => X (Fin.ofNat 14 (lineNo 0 (Fin.ofNat 5 (i - 1))))) (loopWord w p) *
      numer 0 w (C d) (C M) (gramOf 0 M X) (loopWord w p) := by
  rw [massSum, map_mul, map_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_mul, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h1 := map_numer (atReal d M) 0 w (X none) massM gramM (loopWord w p)
  simp only [atReal_none, atReal_mass, atReal_gramM] at h1
  have h2 : atReal d M (2 ^ 4 * powerOne lineM (loopWord w p)) =
      powerOne (fun i => X (Fin.ofNat 14 (lineNo 0 (Fin.ofNat 5 (i - 1))))) (loopWord w p) := by
    rw [← powerOne_two_mul w hp, powerOne_eq, powerOne_eq, map_prod]
    refine prod_congr rfl fun i _ => ?_
    have h3 : ∀ i, lineVar 0 (orderOne i) =
        Fin.ofNat 14 (lineNo 0 (Fin.ofNat 5 (orderOne i + 1 - 1))) := by decide
    rw [map_pow, lineM_order, map_mul, map_ofNat, atReal_line, h3]
  rw [← h1, ← h2, numer]
  simp only [map_mul, map_pow, map_ofNat, map_intCast]
  rw [show (dotOf gramM : Mom → Mom → PolyM) = dotMom gramM from rfl]
  ring

/-! ### The list -/

/-- The power of `1 / 2` for the variable `j`. -/
noncomputable def halfPow (κ : ℕ) (j : Fin 14) : ℝ :=
  if j.val < 11 then (1 / 2) ^ (oneC (some j) - dgt κ j) else 1

theorem prod_halfPow {κ : ℕ} (h : OneRead κ) :
    2 ^ (79 - lineSum κ) * ∏ j : Fin 14, halfPow κ j = 1 := by
  have h1 : ∏ j : Fin 14, halfPow κ j = (1 / 2) ^ (79 - lineSum κ) := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    have h10 := h 10
    simp only [oneC, Option.elim_some] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [halfPow, Fin.prod_univ_succ, oneC, lineSum, sum_range_succ, sum_range_zero,
      Option.elim_some]
    simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
    simp only [← pow_add, ← mul_inv]
    congr 2
    omega
  rw [h1, ← mul_pow]
  norm_num

theorem atReal_monomial {κ : ℕ} (c : ℤ) : atReal d M (monomial (readExp onePl oneC κ) c) =
    C (c : ℝ) * (C M ^ (15 - dgt κ 15) * (C (∏ j, halfPow κ j) *
      ∏ j : Fin 14, X j ^ (oneC (some j) - dgt κ j))) := by
  rw [atReal, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    Fintype.prod_option, Fintype.prod_option]
  simp only [readExp, Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim_none,
    Option.elim_some, pow_zero, one_mul]
  refine congrArg₂ (· * ·) (by simp) (congrArg₂ (· * ·) rfl ?_)
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [halfPow]
  split_ifs
  · rw [mul_pow, map_pow]
    rfl
  · rw [map_one, one_mul]
    rfl

/-- **One label** at the dimension `d` and the mass `M`, with one factor for each of the lines. -/
theorem atReal_readTerm {κ : ℕ} (h : OneRead κ) (P : Polynomial ℤ) :
    atReal d M (readTerm onePl 79 oneC κ P) * ∏ i, X (lineVar 0 (orderOne i)) =
      C (P.aeval d * M ^ (15 - dgt κ 15)) * mono topOne κ := by
  have h1 : atReal d M (P.aeval (X none)) = C (P.aeval d) := by
    have h2 : atReal d M (P.aeval (X none)) = P.aeval (atReal d M (X none)) := by
      have := Polynomial.aeval_algHom_apply (atReal d M).toIntAlgHom (X none) P
      exact this.symm
    rw [h2, atReal_none]
    have h3 := Polynomial.aeval_algHom_apply
      ((C : ℝ →+* MvPolynomial (Fin 14) ℝ).toIntAlgHom) d P
    exact h3
  have h4 : (∏ j : Fin 14, X j ^ (oneC (some j) - dgt κ j)) * ∏ i, X (lineVar 0 (orderOne i)) =
      mono topOne κ := by
    have h5 : ∏ i, (X (lineVar 0 (orderOne i)) : MvPolynomial (Fin 14) ℝ) =
        ∏ j : Fin 14, X j ^ threeLoop j := by
      simp only [threeLoop, ← prod_pow_eq_pow_sum]
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      simp only [pow_ite, pow_one, pow_zero, prod_ite_eq, mem_univ, ite_true]
    rw [h5, ← prod_mul_distrib, mono]
    refine prod_congr rfl fun j _ => ?_
    have h6 : ∀ j, oneC (some j) + threeLoop j = topOne j + 6 := by decide
    have h7 := h j
    have h8 := h6 j
    rw [← pow_add]
    congr 1
    omega
  rw [readTerm, map_mul, h1, atReal_monomial, ← h4]
  have h9 := congrArg (C : ℝ → MvPolynomial (Fin 14) ℝ) (prod_halfPow h)
  simp only [map_mul, map_pow, map_one] at h9 ⊢
  push_cast
  simp only [map_pow]
  linear_combination (C (P.aeval d) * C M ^ (15 - dgt κ 15) *
    (∏ j : Fin 14, X j ^ (oneC (some j) - dgt κ j)) * ∏ i, X (lineVar 0 (orderOne i))) * h9

end Real

/-- **An equality of polynomials with integer coefficients gives the list for every real
dimension and every mass.** -/
theorem isOne_of_poly {L : ℕ →₀ Polynomial ℤ} (hL : ∀ κ ∈ L.support, OneRead κ)
    (h : readPoly onePl 79 oneC L * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) =
      2 ^ 4 * massSum) (d : ℝ) : IsOne d L := by
  intro M
  rw [← atReal_massSum d M, ← h, map_mul, map_prod, readPoly, Finsupp.sum, map_sum, Finsupp.sum,
    sum_mul]
  refine sum_congr rfl fun κ hκ => ?_
  rw [← atReal_readTerm d M (hL κ hκ)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [map_mul, map_ofNat, atReal_line]

end QED.FourLoop.TraceModel

end
