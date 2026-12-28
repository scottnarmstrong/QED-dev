/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceLists
public import QED.FourLoop.SetFour.TracePackEq

/-!
# The bounds for the polynomial of a list of labels

* `coeff_readTerm`, `coeff_readPoly`: the coefficients of the polynomial of a list;
* `readPoly_exp`: its exponents are those of a label of the list, and the powers of the dimension
  are bounded by the lengths of the coefficients;
* `abs_coeff_readPoly_le`: its coefficients are at most the sum over the list for one power of the
  dimension.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.TraceModel

private theorem coeff_poly (c : List ℤ) (j : ℕ) : (poly c).coeff j = c.getD j 0 := by
  have h : ∀ (c : List ℤ) (n : ℕ),
      (((c.zipIdx n).map fun a => Polynomial.monomial a.2 a.1).sum : Polynomial ℤ).coeff j =
        if n ≤ j then c.getD (j - n) 0 else 0 := by
    intro c
    induction c with
    | nil => intro n; simp
    | cons a c ih =>
      intro n
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, Polynomial.coeff_add, ih,
        Polynomial.coeff_monomial]
      rcases lt_trichotomy n j with h | rfl | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        rw [ite_eq_right h.ne, ite_eq_left (by omega), ite_eq_left h.le, zero_add,
          show n + k + 1 - n = k + 1 by omega, show n + k + 1 - (n + 1) = k by omega,
          List.getD_cons_succ]
      · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_self, add_zero,
          List.getD_cons_zero]
      · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have h1 := h c 0
  rwa [ite_eq_left (Nat.zero_le j), Nat.sub_zero] at h1

variable {τ : Type*} [Fintype τ] {pl : τ → ℕ} {A : ℕ} {C : τ → ℕ}

open Classical in
/-- The coefficients of the polynomial of one label. -/
theorem coeff_readTerm (κ : ℕ) (P : Polynomial ℤ) (m : Option τ →₀ ℕ) :
    (readTerm pl A C κ P).coeff m = if ∀ t, m (some t) = C t - dgt κ (pl t) then
      P.coeff (m none) * 2 ^ (A - lineSum κ) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [readTerm_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs
    · ring
    · rfl
  | monomial n c =>
    have h1 : readTerm pl A C κ (Polynomial.monomial n c) =
        monomial (Finsupp.single none n + readExp pl C κ) (c * 2 ^ (A - lineSum κ)) := by
      rw [readTerm, Polynomial.aeval_monomial, X_pow_eq_monomial, algebraMap_eq, C_mul_monomial,
        mul_one, monomial_mul_monomial]
    have h2 : Finsupp.single none n + readExp pl C κ = m ↔
        (∀ t, m (some t) = C t - dgt κ (pl t)) ∧ n = m none := by
      constructor
      · rintro rfl
        exact ⟨fun t => by simp [readExp], by simp [readExp]⟩
      · rintro ⟨h3, h4⟩
        ext (_ | t)
        · simp [readExp, h4]
        · simp [readExp, h3]
    rw [h1, coeff_monomial, Polynomial.coeff_monomial]
    simp only [h2]
    by_cases h3 : ∀ t, m (some t) = C t - dgt κ (pl t) <;> by_cases h4 : n = m none
    · rw [ite_eq_left ⟨h3, h4⟩, ite_eq_left h3, ite_eq_left h4]
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_left h3, ite_eq_right h4, zero_mul]
    · rw [ite_eq_right fun h => h3 h.1, ite_eq_right h3]
    · rw [ite_eq_right fun h => h3 h.1, ite_eq_right h3]

/-- The polynomial of a list as a sum over the list. -/
theorem readPoly_sum (l : List (ℕ × List ℤ)) :
    readPoly pl A C (l.map fun e => Finsupp.single e.1 (poly e.2)).sum =
      (l.map fun e => readTerm pl A C e.1 (poly e.2)).sum := by
  change readHom pl A C _ = _
  rw [map_list_sum, List.map_map]
  exact congrArg _ (List.map_congr_left fun e _ => readPoly_single A C e.1 _)

theorem coeff_readPoly (l : List (ℕ × List ℤ)) (m : Option τ →₀ ℕ) :
    (readPoly pl A C (l.map fun e => Finsupp.single e.1 (poly e.2)).sum).coeff m =
      (l.map fun e => (readTerm pl A C e.1 (poly e.2)).coeff m).sum := by
  rw [readPoly_sum]
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      List.map_cons, List.sum_cons]

/-- **The exponents of the polynomial of a list.** -/
theorem readPoly_exp {l : List (ℕ × List ℤ)} {n : ℕ} (hn : ∀ e ∈ l, e.2.length ≤ n)
    {m : Option τ →₀ ℕ}
    (hm : (readPoly pl A C (l.map fun e => Finsupp.single e.1 (poly e.2)).sum).coeff m ≠ 0) :
    (∃ e ∈ l, ∀ t, m (some t) = C t - dgt e.1 (pl t)) ∧ m none < n := by
  classical
  rw [coeff_readPoly] at hm
  obtain ⟨e, he, h1⟩ : ∃ e ∈ l, (readTerm pl A C e.1 (poly e.2)).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (List.sum_eq_zero fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h e he)
  rw [coeff_readTerm] at h1
  split_ifs at h1 with h2
  · refine ⟨⟨e, he, h2⟩, lt_of_lt_of_le ?_ (hn e he)⟩
    by_contra h3
    rw [coeff_poly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h3),
      Option.getD_none, zero_mul] at h1
    exact h1 rfl
  · exact absurd rfl h1

/-- **The coefficients of the polynomial of a list.** -/
theorem abs_coeff_readPoly_le (l : List (ℕ × List ℤ)) (m : Option τ →₀ ℕ) :
    |(readPoly pl A C (l.map fun e => Finsupp.single e.1 (poly e.2)).sum).coeff m| ≤
      (l.map fun e => |e.2.getD (m none) 0| * 2 ^ (A - lineSum e.1)).sum := by
  classical
  rw [coeff_readPoly]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [coeff_readTerm]
    split_ifs
    · rw [coeff_poly, abs_mul, abs_of_pos (a := (2 : ℤ) ^ _) (by positivity)]
    · rw [abs_zero]
      positivity

end QED.FourLoop.TraceModel

end
