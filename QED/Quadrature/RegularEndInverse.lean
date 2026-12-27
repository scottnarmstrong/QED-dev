/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.RegularEndTest

/-!
# A test of the left inverse with a table of the equations

`testInv` evaluates every integer equation once for each row of the left inverse. Here the matrix
of the equations is stored: each entry is evaluated once. The product of the two integer matrices
is tested with the rows of the table as packed polynomials, so that a row of the product takes one
scalar product. `inverse_of_table` gives `testInv` for all rows.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual

/-- The converse of `all_sound`. -/
theorem all_of {f : ℕ → Bool} {lo n : ℕ} (h : ∀ i < n, f (lo + i) = true) :
    all f lo n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f (lo + n) && all f lo n) = true
    rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (hi.trans (Nat.lt_succ_self n))]
    rfl

noncomputable section

/-- An integer as a constant polynomial. -/
def ofConst (z : ℤ) : Num := Int.rec (fun m => ⟨m, 0, m⟩) (fun m => ⟨0, Nat.succ m, Nat.succ m⟩) z

theorem is_const (w : ℕ) (z : ℤ) : Is w (ofConst z) (C z) := by
  have h (z : ℤ) (m : ℕ) (hm : z.natAbs = m) : Bd (C z) m := by
    have := (Bd.monomial z 0).mono (n := m) (by omega)
    simpa using this
  rcases z with m | m
  · exact ⟨by simp [ofConst], h _ _ rfl⟩
  · exact ⟨by simp [ofConst, Int.negSucc_eq], h _ _ rfl⟩

namespace Data

variable (d : Data) (c : LeadData) (e w : ℕ) (E : List Code)

/-- The row `t` of the table, with entries of width `e`, is the integer equation number `t`. -/
def testTable (t : ℕ) : Bool :=
  and (Nat.beq (nth nil E t).len d.n) (all (fun j => Int.beq' (d.eqz c (eqn c t) j)
    (Int.subNatNat (digit e (nth nil E t).code j) (half e))) 0 d.n)

/-- The row `i` of the product of the left inverse and the table. -/
def testProduct (i : ℕ) : Bool :=
  and (Nat.ble (nth [] c.K i).length d.n) (entry w 0 0 0
    (add (dot ofConst (ofCode e w) (nth [] c.K i) E) (neg (ofMono w ⟨i, c.den, 0⟩))))

variable {d c e w E}

theorem product_eq (hw : 0 < w) (h : ∀ t < d.n, d.testTable c e E t = true) {i : ℕ}
    (h' : d.testProduct c e w E i = true) {j : ℕ} (hj : j < d.n) :
    ∑ t ∈ range d.n, kz c i t * d.eqz c (eqn c t) j = if i = j then (c.den : ℤ) else 0 := by
  rw [testProduct, Bool.and_eq_true] at h'
  have h₁ := (is_dot (w := w) (f := ofConst) (g := ofCode e w) (z := (0 : ℤ)) (z' := nil) rfl
    (code_nil _ _) d.n (nth [] c.K i) E (fun t => C (kz c i t))
    (fun t => poly e (nth nil E t)) (Nat.le_of_ble_eq_true h'.1) (fun t _ => is_const w _)
    (fun t _ => is_code hw e _)).add (is_mono (w := w) ⟨i, c.den, 0⟩).neg
  have h₂ := ((entry_sound h₁ h'.2) j).2 (Or.inr (by simp))
  rw [coeff_add, finsetSum_coeff, coeff_neg, coeff_C_mul_X_pow, add_neg_eq_zero] at h₂
  have h₃ : (Mono.mk i c.den 0).c = c.den := by simp [Mono.c]
  rw [h₃] at h₂
  simp only [eq_comm (a := i)]
  rw [← h₂]
  refine sum_congr rfl fun t ht => ?_
  have h₄ := h t (mem_range.mp ht)
  rw [testTable, Bool.and_eq_true] at h₄
  rw [coeff_C_mul, coeff_poly, ite_eq_left (by rw [Nat.eq_of_beq_eq_true h₄.1]; exact hj),
    beq_eq (all_get h₄.2 hj), Int.subNatNat_eq_coe]
  rfl

/-- **The left inverse from the table of the equations.** -/
theorem inverse_of_table (hw : 0 < w) (h : ∀ t < d.n, d.testTable c e E t = true)
    (h' : ∀ i < d.n, d.testProduct c e w E i = true) : ∀ i < d.n, d.testInv c i = true := by
  intro i hi
  refine all_of fun j hj => ?_
  rw [Nat.zero_add]
  have h₂ (t : ℕ) : (Int.rec (fun m => Nat.rec 0 (fun m _ =>
      Int.mul (Int.ofNat (Nat.succ m)) (d.eqz c (eqn c t) j)) m)
    (fun m => Int.mul (Int.negSucc m) (d.eqz c (eqn c t) j)) (kz c i t) : ℤ) =
      kz c i t * d.eqz c (eqn c t) j := by
    rcases kz c i t with (_ | m) | m
    · exact (zero_mul _).symm
    · rfl
    · rfl
  simp only [h₂, intSum_eq, product_eq hw h (h' i hi) hj]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [beq_false hij, ite_eq_right hij]; rfl

end Data
end
end QED.Quadrature.RegularEnd.Check
end
