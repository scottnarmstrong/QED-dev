/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Set (e), master I₄: integer packing of polynomial coefficients

A difference of two polynomials with natural coefficients is stored by its
values at a large base and at one.  The value at one bounds every coefficient,
so equality at the base decides equality of the two polynomials.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- The packing base. -/
def i4KronBase : ℕ := 2 ^ 256

/-- A packed difference of polynomials over a power of a fixed denominator. -/
structure I4Kron where
  pos : ℕ
  neg : ℕ
  mass : ℕ
  deg : ℕ

/-- The packed number represents the real number `r` at the point `y`. -/
def I4Kron.Rep (E : ℕ[X]) (y : ℝ) (c : I4Kron) (r : ℝ) : Prop :=
  ∃ P N : ℕ[X], P.eval i4KronBase = c.pos ∧ N.eval i4KronBase = c.neg ∧
    P.eval 1 + N.eval 1 = c.mass ∧ r = (aeval y P - aeval y N) / aeval y E ^ c.deg

namespace I4Kron

variable {E : ℕ[X]} {y : ℝ}

/-- Product of two packed numbers. -/
def mul (a b : I4Kron) : I4Kron :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos, a.mass * b.mass, a.deg + b.deg⟩

/-- Negation of a packed number. -/
def neg' (a : I4Kron) : I4Kron := ⟨a.neg, a.pos, a.mass, a.deg⟩

/-- Multiply numerator and denominator by a power of the fixed denominator. -/
def lift (e m : ℕ) (a : I4Kron) (k : ℕ) : I4Kron :=
  ⟨a.pos * e ^ k, a.neg * e ^ k, a.mass * m ^ k, a.deg + k⟩

/-- Sum of packed numbers with the same denominator. -/
def addSame (a b : I4Kron) : I4Kron :=
  ⟨a.pos + b.pos, a.neg + b.neg, a.mass + b.mass, a.deg⟩

/-- Sum of packed numbers; `e` and `m` are the packed denominator and its value at one. -/
def add (e m : ℕ) (a b : I4Kron) : I4Kron :=
  bif Nat.beq a.deg b.deg then a.addSame b
  else bif Nat.ble a.deg b.deg then (a.lift e m (b.deg - a.deg)).addSame b
  else a.addSame (b.lift e m (a.deg - b.deg))

/-- Test that a packed number is zero. -/
def isZero (a : I4Kron) : Bool := Nat.beq a.pos a.neg && Nat.blt a.mass i4KronBase

theorem Rep.mul {a b : I4Kron} {r s : ℝ} (ha : a.Rep E y r) (hb : b.Rep E y s) :
    (a.mul b).Rep E y (r * s) := by
  obtain ⟨P, N, h₁, h₂, h₃, rfl⟩ := ha
  obtain ⟨Q, M, k₁, k₂, k₃, rfl⟩ := hb
  refine ⟨P * Q + N * M, P * M + N * Q, ?_, ?_, ?_, ?_⟩
  · simp [I4Kron.mul, h₁, h₂, k₁, k₂]
  · simp [I4Kron.mul, h₁, h₂, k₁, k₂]
  · simp only [I4Kron.mul, eval_add, eval_mul, ← h₃, ← k₃]
    ring
  · simp only [I4Kron.mul, map_add, map_mul, pow_add]
    rw [div_mul_div_comm]
    congr 1
    ring

theorem Rep.neg {a : I4Kron} {r : ℝ} (ha : a.Rep E y r) : a.neg'.Rep E y (-r) := by
  obtain ⟨P, N, h₁, h₂, h₃, rfl⟩ := ha
  exact ⟨N, P, h₂, h₁, (add_comm _ _).trans h₃, by simp only [neg']; ring⟩

theorem Rep.addSame {a b : I4Kron} {r s : ℝ} (ha : a.Rep E y r) (hb : b.Rep E y s)
    (h : a.deg = b.deg) : (a.addSame b).Rep E y (r + s) := by
  obtain ⟨P, N, h₁, h₂, h₃, rfl⟩ := ha
  obtain ⟨Q, M, k₁, k₂, k₃, rfl⟩ := hb
  refine ⟨P + Q, N + M, ?_, ?_, ?_, ?_⟩
  · simp [I4Kron.addSame, h₁, k₁]
  · simp [I4Kron.addSame, h₂, k₂]
  · simp only [I4Kron.addSame, eval_add, ← h₃, ← k₃]
    ring
  · simp only [I4Kron.addSame, map_add, ← h]
    rw [← add_div]
    congr 1
    ring

theorem Rep.lift {a : I4Kron} {r : ℝ} (ha : a.Rep E y r) (hE : aeval y E ≠ 0) {e m : ℕ}
    (he : E.eval i4KronBase = e) (hm : E.eval 1 = m) (k : ℕ) :
    (a.lift e m k).Rep E y r := by
  obtain ⟨P, N, h₁, h₂, h₃, rfl⟩ := ha
  refine ⟨P * E ^ k, N * E ^ k, ?_, ?_, ?_, ?_⟩
  · simp [I4Kron.lift, h₁, he]
  · simp [I4Kron.lift, h₂, he]
  · simp only [I4Kron.lift, eval_mul, eval_pow, ← h₃, hm, add_mul]
  · simp only [I4Kron.lift, map_mul, map_pow, pow_add, ← sub_mul]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hE)]

theorem Rep.add {a b : I4Kron} {r s : ℝ} (ha : a.Rep E y r) (hb : b.Rep E y s)
    (hE : aeval y E ≠ 0) {e m : ℕ} (he : E.eval i4KronBase = e) (hm : E.eval 1 = m) :
    (a.add e m b).Rep E y (r + s) := by
  unfold I4Kron.add
  cases h : Nat.beq a.deg b.deg with
  | true => exact ha.addSame hb (Nat.eq_of_beq_eq_true h)
  | false =>
    cases k : Nat.ble a.deg b.deg with
    | true => exact (ha.lift hE he hm _).addSame hb (Nat.add_sub_cancel' (Nat.le_of_ble_eq_true k))
    | false =>
      refine ha.addSame (hb.lift hE he hm _) (Nat.add_sub_cancel' ?_).symm
      by_contra hn
      exact Bool.noConfusion (k.symm.trans (Nat.ble_eq_true_of_le (not_le.mp hn).le))

private theorem eq_of_eval_base (W : ℕ) (hW : 0 < W) (n : ℕ) :
    ∀ P Q : ℕ[X], P.natDegree ≤ n → P.eval 1 < W → Q.eval 1 < W → P.eval W = Q.eval W →
      P = Q := by
  have key (P : ℕ[X]) : P.eval W = P.divX.eval W * W + P.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add P]
    simp
  have one (P : ℕ[X]) : P.eval 1 = P.divX.eval 1 + P.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add P]
    simp
  have split (P Q : ℕ[X]) (hP : P.eval 1 < W) (hQ : Q.eval 1 < W) (h : P.eval W = Q.eval W) :
      P.coeff 0 = Q.coeff 0 ∧ P.divX.eval W = Q.divX.eval W := by
    rw [key P, key Q] at h
    have h₁ : P.coeff 0 < W := by have := one P; omega
    have h₂ : Q.coeff 0 < W := by have := one Q; omega
    have h₃ : P.coeff 0 = Q.coeff 0 := by
      have := congrArg (· % W) h
      simpa [Nat.mul_add_mod', Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using this
    exact ⟨h₃, Nat.eq_of_mul_eq_mul_right hW (by omega)⟩
  have zero : ∀ m : ℕ, ∀ Q : ℕ[X], Q.natDegree ≤ m → Q.eval 1 < W → Q.eval W = 0 → Q = 0 := by
    intro m
    induction m with
    | zero =>
      intro Q hd h₁ h
      rw [eq_C_of_natDegree_le_zero hd] at h ⊢
      simpa using h
    | succ m ih =>
      intro Q hd h₁ h
      obtain ⟨h₂, h₃⟩ := split Q 0 h₁ (by simpa using hW) (by simpa using h)
      have h₄ := ih Q.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
        (by have := one Q; omega) (by simpa using h₃)
      rw [← divX_mul_X_add Q, h₄, h₂]
      simp
  induction n with
  | zero =>
    intro P Q hd hP hQ h
    obtain ⟨h₂, h₃⟩ := split P Q hP hQ h
    have h₄ : P.divX = 0 := by
      rw [eq_C_of_natDegree_le_zero hd, divX_C]
    have h₅ := zero _ Q.divX le_rfl (by have := one Q; omega)
      (by rw [← h₃, h₄, eval_zero])
    rw [← divX_mul_X_add P, ← divX_mul_X_add Q, h₄, h₅, h₂]
  | succ n ih =>
    intro P Q hd hP hQ h
    obtain ⟨h₂, h₃⟩ := split P Q hP hQ h
    have h₄ := ih P.divX Q.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (by have := one P; omega) (by have := one Q; omega) h₃
    rw [← divX_mul_X_add P, ← divX_mul_X_add Q, h₄, h₂]

theorem Rep.eq_zero {a : I4Kron} {r : ℝ} (ha : a.Rep E y r) (h : a.isZero = true) : r = 0 := by
  obtain ⟨P, N, h₁, h₂, h₃, rfl⟩ := ha
  obtain ⟨hp, hm⟩ := (Bool.and_eq_true _ _).mp h
  have hm' : a.mass < i4KronBase := Nat.le_of_ble_eq_true hm
  have hW : 0 < i4KronBase := (Nat.zero_le _).trans_lt hm'
  have : P = N := eq_of_eval_base _ hW _ P N le_rfl (by omega) (by omega)
    (h₁.trans ((Nat.eq_of_beq_eq_true hp).trans h₂.symm))
  rw [this, sub_self, zero_div]

end I4Kron

end QED.ThreeLoopE

end
