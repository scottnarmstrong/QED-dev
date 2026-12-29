/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeQuadraticForms

/-!
# Change Inverse

Recovery of the inverse matrix identities from the packed inverse check.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The recursive inverse test with an explicit list of expected positions. -/
private noncomputable def invCheck (y : List ℕ) (x : List ℕ) (es : List ℕ) : Bool :=
  List.rec (fun _ => true) (fun r _ ih es =>
    List.rec false (fun e es' _ =>
      andB (Nat.beq (Nat.land (dotN (digX r) y) lineMask) (Nat.pow 2 e)) (ih es')) es) x es

private theorem invCheck_spec (y : List ℕ) (x es : List ℕ)
    (h : invCheck y x es = true) (i : ℕ) (hi : i < x.length) :
    Nat.land (dotN (digX (x.getD i 0)) y) lineMask = 2 ^ es.getD i 0 := by
  induction x generalizing es i with
  | nil => simp at hi
  | cons r x ih =>
    cases es with
    | nil => cases h
    | cons e es =>
      change andB (Nat.beq (Nat.land (dotN (digX r) y) lineMask) (Nat.pow 2 e))
        (invCheck y x es) = true at h
      obtain ⟨h₁, h₂⟩ := (andB_true ..).1 h
      cases i with
      | zero => exact Nat.eq_of_beq_eq_true h₁
      | succ i => simpa only [List.getD_cons_succ] using ih es h₂ i (by simpa using hi)

private theorem inv_test {x y : List ℕ} (hinv : invOk x y = true) {i : ℕ}
    (hi : i < x.length) (hi' : i < 5) :
    Nat.land (dotN (digX (x.getD i 0)) y) lineMask = 2 ^ (32 * eL i) := by
  have he : [0, 32, 128, 288, 352].getD i 0 = 32 * eL i := by
    exact (show ∀ j : Fin 5, [0, 32, 128, 288, 352].getD j 0 = 32 * eL j by decide) ⟨i, hi'⟩
  have h := invCheck_spec y x [0, 32, 128, 288, 352] hinv i hi
  rwa [he] at h

/-- If the entries of `u` are at most `B` in absolute value, then those of its image under a
matrix of the packed rows are at most `5 * (B * 128)`. -/
theorem pull_bound {x : List ℕ} (hx : x.length = 5) {u : List ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hu : ∀ i : Fin 5, |u.getD i 0| ≤ B) (j : Fin 5) :
    |pullX 4 (matX x) u j| ≤ 5 * (B * 128) := by
  rw [pullX, sumR_eq]
  exact bound_linComb hB hu (fun i => ent_bound (hx ▸ i.isLt) j.isLt)

private theorem lin_single (i : Fin 5) : lin (fun j => if i = j then 1 else 0) = LBase ^ eL i := by
  classical
  simp [lin, ite_mul]

/-- The absolute value of a difference is at most the sum of the absolute values. -/
theorem abs_sub_triangle (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Accepted matrices satisfy the signed inverse identity on each row. -/
theorem inv_spec {x y : List ℕ} (hx : rowsOk x = true) (hy : rowsOk y = true)
    (hinv : invOk x y = true) (i j : Fin 5) :
    pullX 4 (matX y) ((matX x).getD i []) j = if i = j then 1 else 0 := by
  have hl := (rows_spec hx).1
  have hly := (rows_spec hy).1
  have hi : i.val < x.length := by rw [hl]; exact i.isLt
  have hd := dot_mod hly (rows_spec hy).2.1 (digX_len (x.getD i 0))
    (f := (matX x).getD i []) (fun z => by
      change _ ≡ ent (matX x) i z [ZMOD _]
      rw [ent_matX hi z.isLt]
      exact digX_mod _ _)
  have hm := low_eq (dotN (digX (x.getD i 0)) y) 800
  have hmask : lineMask = 2 ^ 800 - 1 := by
    unfold lineMask
    generalize (800 : ℕ) = n
    rfl
  rw [← hmask] at hm
  rw [inv_test hinv hi i.isLt, cast_pow32, ← lin_single i] at hm
  have h := lin_inj (B := 81921) (by decide) (by decide)
    (f := fun z => pullX 4 (matX y) ((matX x).getD i []) z)
    (g := fun z => if i = z then 1 else 0) ?_ (hm.trans hd).symm
  · exact congrFun h j
  · intro z
    have hp := pull_bound hly (B := 128) (by decide)
      (fun a => ent_bound hi a.isLt) z
    have hh := abs_sub_triangle (pullX 4 (matX y) ((matX x).getD i []) z)
      (if i = z then 1 else 0)
    have hz : |(if i = z then 1 else 0 : ℤ)| ≤ 1 := by split <;> decide
    omega

/-- Substituting by the two checked matrices in succession cancels. -/
theorem pull_cancel {x y : List ℕ} (hx : rowsOk x = true) (hy : rowsOk y = true)
    (hinv : invOk x y = true) (u : List ℤ) (j : Fin 5) :
    ∑ i : Fin 5, pullX 4 (matX x) u i * ent (matX y) i j = u.getD j 0 := by
  simp only [pullX, sumR_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have he (a : Fin 5) : (∑ i : Fin 5, ent (matX x) a i * ent (matX y) i j) =
      if a = j then 1 else 0 := by
    simpa only [pullX, sumR_eq, ent] using inv_spec hx hy hinv a j
  simp only [he, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

end QED.FourLoop.GroupV.Relations.ChangeProof
