/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import QED.FourLoop.LoopB.SolvedLabels

/-!
# Triangular factors for a block of a solution

The matrix of a block has to be invertible modulo some number `p`, at some integer `x₀`. Here this
is proved from a product of triangular matrices, which needs much less data than the inverse.

* `Solution.sum_columns`: a form as a row of the matrix of a block;
* `Solution.inv_of_factors`: **a product `L U` of triangular matrices** with units modulo `p` on
  the diagonals gives the condition `Solution.Ok.inv` for the block.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

namespace QED.FourLoop.LoopB.Passage.Solution

variable {S : Solution}

/-- The part of a form in the columns of a block, with the values `W`, is the sum over the numbers
of the block. -/
theorem sum_columns {φ : List ℤ → ℤ} {W : ℕ → ℤ} (lo hi : ℕ) (f : Form) :
    (f.sum φ fun c => if lo ≤ S.pos c ∧ S.pos c < hi then W (S.pos c) else 0) =
      ∑ l ∈ Finset.Ico lo hi, (f.sum φ fun c => if S.pos c = l then 1 else 0) * W l := by
  induction f with
  | nil => simp [Form.sum]
  | cons u f ih =>
    simp only [Form.sum, List.map_cons, List.sum_cons] at ih ⊢
    simp only [ih, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ico]

/-- **Triangular factors of the matrix of a block** modulo `p`: the matrix is `L U` at `x₀`, where
`L` is lower triangular with the diagonal `1`, and `U` is upper triangular with a diagonal of
numbers that are coprime to `p`. Then the matrix has an inverse modulo `p`. -/
theorem inv_of_factors {s : ℕ} {p x₀ : ℤ} {L U : ℕ → ℕ → ℤ} (hp : 1 < p)
    (prod : ∀ i l, S.b s ≤ i → i < S.b (s + 1) → S.b s ≤ l → l < S.b (s + 1) →
      ((S.f i).sum (evZ x₀) fun c => if S.pos c = l then 1 else 0) ≡
        ∑ k ∈ Finset.Ico (S.b s) (S.b (s + 1)), L i k * U k l [ZMOD p])
    (diag : ∀ i, S.b s ≤ i → i < S.b (s + 1) → L i i = 1)
    (low : ∀ i k, S.b s ≤ i → i < k → k < S.b (s + 1) → L i k = 0)
    (up : ∀ k l, S.b s ≤ l → l < k → k < S.b (s + 1) → U k l = 0)
    (unit : ∀ k, S.b s ≤ k → k < S.b (s + 1) → IsCoprime (U k k) p) :
    ∃ p x₀ N, 1 < p ∧ ∀ i, S.b s ≤ i → i < S.b (s + 1) → S.RowInv s p x₀ N i := by
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  have : Fact (1 < P) := ⟨by exact_mod_cast hp⟩
  have : NeZero P := ⟨by have := Fact.out (p := 1 < P); omega⟩
  set lo := S.b s
  set hi := S.b (s + 1)
  let M' (i l : ℕ) : ℤ := (S.f i).sum (evZ x₀) fun c => if S.pos c = l then 1 else 0
  let M : Matrix (Fin (hi - lo)) (Fin (hi - lo)) (ZMod P) :=
    .of fun i l => (M' (lo + i) (lo + l) : ℤ)
  let A : Matrix (Fin (hi - lo)) (Fin (hi - lo)) (ZMod P) :=
    .of fun i l => (L (lo + i) (lo + l) : ℤ)
  let B : Matrix (Fin (hi - lo)) (Fin (hi - lo)) (ZMod P) :=
    .of fun i l => (U (lo + i) (lo + l) : ℤ)
  -- sums over the numbers of the block
  have ico {R : Type} [AddCommMonoid R] (F : ℕ → R) :
      ∑ k ∈ Finset.Ico lo hi, F k = ∑ k : Fin (hi - lo), F (lo + k) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range]
  have h1 : M = A * B := by
    ext i l
    have h2 := prod (lo + i) (lo + l) (by omega) (by omega) (by omega) (by omega)
    have h3 := (ZMod.intCast_eq_intCast_iff _ _ P).2 h2
    rw [ico] at h3
    rw [Matrix.mul_apply]
    refine h3.trans ?_
    push_cast
    rfl
  have h2 : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A fun i k hik => ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      change ((L (lo + i) (lo + i) : ℤ) : ZMod P) = 1
      rw [diag _ (by omega) (by omega), Int.cast_one]
    · change ((L (lo + i) (lo + k) : ℤ) : ZMod P) = 0
      have h : (i : ℕ) < k := hik
      rw [low _ _ (by omega) (by omega) (by omega), Int.cast_zero]
  have h3 : IsUnit B.det := by
    rw [Matrix.det_of_isUpperTriangular (M := B) fun k l hkl => ?_]
    · refine IsUnit.prod_univ_iff.2 fun k => ?_
      have h := (unit (lo + k) (by omega) (by omega)).map (Int.castRingHom (ZMod P))
      have h0 : (Int.castRingHom (ZMod P)) (P : ℤ) = 0 := by simp
      rw [h0, isCoprime_zero_right] at h
      exact h
    · change ((U (lo + k) (lo + l) : ℤ) : ZMod P) = 0
      have h : (l : ℕ) < k := hkl
      rw [up _ _ (by omega) (by omega) (by omega), Int.cast_zero]
  have h4 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (by rwa [h1, Matrix.det_mul, h2, one_mul])
  let N (k l : ℕ) : ℤ := if h : k - lo < hi - lo ∧ l - lo < hi - lo then
    ((M⁻¹ ⟨k - lo, h.1⟩ ⟨l - lo, h.2⟩).val : ℤ) else 0
  refine ⟨P, x₀, N, hp, fun i hi₁ hi₂ l hl₁ hl₂ => ?_⟩
  rw [sum_columns lo hi (W := fun k => N k l) (S.f i), ico]
  have h5 : ((∑ k : Fin (hi - lo), M' i (lo + k) * N (lo + k) l : ℤ) : ZMod P) =
      ((if i = l then 1 else 0 : ℤ) : ZMod P) := by
    have h6 := congrFun (congrFun h4 ⟨i - lo, by omega⟩) ⟨l - lo, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h6
    have h7 : (if (⟨i - lo, by omega⟩ : Fin (hi - lo)) = ⟨l - lo, by omega⟩ then (1 : ZMod P)
        else 0) = ((if i = l then 1 else 0 : ℤ) : ZMod P) := by
      by_cases h : i = l
      · subst h
        simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h (by have := Fin.mk.inj h'; omega)]
        simp
    rw [← h7, ← h6, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h8 : N (lo + k) l = ((M⁻¹ k ⟨l - lo, by omega⟩).val : ℤ) := by
      have h9 : lo + (k : ℕ) - lo = k := by omega
      simp only [N, h9]
      rw [dite_eq_left ⟨k.2, by omega⟩]
    have h10 : M ⟨i - lo, by omega⟩ k = ((M' i (lo + k) : ℤ) : ZMod P) := by
      change ((M' (lo + (i - lo)) (lo + k) : ℤ) : ZMod P) = _
      rw [Nat.add_sub_cancel' hi₁]
    rw [h8, h10, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h6 := (ZMod.intCast_eq_intCast_iff _ _ P).1 h5
  refine Eq.trans h6 ?_
  split_ifs
  · exact Int.emod_eq_of_lt (by norm_num) hp
  · exact Int.zero_emod _

end QED.FourLoop.LoopB.Passage.Solution

end
