/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reversal of the closed loop

`partReverse` proves `PartReverse`. The map `rev X = P Xᵀ P'` reverses products, preserves traces
and fixes every Euclidean gamma matrix, so it fixes the vertices and the propagator numerators.
A closed word is therefore equal to the word read backwards from any vertex `r`
(`loopWord_rev`), and the sums over contracted pairs are permuted (`loopNum₂_rev`,
`loopNum₄_rev`). For the slot `j` the vertex `r = j + 1` is the derivative insertion, so `u` and
`ρ` change places.
-/

public section

open Matrix Complex
open QED.ThreeLoopD.SetDTrace

namespace QED.TotalProof.Lbl.Tr

/-! ### The reversal of matrices -/

/-- The matrix `P`, a multiple of `C γ₅` in the Weyl representation. -/
private noncomputable def revP : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private theorem revP_mul_self : revP * revP = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [revP, Matrix.mul_apply, Fin.sum_univ_four]

/-- Transposition followed by conjugation with `P`; the inverse of `P` is `-P`. -/
private noncomputable def rev (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(revP * Xᵀ * revP)

private theorem rev_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) : rev (X * Y) = rev Y * rev X := by
  have h : revP * Yᵀ * revP * (revP * Xᵀ * revP) =
      revP * Yᵀ * (revP * revP) * Xᵀ * revP := by simp only [Matrix.mul_assoc]
  simp only [rev, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [h, revP_mul_self]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]

private theorem rev_trace (X : Matrix (Fin 4) (Fin 4) ℂ) : trace (rev X) = trace X := by
  rw [rev, trace_neg, trace_mul_comm, ← Matrix.mul_assoc, revP_mul_self, Matrix.neg_mul,
    Matrix.one_mul, trace_neg, neg_neg, trace_transpose]

private theorem rev_gammaE (μ : Fin 4) : rev (gammaE μ) = gammaE μ := by
  ext a b
  simp only [rev, Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [revP, gammaE, Dirac.gamma]

private theorem rev_numE (M : ℝ) (v : Fin 4 → ℂ) : rev (numE M v) = numE M v := by
  have h1 : rev (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    rw [rev, transpose_one, Matrix.mul_one, revP_mul_self, neg_neg]
  have hs : ∀ (c : ℂ) X, rev (c • X) = c • rev X := fun c X => by
    simp only [rev, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have ha : ∀ X Y, rev (X - Y) = rev X - rev Y := fun X Y => by
    simp only [rev, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hp : ∀ X Y, rev (X + Y) = rev X + rev Y := fun X Y => by
    simp only [rev, transpose_add, Matrix.mul_add, Matrix.add_mul]
    abel
  simp only [numE, slashE, Fin.sum_univ_four, ha, hp, hs, h1, rev_gammaE]

/-! ### Words read backwards -/

/-- The cyclic word is the same from every starting place. -/
private theorem loopWord_rot (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord (fun i => H (i + 1)) (fun i => S (i + 1)) = loopWord H S := by
  have h := trace_mul_comm (H 0 * S 0) (H 1 * S 1 * H 2 * S 2 * H 3 * S 3 * H 4 * S 4)
  simp only [← Matrix.mul_assoc] at h
  exact h.symm

private theorem loopWord_rotate (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (r : Fin 5) :
    loopWord (fun i => H (i + r)) (fun i => S (i + r)) = loopWord H S := by
  have h : ∀ n : ℕ, loopWord (fun i => H (i + Fin.ofNat 5 n)) (fun i => S (i + Fin.ofNat 5 n)) =
      loopWord H S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← loopWord_rot (fun i => H (i + Fin.ofNat 5 n))]
      have e : ∀ i : Fin 5, i + Fin.ofNat 5 (n + 1) = i + 1 + Fin.ofNat 5 n := by
        intro i
        ext
        simp [Fin.val_add]
        omega
      simp only [e]
  simpa using h r

/-- A word of fixed matrices, read backwards from the vertex `r`. -/
private theorem loopWord_rev {H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hH : ∀ i, rev (H i) = H i)
    (hS : ∀ i, rev (S i) = S i) (r : Fin 5) :
    loopWord (fun i => H (r - i)) (fun i => S (r - 1 - i)) = loopWord H S := by
  have h0 : loopWord (fun i => H (0 - i)) (fun i => S (0 - 1 - i)) = loopWord H S := by
    have h1 : loopWord H S =
        trace (S 4 * (H 4 * S 3 * H 3 * S 2 * H 2 * S 1 * H 1 * S 0 * H 0)) := by
      rw [loopWord, ← rev_trace]
      simp only [rev_mul, hH, hS, Matrix.mul_assoc]
    have h2 := trace_mul_comm (H 0 * S 4) (H 4 * S 3 * H 3 * S 2 * H 2 * S 1 * H 1 * S 0)
    simp only [← Matrix.mul_assoc] at h2
    rw [h1, trace_mul_comm]
    exact h2
  rw [← h0, ← loopWord_rotate (fun i => H (0 - i)) _ (-r)]
  congr 1 <;> funext i <;> congr 1 <;> abel

/-! ### Sums over pairs -/

private theorem sum_pairs_rev (f : Fin 5 → Fin 5 → ℂ) (hf : ∀ i j, f i j = f j i)
    (e : Fin 5 ≃ Fin 5) :
    ∑ i, ∑ j ∈ Finset.Ioi i, f (e i) (e j) = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have key : ∀ g : Fin 5 → Fin 5 → ℂ, (∀ i j, g i j = g j i) →
      ∑ i, ∑ j ∈ Finset.Ioi i, g i j = 1 / 2 * ∑ i, ∑ j, if i ≠ j then g i j else 0 := by
    intro g hg
    simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_five]
    simp [Fin.lt_def, hg 1 0, hg 2 0, hg 3 0, hg 4 0, hg 2 1, hg 3 1, hg 4 1, hg 3 2, hg 4 2,
      hg 4 3]
    ring
  rw [key _ fun i j => hf _ _, key f hf]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp e _)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp e _)
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- The fifteen pairs of disjoint pairs, in the order of `loopNum₄`. -/
private def dbl : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.1 < t.2.2.1 ∧ t.2.2.1 ≠ t.2.1 ∧
    t.2.2.1 < t.2.2.2 ∧ t.2.2.2 ≠ t.2.1

/-- Order inside the two pairs. -/
private def sort₁ (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (min t.1 t.2.1, max t.1 t.2.1, min t.2.2.1 t.2.2.2, max t.2.2.1 t.2.2.2)

/-- Order of the two pairs. -/
private def sort₂ (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  if t.1 < t.2.2.1 then t else (t.2.2.1, t.2.2.2, t.1, t.2.1)

/-- The reversed places of a pair of pairs, put in order. -/
private def dblRev (r : Fin 5) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  sort₂ (sort₁ (r - 1 - t.1, r - 1 - t.2.1, r - 1 - t.2.2.1, r - 1 - t.2.2.2))

private theorem dblRev_mem (r : Fin 5) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (ht : t ∈ dbl) :
    dblRev r t ∈ dbl ∧ dblRev r (dblRev r t) = t := by
  have key : ∀ i j : Fin 5, i < j → ∀ h : Fin 5, i < h → h ≠ j → ∀ l : Fin 5, h < l → l ≠ j →
      ∀ r : Fin 5, let s := dblRev r (i, j, h, l)
        (s.1 < s.2.1 ∧ s.1 < s.2.2.1 ∧ s.2.2.1 ≠ s.2.1 ∧ s.2.2.1 < s.2.2.2 ∧ s.2.2.2 ≠ s.2.1) ∧
          dblRev r s = (i, j, h, l) := by
    decide +kernel
  simp only [dbl, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  exact key _ _ h1 _ h2 h3 _ h4 h5 r

private theorem sum_dbl_rev (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ)
    (h₁ : ∀ i j h l, g i j h l = g j i h l) (h₂ : ∀ i j h l, g i j h l = g i j l h)
    (h₃ : ∀ i j h l, g i j h l = g h l i j) (r : Fin 5) :
    ∑ t ∈ dbl, g (r - 1 - t.1) (r - 1 - t.2.1) (r - 1 - t.2.2.1) (r - 1 - t.2.2.2) =
      ∑ t ∈ dbl, g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  refine Finset.sum_nbij' (dblRev r) (dblRev r) (fun t ht => (dblRev_mem r t ht).1)
    (fun t ht => (dblRev_mem r t ht).1) (fun t ht => (dblRev_mem r t ht).2)
    (fun t ht => (dblRev_mem r t ht).2) fun t _ => ?_
  have s₁ : ∀ t : Fin 5 × Fin 5 × Fin 5 × Fin 5, g (sort₁ t).1 (sort₁ t).2.1 (sort₁ t).2.2.1
      (sort₁ t).2.2.2 = g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    rintro ⟨i, j, h, l⟩
    simp only [sort₁]
    rcases le_total i j with p | p <;> rcases le_total h l with q | q <;> simp only [p, q,
      min_eq_left, min_eq_right, max_eq_left, max_eq_right]
    · exact h₂ _ _ _ _
    · exact h₁ _ _ _ _
    · rw [h₁, h₂]
  have s₂ : ∀ t : Fin 5 × Fin 5 × Fin 5 × Fin 5, g (sort₂ t).1 (sort₂ t).2.1 (sort₂ t).2.2.1
      (sort₂ t).2.2.2 = g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    rintro ⟨i, j, h, l⟩
    rw [sort₂]
    split
    · rfl
    · exact h₃ _ _ _ _
  rw [dblRev, s₂, s₁]

/-- The double contraction as a sum over `dbl`. -/
private theorem sum_dbl (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ) :
    (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ h ∈ Finset.Ioi i, ∑ l ∈ Finset.Ioi h,
      if h ≠ j ∧ l ≠ j then g i j h l else 0) = ∑ t ∈ dbl, g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  simp only [dbl, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.filter_lt_eq_Ioi, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-! ### The contracted words read backwards -/

section

variable {H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

private theorem rev_update (hS : ∀ i, rev (S i) = S i) (j : Fin 5) (ν : Fin 4) (i : Fin 5) :
    rev (Function.update S j (gammaE ν) i) = Function.update S j (gammaE ν) i := by
  by_cases h : i = j
  · subst h
    simp only [Function.update_self, rev_gammaE]
  · simp only [Function.update_of_ne h, hS]

private theorem update_rev (T : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (r j : Fin 5)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : Function.update (fun i => T (r - 1 - i)) j X =
      fun i => Function.update T (r - 1 - j) X (r - 1 - i) := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [Function.update_self]
  · have h' : r - 1 - i ≠ r - 1 - j := fun e => h (sub_right_injective e)
    simp only [Function.update_of_ne h, Function.update_of_ne h']

private theorem loopNum₂_rev (hH : ∀ i, rev (H i) = H i) (hS : ∀ i, rev (S i) = S i) (r : Fin 5) :
    loopNum₂ (fun i => H (r - i)) (fun i => S (r - 1 - i)) = loopNum₂ H S := by
  let f : Fin 5 → Fin 5 → ℂ := fun i j => ∑ ν : Fin 4,
    loopWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν))
  have hf : ∀ i j, f i j = f j i := fun i j => by
    rcases eq_or_ne i j with h | h
    · rw [h]
    · simp only [f, Function.update_comm h]
  refine Eq.trans ?_ (sum_pairs_rev f hf (Equiv.subLeft (r - 1)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  rw [update_rev, update_rev, loopWord_rev hH (rev_update (rev_update hS _ _) _ _)]
  rfl

/-- Two contracted pairs; zero unless the places are different. -/
private noncomputable def dblTerm (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (i j h l : Fin 5) : ℂ :=
  if i ≠ h ∧ i ≠ l ∧ j ≠ h ∧ j ≠ l then ∑ ν : Fin 4, ∑ τ : Fin 4,
    loopWord H (Function.update (Function.update (Function.update (Function.update S
      i (gammaE ν)) j (gammaE ν)) h (gammaE τ)) l (gammaE τ)) else 0

private theorem update_swap (T : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 5)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : Function.update (Function.update T i X) j X =
      Function.update (Function.update T j X) i X := by
  rcases eq_or_ne i j with h | h
  · rw [h]
  · rw [Function.update_comm h]

private theorem loopNum₄_eq (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopNum₄ H S = ∑ t ∈ dbl, dblTerm H S t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [loopNum₄, sum_dbl fun i j h l => ∑ ν : Fin 4, ∑ τ : Fin 4,
    loopWord H (Function.update (Function.update (Function.update (Function.update S
      i (gammaE ν)) j (gammaE ν)) h (gammaE τ)) l (gammaE τ))]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [dbl, Finset.mem_filter] at ht
  obtain ⟨-, -, h2, h4, h3, h5⟩ := ht
  rw [dblTerm, ite_eq_left ⟨h2.ne, (h2.trans h3).ne, h4.symm, h5.symm⟩]

private theorem loopNum₄_rev (hH : ∀ i, rev (H i) = H i) (hS : ∀ i, rev (S i) = S i) (r : Fin 5) :
    loopNum₄ (fun i => H (r - i)) (fun i => S (r - 1 - i)) = loopNum₄ H S := by
  rw [loopNum₄_eq, loopNum₄_eq, ← sum_dbl_rev (dblTerm H S) ?_ ?_ ?_ r]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [dblTerm, ne_eq, sub_right_inj]
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_) rfl
    rw [update_rev, update_rev, update_rev, update_rev, loopWord_rev hH
      (rev_update (rev_update (rev_update (rev_update hS _ _) _ _) _ _) _ _)]
  · intro i j h l
    simp only [dblTerm, update_swap S i j]
    exact if_congr (by tauto) rfl rfl
  · intro i j h l
    simp only [dblTerm, update_swap _ h l]
    exact if_congr (by tauto) rfl rfl
  · intro i j h l
    simp only [dblTerm]
    by_cases c : i ≠ h ∧ i ≠ l ∧ j ≠ h ∧ j ≠ l
    · obtain ⟨c1, c2, c3, c4⟩ := c
      rw [ite_eq_left ⟨c1, c2, c3, c4⟩, ite_eq_left ⟨c1.symm, c3.symm, c2.symm, c4.symm⟩,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Function.update_comm c3, Function.update_comm c1, Function.update_comm c4,
        Function.update_comm c2]
    · rw [ite_eq_right c,
        ite_eq_right fun d => c ⟨d.1.symm, d.2.2.1.symm, d.2.1.symm, d.2.2.2.symm⟩]

end

/-! ### The twelve terms -/

/-- The label of the vertex in each place of the word: `0` for `u`, `1` for `ρ`, `q + 2` for the
photon `q`. -/
private def vertexLabel (σ : Fin 6) (j : Fin 4) : Fin 5 → Fin 5 :=
  Fin.insertNth (α := fun _ => Fin 5) j.succ 1 ![0, (sdTracePhotonOrder σ 0).succ.succ,
    (sdTracePhotonOrder σ 1).succ.succ, (sdTracePhotonOrder σ 2).succ.succ]

/-- The index which belongs to a label. -/
private def labelIdx (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Fin 5 → Fin 4 :=
  Fin.cons u (Fin.cons ρ a)

private theorem loopVertex_eq (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (i : Fin 5) : loopVertex σ j a u ρ i = gammaE (labelIdx a u ρ (vertexLabel σ j i)) := by
  rw [loopVertex, vertexLabel]
  refine Fin.succAboveCases j.succ ?_ (fun i => ?_) i
  · simp only [Fin.insertNth_apply_same]
    rfl
  · simp only [Fin.insertNth_apply_succAbove]
    fin_cases i <;> rfl

private theorem rev_loopVertex (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (i : Fin 5) : rev (loopVertex σ j a u ρ i) = loopVertex σ j a u ρ i := by
  rw [loopVertex_eq, rev_gammaE]

private theorem loopLine_rev : ∀ (s : Fin 6) (i : Fin 5), loopLine (slotB s).1 (slotB s).2 i =
    loopLine (slotA s).1 (slotA s).2 ((slotA s).2.succ - 1 - i) := by
  decide

private theorem loopMult_rev : ∀ (s : Fin 6) (q : Fin 3), loopMult (slotB s).1 (slotB s).2 q =
    loopMult (slotA s).1 (slotA s).2 q := by
  decide

private theorem vertexLabel_rev : ∀ (s : Fin 6) (i : Fin 5),
    vertexLabel (slotB s).1 (slotB s).2 i =
      Equiv.swap 0 1 (vertexLabel (slotA s).1 (slotA s).2 ((slotA s).2.succ - i)) := by
  decide

private theorem labelIdx_swap (a : Fin 3 → Fin 4) (u ρ : Fin 4) (c : Fin 5) :
    labelIdx a u ρ (Equiv.swap 0 1 c) = labelIdx a ρ u c := by
  fin_cases c <;> rfl

private theorem loopVertex_rev (s : Fin 6) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (i : Fin 5) :
    loopVertex (slotB s).1 (slotB s).2 a u ρ i =
      loopVertex (slotA s).1 (slotA s).2 a ρ u ((slotA s).2.succ - i) := by
  rw [loopVertex_eq, loopVertex_eq, vertexLabel_rev, labelIdx_swap]

/-- **Reversal of the closed loop** pairs the twelve terms, with `u` and `ρ` exchanged. -/
theorem partReverse : PartReverse := by
  intro s k₁ k₃ x y a u ρ
  have hH := rev_loopVertex (slotA s).1 (slotA s).2 a ρ u
  have hS : ∀ i, rev (loopNumerator k₁ k₃ x y (loopLine (slotA s).1 (slotA s).2 i)) =
      loopNumerator k₁ k₃ x y (loopLine (slotA s).1 (slotA s).2 i) := fun i => rev_numE _ _
  have h0 := loopWord_rev hH hS (slotA s).2.succ
  have h2 := loopNum₂_rev hH hS (slotA s).2.succ
  have h4 := loopNum₄_rev hH hS (slotA s).2.succ
  have eH := funext (loopVertex_rev s a u ρ)
  simp only [loopTerm, loopNum₀, loopWeight, loopMult_rev, loopLine_rev, eH, h0, h2, h4]

end QED.TotalProof.Lbl.Tr

end
