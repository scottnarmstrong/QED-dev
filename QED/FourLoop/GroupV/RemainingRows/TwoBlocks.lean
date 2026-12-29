/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.Comparison

/-!
# Two blocks of records with increasing labels against the target

The remaining records of a closing table are two blocks with increasing labels, one with the
denominator `1` and one with the other denominators, and both have rows of the target.
`ComparedBlocks` says: the records `a` to `b - 1` of the first block and `a'` to `b' - 1` of the
second agree with the rows `p` to `q - 1` of the target up to the exceptions `ea` and `et` and up to
the queue `P`, the rows that no record has met so far.

`ComparedBlocks.step` compares some records of the first block with the next rows of the target, and
then some records of the second block with the queue. So each test is short. When both blocks are
done, the result is a `ComparedPiece` (`ComparedBlocks.toComparedPiece`).
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- No row in the list is marked. -/
def haveNoMark (ts : List ℕ) : Bool :=
  List.rec true (fun t _ ih => bif Nat.beq (zeroMark t) 0 then ih else false) ts

/-- What `haveNoMark` tests. -/
theorem zeroMark_eq_zero_of_haveNoMark :
    ∀ ts : List ℕ, haveNoMark ts = true → ∀ t ∈ ts, zeroMark t = 0
  | [], _, t, ht => absurd ht (by simp)
  | x :: ts, h, t, ht => by
    have h : (bif Nat.beq (zeroMark x) 0 then haveNoMark ts else false) = true := h
    cases h1 : Nat.beq (zeroMark x) 0 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rcases List.mem_cons.1 ht with rfl | h2
      · exact Nat.eq_of_beq_eq_true h1
      · exact zeroMark_eq_zero_of_haveNoMark ts h t h2

/-- **Two compared blocks**: the records `a` to `b - 1` and `a'` to `b' - 1` of a table and the rows
`p` to `q - 1` of the target agree up to the exceptions `ea`, `et` and the queue `P` of rows that no
record has met so far. -/
structure ComparedBlocks (es : ℕ → List Entry) (z c : ℕ → ℕ → ℤ) (n : ℕ) (l : List ℕ)
    (a b a' b' p q : ℕ) (ea : List Entry) (et P : List ℕ) : Prop where
  le : a ≤ b
  le' : a' ≤ b'
  leq : p ≤ q
  eq : ∀ y, Relations.zeroLab y = false →
    (∀ t ∈ l.flatMap chunkRows, zeroMark t ≠ 0 → label t ≠ y) → ∀ k < n,
    ∑ i ∈ Ico a b, entrySum (z k) y (es i) + ∑ i ∈ Ico a' b', entrySum (z k) y (es i) =
      rowSum (c k) y (rowsBetween l p q) + entrySum (z k) y ea -
        rowSum (c k) y et - rowSum (c k) y P

namespace ComparedBlocks

variable {es : ℕ → List Entry} {z c : ℕ → ℕ → ℤ} {n : ℕ} {l : List ℕ} {a b d a' b' d' p q s : ℕ}
  {ea ea₁ ea₂ : List Entry} {et P X et₁ P' : List ℕ}

/-- At the beginning nothing is compared. -/
theorem start (a a' p : ℕ) : ComparedBlocks es z c n l a a a' a' p p [] [] [] where
  le := le_rfl
  le' := le_rfl
  leq := le_rfl
  eq y hy hm k hk := by simp [rowsBetween, rowSum, entrySum]

/-- **One step**: the records `b` to `d - 1` against the rows `q` to `s - 1`, then the records `b'`
to `d' - 1` against the queue. The rows of the queue that remain are `X`, now exceptions, and `P'`,
the new queue. -/
theorem step {eqv : ℕ → ℕ → Bool} (heq : ∀ v t, eqv v t = true → ∀ k < n, z k v = c k t)
    (h : ComparedBlocks es z c n l a b a' b' p q ea et P) (hab : Nat.ble b d = true)
    (hab' : Nat.ble b' d' = true) (hpq : Nat.ble q s = true)
    (h₁ : compareRows eqv (ComparedPiece.recordEntries es (Nat.sub d b) b)
      (fastRowsBetween l q s) ea₁ et₁ = true)
    (hc : haveNoMark (List.append P et₁) = true)
    (h₂ : compareRows eqv (ComparedPiece.recordEntries es (Nat.sub d' b') b')
      (List.append P et₁) ea₂ (List.append X P') = true) :
    ComparedBlocks es z c n l a d a' d' p s (List.append ea (List.append ea₁ ea₂))
      (List.append et X) P' where
  le := h.le.trans (Nat.le_of_ble_eq_true hab)
  le' := h.le'.trans (Nat.le_of_ble_eq_true hab')
  leq := h.leq.trans (Nat.le_of_ble_eq_true hpq)
  eq y hy hm k hk := by
    have h1 := (ComparedPiece.of_compare (es := es) (l := l) heq hab hpq h₁).eq y hy hm k hk
    have hab := Nat.le_of_ble_eq_true hab
    have hab' := Nat.le_of_ble_eq_true hab'
    have h2 := entrySum_eq_of_compare (z := z k) (c := c k) (y₀ := y)
      (fun v t h => heq v t h k hk) _ _
      (fun t ht h0 => absurd (zeroMark_eq_zero_of_haveNoMark _ hc t ht) h0) _ _ h₂
    have e : b' + Nat.sub d' b' = d' := Nat.add_sub_cancel' hab'
    rw [ComparedPiece.entrySum_recordEntries, e] at h2
    simp only [List.append_eq, rowSum_append, entrySum_append] at h2 ⊢
    rw [← sum_Ico_consecutive _ h.le hab, ← sum_Ico_consecutive _ h.le' hab',
      ← rowsBetween_append l h.leq (Nat.le_of_ble_eq_true hpq), rowSum_append, h1, h2]
    linarith [h.eq y hy hm k hk]

/-- Both blocks are done: they are one piece, and the queue belongs to the exceptions. -/
theorem toComparedPiece (h : ComparedBlocks es z c n l a b b d p q ea et P) :
    ComparedPiece es z c n l a d p q ea (List.append et P) where
  le := h.le.trans h.le'
  le' := h.leq
  eq y hy hm k hk := by
    rw [← sum_Ico_consecutive _ h.le h.le', h.eq y hy hm k hk, List.append_eq, rowSum_append]
    ring

end ComparedBlocks

end QED.FourLoop.GroupV.RemainingRows
