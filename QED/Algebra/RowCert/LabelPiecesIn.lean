/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPieces

/-!
# Pieces of a certificate by labels with a second test

Here every list of labels passes a second test `t`, for example that the integrals for the labels
in the list converge.

* `PiecesOf`: pieces that follow each other, for any test of one piece;
* `LabelPieceIn`, `LabelPiecesIn`: `LabelPiece` and `LabelPieces` with the second test;
* `LabelPiecesIn.exists_run`: the numbers for `reduces_of_label_checks`, with the second test for
  the same lists.
-/

@[expose] public section

open Finset
open QED.Algebra.CompactCert (rec_eq)

namespace QED.Algebra.RowCert.ByLabel

variable {act : ℕ → ℕ → ℕ → Kn → Kn} {isZ zero : ℕ → Bool} {t : List Labs → Bool} {X A Wt : ℕ}

/-- The pieces with the upper bounds and the weights in the list follow each other, from the lower
bound `A` on. Each has a list of labels with `q A B W ls`, for its bounds and its weight. -/
def PiecesOf (q : ℕ → ℕ → ℕ → List Labs → Prop) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | A, c :: l => (∃ ls : List Labs, q A c.1 c.2 ls) ∧ PiecesOf q c.1 l

/-- **What the pieces and the comparisons give together**, for any test of one piece. -/
theorem PiecesOf.exists_run {q : ℕ → ℕ → ℕ → List Labs → Prop} {P : Box} {l : List (ℕ × ℕ)}
    (h : PiecesOf q A l) (hc : cutsOk P A l Wt = true) :
    P.ok = true ∧ ∃ (K : ℕ) (b W : ℕ → ℕ) (ls : ℕ → List Labs),
      (∀ i < K, q (b i) (b (i + 1)) (W i) (ls i)) ∧
        R20 ≤ b 0 + 1 ∧ b K < R20 + 2 ^ 64 ∧ Wt ≤ ∑ i ∈ range K, W i := by
  have key : ∀ (l : List (ℕ × ℕ)) (A : ℕ), PiecesOf q A l →
      ∃ (b W : ℕ → ℕ) (ls : ℕ → List Labs), b 0 = A ∧ b l.length = lastCut A l ∧
        (∀ i < l.length, q (b i) (b (i + 1)) (W i) (ls i)) ∧
          ∑ i ∈ range l.length, W i = cutSum l := by
    intro l
    induction l with
    | nil => exact fun A _ => ⟨fun _ => A, fun _ => 0, fun _ => [], rfl, rfl,
        fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
    | cons c l ih =>
      rintro A ⟨⟨ls₀, h0⟩, h⟩
      obtain ⟨b, W, ls, h1, h2, h3, h4⟩ := ih c.1 h
      refine ⟨fun i => Nat.casesOn i A b, fun i => Nat.casesOn i c.2 W,
        fun i => Nat.casesOn i ls₀ ls, rfl, h2, ?_, ?_⟩
      · rintro (_ | i) hi
        · change q A (b 0) c.2 ls₀
          rw [h1]
          exact h0
        · exact h3 i (Nat.lt_of_succ_lt_succ hi)
      · rw [List.length_cons, sum_range_succ']
        exact (congrArg (· + c.2) h4).trans (Nat.add_comm _ _)
  simp only [cutsOk, rec_eq] at hc
  split_ifs at hc with c1 c2 c3
  obtain ⟨b, W, ls, h1, h2, h3, h4⟩ := key l A h
  refine ⟨c1, l.length, b, W, ls, h3, ?_, ?_, ?_⟩
  · rw [h1]
    exact Nat.le_of_ble_eq_true c2
  · rw [h2]
    exact Nat.le_of_ble_eq_true c3
  · rw [h4]
    exact Nat.le_of_ble_eq_true hc

/-- A list of labels passes the check of the piece and the test `t`. -/
def LabelPieceIn (t : List Labs → Bool) (act : ℕ → ℕ → ℕ → Kn → Kn) (isZ zero : ℕ → Bool)
    (X A B W : ℕ) : Prop :=
  ∃ ls : List Labs, check act isZ zero X A B W ls = true ∧ t ls = true

/-- The pieces with the upper bounds and the weights in the list follow each other, from the lower
bound `A` on. -/
def LabelPiecesIn (t : List Labs → Bool) (act : ℕ → ℕ → ℕ → Kn → Kn) (isZ zero : ℕ → Bool)
    (X : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | A, c :: l => LabelPieceIn t act isZ zero X A c.1 c.2 ∧ LabelPiecesIn t act isZ zero X c.1 l

theorem LabelPiecesIn.pieces : ∀ {l : List (ℕ × ℕ)} {A : ℕ}, LabelPiecesIn t act isZ zero X A l →
    LabelPieces act isZ zero X A l
  | [], _, _ => trivial
  | _ :: _, _, ⟨⟨ls, h, _⟩, h'⟩ => ⟨⟨ls, h⟩, h'.pieces⟩

theorem LabelPiecesIn.piecesOf : ∀ {l : List (ℕ × ℕ)} {A : ℕ},
    LabelPiecesIn t act isZ zero X A l →
      PiecesOf (fun A B W ls => check act isZ zero X A B W ls = true ∧ t ls = true) A l
  | [], _, _ => trivial
  | _ :: _, _, ⟨h, h'⟩ => ⟨h, h'.piecesOf⟩

/-- **What the pieces and the comparisons give together**, with the second test. -/
theorem LabelPiecesIn.exists_run {P : Box} {l : List (ℕ × ℕ)}
    (h : LabelPiecesIn t act isZ zero X A l) (hc : cutsOk P A l Wt = true) :
    P.ok = true ∧ ∃ (K : ℕ) (b W : ℕ → ℕ) (ls : ℕ → List Labs),
      (∀ i < K, check act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true) ∧
        (∀ i < K, t (ls i) = true) ∧
          R20 ≤ b 0 + 1 ∧ b K < R20 + 2 ^ 64 ∧ Wt ≤ ∑ i ∈ range K, W i := by
  obtain ⟨box, K, b, W, ls, h1, h2⟩ := h.piecesOf.exists_run hc
  exact ⟨box, K, b, W, ls, fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, h2⟩

end QED.Algebra.RowCert.ByLabel

end
