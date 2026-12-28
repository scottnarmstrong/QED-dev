/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelJoin

/-!
# Joining the pieces of a certificate by labels

The labels of a certificate are cut into ranges. Each range is a piece, whose test
(`ByLabel.check`) is a theorem of its own. The cuts are one list: the first bound `A`, and for each
piece its upper bound and its weight. A piece starts where the piece before it ends, so no label
can occur in two pieces.

* `ByLabel.LabelPiece`, `ByLabel.LabelPieces`: an accepted piece, and accepted pieces for all cuts;
* `ByLabel.cutsOk`: the comparisons for the whole certificate. The box is admissible, the first and
  the last bound have the right size, and the pieces contain all weights;
* `ByLabel.LabelPieces.exists_run`: **what the pieces and the comparisons give together**, in the
  form of the hypotheses of `reduces_of_label_checks`;
* `ByLabel.rows_of_part`: the table of rows, tested in parts which are joined by `Part.nd` and
  `Part.nil`.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert.ByLabel

open QED.Algebra.CompactCert (rec_eq)

/-! ### The pieces of the labels -/

/-- The labels above `A` and up to `B` have an accepted list, with the weight `W`. -/
def LabelPiece (act : ℕ → ℕ → ℕ → Kn → Kn) (isZ zero : ℕ → Bool) (X A B W : ℕ) : Prop :=
  ∃ ls : List Labs, check act isZ zero X A B W ls = true

/-- **All pieces are accepted.** The list has the upper bound and the weight of each piece, and the
first piece starts at `A`. -/
def LabelPieces (act : ℕ → ℕ → ℕ → Kn → Kn) (isZ zero : ℕ → Bool) (X : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | A, c :: l => LabelPiece act isZ zero X A c.1 c.2 ∧ LabelPieces act isZ zero X c.1 l

/-- The upper bound of the last piece. -/
def lastCut (A : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun A => A) (fun c _ ih _ => ih c.1) l A

/-- The sum of the weights of the pieces. -/
def cutSum (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun c _ ih => Nat.add c.2 ih) l

/-- **The comparisons for the whole certificate.** The box is admissible, the labels are between
`0` and `2^64`, and the weight `Wt` of the table of rows is not more than that of all pieces. -/
noncomputable def cutsOk (P : Box) (A : ℕ) (l : List (ℕ × ℕ)) (Wt : ℕ) : Bool :=
  cif P.ok then cif Nat.ble R20 (Nat.succ A) then
    cif Nat.blt (lastCut A l) (Nat.add R20 (nat_lit 18446744073709551616)) then
      Nat.ble Wt (cutSum l) else false else false else false

/-- **What the pieces and the comparisons give together.** -/
theorem LabelPieces.exists_run {P : Box} {act : ℕ → ℕ → ℕ → Kn → Kn} {isZ zero : ℕ → Bool}
    {X A Wt : ℕ} {l : List (ℕ × ℕ)} (h : LabelPieces act isZ zero X A l)
    (hc : cutsOk P A l Wt = true) :
    P.ok = true ∧ ∃ (K : ℕ) (b W : ℕ → ℕ) (ls : ℕ → List Labs),
      (∀ i < K, check act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true) ∧
        R20 ≤ b 0 + 1 ∧ b K < R20 + 2 ^ 64 ∧ Wt ≤ ∑ i ∈ range K, W i := by
  have key : ∀ (l : List (ℕ × ℕ)) (A : ℕ), LabelPieces act isZ zero X A l →
      ∃ (b W : ℕ → ℕ) (ls : ℕ → List Labs), b 0 = A ∧ b l.length = lastCut A l ∧
        (∀ i < l.length, check act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true) ∧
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
        · change check act isZ zero X A (b 0) c.2 ls₀ = true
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

/-! ### The table of rows in parts -/

variable {c : Cfg} {inf : ℕ → Inf} {N : ℕ} {dR : B32 (B8 Row)}

/-- An accepted part of the table of rows. The tree `t` of depth `d` starts with the row `j`, and
the sum of the weights goes from `s` to `s'`. -/
abbrev RowsPart (c : Cfg) (inf : ℕ → Inf) (N : ℕ) (dR : B32 (B8 Row)) (t : BT Row)
    (d j s s' : ℕ) : Prop :=
  Part (RowGood c inf) (fun _ x => (inf x.tpl).ws x.κ) (fun _ => True) N dR t d j s s'

theorem RowsPart.nil {d j s : ℕ} (hj : Nat.ble N j = true) : RowsPart c inf N dR .nil d j s s :=
  Part.nil (fun _ => trivial) (Nat.le_of_ble_eq_true hj)

/-- Two parts, one after the other. -/
theorem RowsPart.nd {t t' : BT Row} {d j j' s s' s'' : ℕ} (h : RowsPart c inf N dR t d j s s')
    (h' : RowsPart c inf N dR t' d j' s' s'')
    (hj : Nat.beq j' (Nat.add j (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d))) = true) :
    RowsPart c inf N dR (.nd t t') (Nat.succ d) j s s'' := by
  obtain rfl : j' = j + 256 * 2 ^ d := Nat.eq_of_beq_eq_true hj
  exact Part.nd h h'

/-- **The table of rows from its parts**, in the form of `rowsOk_sound`. -/
theorem rows_of_part {t : BT Row} {d W : ℕ} (h : RowsPart c inf N dR t d 0 0 W)
    (hN : Nat.ble N (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) = true) :
    (∀ j < N, RowGood c inf j (t.at dR (2 ^ d / 2) j)) ∧
      ∑ j ∈ range N, (inf (t.at dR (2 ^ d / 2) j).tpl).ws (t.at dR (2 ^ d / 2) j).κ = W := by
  obtain ⟨h1, -, h3⟩ := Part.all h (Nat.le_of_ble_eq_true hN)
  exact ⟨h1, h3⟩

end QED.Algebra.RowCert.ByLabel

end
