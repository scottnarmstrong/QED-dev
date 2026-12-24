/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily

/-!
# A faster check of the letters of a packed table

`Table.lettersOk` looks up every pair of letters of every word in a list. Here the pairs are looked
up in the search tree `Gaps`; `Table.wordOk_fast` gives the same conclusion as `Table.wordOk`. Use
it for tables with more than about hundred letters.
-/

@[expose] public section

namespace QED.Polylog

open MwordTable

namespace MwordPacked

variable {T : MwordTable} {G : Gaps}

/-- The pair is in the table of differences: first the tree; the list only if the tree has no
kernel for it. -/
noncomputable def pairOk (T : MwordTable) (G : Gaps) (a b : ℕ) : Bool :=
  cond (Nat.beq a b) true (cond (G.get ((a + 1) * 1024 + (b + 1)) fun S => cond S.isNil false true)
    true (findGap a b T.gaps).isSome)

/-- Every letter is below `n`, and every pair is in the table. -/
noncomputable def okFast (T : MwordTable) (G : Gaps) (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: w => cond (Nat.blt a n) (cond (pairOk T G a 0) (cond (w.all (pairOk T G a))
      (okFast T G n w) false) false) false

/-- All words of the table satisfy the hypotheses of the fibration; `n` is the number of
letters. -/
noncomputable def Table.lettersFast (T : MwordTable) (G : Gaps) (n : ℕ) : Table → Bool
  | .leaf => true
  | .node w _ _ l r => cond (okFast T G n (dec 5 w)) (cond (Table.lettersFast T G n l)
      (Table.lettersFast T G n r) false) false

theorem pairOk_eq (hG : G.Good T) {a b : ℕ} (ha : a < 1023) (hb : b < 1023)
    (h : pairOk T G a b = true) : (Nat.beq a b || (findGap a b T.gaps).isSome) = true := by
  rw [pairOk] at h
  cases h1 : Nat.beq a b with
  | true => rfl
  | false =>
    rw [h1, Bool.cond_false] at h
    cases h2 : G.get ((a + 1) * 1024 + (b + 1)) fun S => cond S.isNil false true with
    | false => rw [h2] at h; exact h
    | true =>
      obtain ⟨S, h3, h4⟩ := hG a b _ ha hb h2
      cases h5 : findGap a b T.gaps with
      | some l => rfl
      | none =>
        rw [MwordTable.gap, h1, h5] at h4
        cases S with
        | nil => exact absurd h3 (by simp [Sum.isNil])
        | cons => exact absurd h4 (by simp [Sum.isGap])

theorem okFast_eq (hG : G.Good T) {n : ℕ} (hn : n ≤ 1023) (h0 : 0 < n) {w : List ℕ}
    (h : okFast T G n w = true) : (∀ i ∈ w, i < n) ∧ okWord T (w ++ [0]) = true := by
  induction w with
  | nil => exact ⟨by simp, by simp [okWord]⟩
  | cons a w ih =>
    rw [okFast] at h
    cases h1 : Nat.blt a n with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : pairOk T G a 0 with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        cases h3 : w.all (pairOk T G a) with
        | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
        | true =>
          rw [h1, h2, h3] at h
          obtain ⟨h4, h5⟩ := ih h
          have ha : a < n := by simpa using h1
          refine ⟨by simpa using ⟨ha, h4⟩, ?_⟩
          rw [List.cons_append, okWord, h5, Bool.and_true, List.all_eq_true]
          intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact pairOk_eq hG (by omega) (by have := h4 b hb; omega) (List.all_eq_true.1 h3 b hb)
          · obtain rfl := List.mem_singleton.1 hb
            exact pairOk_eq hG (by omega) (by omega) h2

theorem Table.wordOk_fast (hG : G.Good T) {n : ℕ} (hn : Nat.beq T.lead.length n = true)
    (hn' : n ≤ 1023) (h0 : 0 < n) {X : Table} (h : Table.lettersFast T G n X = true) :
    X.Rows fun w _ _ => WordOk T (dec 5 w) := by
  induction X with
  | leaf => trivial
  | node w d m l r il ir =>
    rw [Table.lettersFast] at h
    cases h1 : okFast T G n (dec 5 w) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : Table.lettersFast T G n l with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        have h3 := okFast_eq hG hn' h0 h1
        rw [← Nat.eq_of_beq_eq_true hn] at h3
        exact ⟨h3, il h2, ir h⟩

end MwordPacked

end QED.Polylog

end
