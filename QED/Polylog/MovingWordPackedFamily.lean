/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedTable
public import QED.Polylog.MovingWordFamily

/-!
# Identities of functions from the check by derivatives

`Table.lettersOk` is the condition of `MwordFamily.fib_eq` for every word of a packed table.
`MwordFamily.packed_eq`: if the check accepts, then a sum of products of words at infinity in moving
letters and words in the current variable is equal to the sum of words of the target.
-/

@[expose] public section

namespace QED.Polylog

open Set MwordPacked WordSeries MwordSum MwordTable

namespace MwordPacked

/-- All words of the table satisfy the hypotheses of the fibration. -/
def Table.lettersOk (T : MwordTable) : Table → Bool
  | .leaf => true
  | .node w _ _ l r => cond ((dec 5 w).all fun i => Nat.blt i T.lead.length)
      (cond (okWord T (dec 5 w ++ [0])) (cond (Table.lettersOk T l) (Table.lettersOk T r) false)
        false) false

/-- The condition of the fibration for one word. -/
def WordOk (T : MwordTable) (w : List ℕ) : Prop :=
  (∀ i ∈ w, i < T.lead.length) ∧ okWord T (w ++ [0]) = true

variable {T : MwordTable} {W At : Table} {G : Gaps}

theorem Table.wordOk {X : Table} (h : Table.lettersOk T X = true) :
    X.Rows fun w _ _ => WordOk T (dec 5 w) := by
  induction X with
  | leaf => trivial
  | node w d m l r il ir =>
    rw [Table.lettersOk] at h
    cases h1 : (dec 5 w).all fun i => Nat.blt i T.lead.length with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : okWord T (dec 5 w ++ [0]) with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        cases h3 : Table.lettersOk T l with
        | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
        | true =>
          rw [h1, h2, h3] at h
          exact ⟨⟨fun i hi => by simpa using List.all_eq_true.1 h1 i hi, h2⟩, il h3, ir h⟩

theorem Table.wordOk_code (h : W.Rows fun w _ _ => WordOk T (dec 5 w)) (id : ℕ) :
    WordOk T (dec 5 (W.code id)) := by
  have := h.get ⟨by simp [dec], by simp [dec, okWord]⟩ id
  rwa [Table.get_eq] at this

end MwordPacked

variable {T : MwordTable} {W At : Table} {G : Gaps} {B s y : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}

/-- **An identity of series is an identity of functions** of the current variable. -/
theorem MwordFamily.packed_of_eval (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {E m : Sum} {F : Target}
    (hE : E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At)) (hy : y ∈ Ioo 0 B) :
    E.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) y)
        fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y := by
  rw [← value_of_eval (mwordK_mult h.good hy) hE]
  congr 2
  funext id
  obtain ⟨h1, h2⟩ := Table.wordOk_code hL id
  exact h.fib_eq (hy.1.trans hy.2) hT _ _ le_rfl h1 h2 y hy

/-- **The check by derivatives for a family of moving letters.** -/
theorem MwordFamily.packed_eq (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hG : G.Good T) (hW : W.Rows fun w d m => rowOk T G W At w d m = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {fuel : ℕ} {E m : Sum} {F : Target}
    (hE : check W fuel E m F = true) (hy : y ∈ Ioo 0 B) :
    E.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) y)
        fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y :=
  h.packed_of_eval hT hL (check_eval (Table.ok_of_rows hT hG hW) fuel hE) hy

end QED.Polylog

end
