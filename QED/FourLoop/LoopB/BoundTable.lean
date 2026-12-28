/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin

/-!
# A table of bounds of labels

* `plainT`, `oneT`: one test for a certificate of the faster check together with the label, the
  bound and the power of the table;
* `BoundBy.of_plainT`, `BoundBy.of_oneT`: **the bound of the label** from the test;
* `Known`: all entries of a table of labels, bounds and powers are proved;
* `lookB`, `lookPw`: the bound and the power of a label in a table;
* `Known.boundBy`: **the bound of the label `i` of the table** in the form that the row needs.
-/

@[expose] public section

open QED.FourLoop.LoopB.Families (prob vacNew)
open QED.DimReg.GaussCert (FastLab NumOne plainF oneOkF)

namespace QED.FourLoop.LoopB.NumberB

/-- The test of a label, a bound and a power against those of a certificate. -/
def headT {A : Type} (q Dd : ℕ) (e : FastLab A) (κ B pw : ℕ) : Bool :=
  Nat.beq e.key κ && (Nat.ble e.B B && (Nat.beq e.pw pw && (Nat.blt (e.key / 16 ^ 14) 8 &&
    (Nat.blt 0 q && Nat.ble q Dd))))

/-- The test of a certificate for a label without numerators. -/
def plainT (q Dd : ℕ) (e : FastLab Unit) (κ B pw : ℕ) : Bool :=
  headT q Dd e κ B pw && plainF prob 14 (e.key / 16 ^ 14) q Dd e

/-- The test of a certificate for a label with one numerator. -/
def oneT (q Dd : ℕ) (e : FastLab NumOne) (κ B pw : ℕ) : Bool :=
  headT q Dd e κ B pw && oneOkF prob 14 (e.key / 16 ^ 14) q Dd e

variable {κ B pw : ℕ}

theorem headT_sound {A : Type} {q Dd : ℕ} {e : FastLab A} (h : headT q Dd e κ B pw = true) :
    e.key = κ ∧ (e.B : ℝ) ≤ B ∧ e.pw = pw ∧ e.key / 16 ^ 14 < 8 ∧ 0 < q ∧ q ≤ Dd := by
  simp only [headT, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, by exact_mod_cast Nat.le_of_ble_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5,
    Nat.le_of_ble_eq_true h6⟩

/-- **The bound of a label without numerators** from the test. -/
theorem BoundBy.of_plainT (q Dd : ℕ) (e : FastLab Unit) (h : plainT q Dd e κ B pw = true) :
    BoundBy κ B pw := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨a, b, c, d, f, g⟩ := headT_sound h1
  exact .plainF d f g h2 a b c

/-- **The bound of a label with one numerator** from the test. -/
theorem BoundBy.of_oneT (q Dd : ℕ) (e : FastLab NumOne) (h : oneT q Dd e κ B pw = true) :
    BoundBy κ B pw := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨a, b, c, d, f, g⟩ := headT_sound h1
  exact .oneF d f g h2 a b c

/-- All bounds of a table are proved. An entry is a label, its bound and the power of `1 / x`. -/
def Known (T : List (ℕ × ℕ × ℕ)) : Prop := ∀ u ∈ T, BoundBy u.1 (u.2.1 : ℝ) u.2.2

theorem Known.nil : Known [] := fun _ h => absurd h List.not_mem_nil

theorem Known.cons {T : List (ℕ × ℕ × ℕ)} (h : BoundBy κ B pw) (hT : Known T) :
    Known ((κ, B, pw) :: T) := List.forall_mem_cons.2 ⟨h, hT⟩

theorem Known.append {T T' : List (ℕ × ℕ × ℕ)} (h : Known T) (h' : Known T') :
    Known (T ++ T') := List.forall_mem_append.2 ⟨h, h'⟩

/-- The bound and the power of a label in a table. -/
def look (κ : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | u :: T => bif Nat.beq u.1 κ then u.2 else look κ T

/-- The bound of a label in a table. -/
def lookB (T : List (ℕ × ℕ × ℕ)) (κ : ℕ) : ℚ := ((look κ T).1 : ℚ)

/-- The power of a label in a table. -/
def lookPw (T : List (ℕ × ℕ × ℕ)) (κ : ℕ) : ℕ := (look κ T).2

/-- The label `i` of a table. -/
def labelAt (T : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (T.getD i (0, 0, 0)).1

/-- The bound found for a label is an entry of the table. -/
theorem look_mem : ∀ {T : List (ℕ × ℕ × ℕ)}, (∃ u ∈ T, u.1 = κ) → (κ, look κ T) ∈ T
  | [], h => by simp at h
  | u :: T, h => by
    rw [look]
    by_cases h1 : u.1 = κ
    · subst h1
      simp
    · obtain ⟨v, hv, h2⟩ := h
      rw [Bool.eq_false_iff.2 fun h3 => h1 (Nat.eq_of_beq_eq_true h3), Bool.cond_false]
      refine List.mem_cons_of_mem _ (look_mem ⟨v, (List.mem_cons.1 hv).resolve_left ?_, h2⟩)
      rintro rfl
      exact h1 h2

/-- **The bound of the label `i` of the table.** -/
theorem Known.boundBy {T : List (ℕ × ℕ × ℕ)} (h : Known T) {i : ℕ} (hi : i < T.length) :
    BoundBy (labelAt T i) (lookB T (labelAt T i)) (lookPw T (labelAt T i)) := by
  have h1 : labelAt T i = T[i].1 := by simp [labelAt, List.getD_eq_getElem?_getD, hi]
  have h2 := h _ (look_mem (κ := labelAt T i) ⟨T[i], List.getElem_mem hi, h1.symm⟩)
  rw [lookB, Rat.cast_natCast]
  exact h2

end QED.FourLoop.LoopB.NumberB

end
