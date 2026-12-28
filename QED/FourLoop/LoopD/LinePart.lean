/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineResult

/-!
# Group IV(d): the parts of the words

The 252 words are divided into `6`, `7` and `10` parts for the three families, mostly by the letter
at the site that the steps reach last. Each part has its own run, so a run needs less memory. The
last part of each family has the six words with the external momentum twice and an index.

* `partD`, `partWords`: the part of a word, and the words of a part;
* `sum_map_parts`: a sum over a list as a sum over its parts;
* `linePoly_parts`: **the sum over all words is the sum over the parts**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopD

/-- The number of the parts. -/
def numD : Fin 3 → ℕ := ![6, 7, 10]

/-- The site that the steps reach last. -/
def lastD : Fin 3 → ℕ := ![1, 3, 2]

/-- The kind of the last site: `0` to `3` for the letters `1`, `3`, `5`, `7`, and `4 + s` for an
index that is also at the site `s`. -/
def classD (F : Fin 3) (w : List ℕ) : ℕ :=
  let c := w.getD (lastD F) 0
  if c < 8 then c / 2 else
    4 + ((List.range 4).find? fun s => decide (s ≠ lastD F ∧ w.getD s 0 = c)).getD 0

/-- **The part of a word.** -/
def partD (F : Fin 3) (w : List ℕ) : ℕ :=
  if twoPD w then numD F - 1 else
    let c := classD F w
    (![[0, 0, 1, 1, 2, 0, 3, 4], [0, 1, 0, 2, 3, 4, 5, 0], [0, 1, 2, 3, 4, 5, 0, 7]] F).getD c 0 +
      if F = 2 ∧ (c = 5 ∨ c = 7) ∧ 3 < w.getD 0 0 then 1 else 0

/-- The words of the part `i`. -/
def partWords (F : Fin 3) (i : ℕ) : List LineWord := lineWords.filter fun w => partD F w.1 == i

theorem partWords_sublist (F : Fin 3) (i : ℕ) : (partWords F i).Sublist lineWords :=
  List.filter_sublist

theorem partD_lt : ∀ F, ∀ w ∈ lineWords, partD F w.1 < numD F := by decide +kernel

/-- A sum over a list is the sum over its parts. -/
theorem sum_map_parts {α M : Type*} [AddCommMonoid M] (p : α → ℕ) (n : ℕ) (f : α → M) {L : List α}
    (hL : ∀ a ∈ L, p a < n) :
    (L.map f).sum = ∑ i ∈ range n, ((L.filter fun a => p a == i).map f).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have h1 (i : ℕ) : (((w :: L).filter fun a => p a == i).map f).sum =
        (if p w = i then f w else 0) + ((L.filter fun a => p a == i).map f).sum := by
      by_cases hi : p w = i
      · rw [List.filter_cons_of_pos (by simpa using hi), ite_eq_left hi, List.map_cons,
          List.sum_cons]
      · rw [List.filter_cons_of_neg (by simpa using hi), ite_eq_right hi, zero_add]
    rw [List.map_cons, List.sum_cons, ih fun v hv => hL v (List.mem_cons_of_mem _ hv)]
    simp only [h1]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_range.2 (hL w List.mem_cons_self))]

/-- **The sum over all words is the sum over the parts.** -/
theorem linePoly_parts (F : Fin 3) (c : LineWord → PolyZ) :
    linePoly F lineWords c = ∑ i ∈ range (numD F), linePoly F (partWords F i) c := by
  have h (f : LineWord → PolyZ) := sum_map_parts (L := lineWords) (fun w => partD F w.1) (numD F) f
    (partD_lt F)
  exact h _

end QED.FourLoop.LoopD

end
