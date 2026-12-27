/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.PoleSector
public import QED.DimReg.GaussCert.Prod
public import QED.FourLoop.SetThree.Num.ExistCt

/-!
# The sectors 25 and 26 with squares as numerators

The two numerators of the sectors 25 and 26 are products of two different momenta. The tables of
the pole orders need squares. `square` has the sectors of `prob` and two more, 31 and 32: the
sectors 25 and 26 with other numerators, which are squares. A label without numerators has the same
value in both (`value_square`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- The sectors of `prob`, and the sectors 25 and 26 with squares as numerators. -/
def square : Prob := ⟨3, -1, 0, prob.secs ++ [
  ⟨7, 2, (prob.sec 25).vars.take 7 ++ [⟨0, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩,
    ⟨0, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩]⟩,
  ⟨7, 2, (prob.sec 26).vars.take 7 ++ [⟨0, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩,
    ⟨0, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩]⟩]⟩

theorem square_sec {k : ℕ} (hk : k < 31) : square.sec k = prob.sec k := by
  rw [Prob.sec, Prob.sec, square, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk]

theorem value_square_prob (d t : ℝ) {κ : ℕ} (hκ : κ / 16 ^ 9 < 31) :
    square.value d t κ = prob.value d t κ := by
  have h := Prob.value_shift (P := square) (P₁ := prob) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (square_sec hκ) (prob_le _)
  rwa [zero_mul, add_zero] at h

theorem famsOnSquare25 : square.FamsOn 25 ((tab25.polyU ++ tab25.polyΦ).map Prod.fst) rows25 :=
  Prob.famsOn_of_check (τ := tab25) (U := rows25) (w := [3, 1, 1, 1, 1, 3, 1])
    (h := 3) (C := cone25) (D := 1)
    (A := [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem famsOnSquare26 : square.FamsOn 26 ((tab26.polyU ++ tab26.polyΦ).map Prod.fst) rows26 :=
  Prob.famsOn_of_check (τ := tab26) (U := rows26) (w := [1, 1, 2, 3, 1, 2, 1])
    (h := 3) (C := cone26) (D := 1)
    (A := [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem famsOn31 :
    square.FamsOn 31 ((tab25.polyU ++ tab25.polyΦ).map Prod.fst) rows25 :=
  Prob.famsOn_of_check (τ := tab25) (U := rows25) (w := [3, 1, 1, 1, 1, 3, 1])
    (h := 3) (C := cone25) (D := 1)
    (A := [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every label of the sector 31 of `square` has a value. -/
theorem fine31 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : square.Fine d t 31 :=
  famsOn31.fams.fine hd ht

theorem famsOn32 :
    square.FamsOn 32 ((tab26.polyU ++ tab26.polyΦ).map Prod.fst) rows26 :=
  Prob.famsOn_of_check (τ := tab26) (U := rows26) (w := [1, 1, 2, 3, 1, 2, 1])
    (h := 3) (C := cone26) (D := 1)
    (A := [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every label of the sector 32 of `square` has a value. -/
theorem fine32 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : square.Fine d t 32 :=
  famsOn32.fams.fine hd ht

/-- The sets of lines of the labels, with certificates that they span the loop momenta. The momenta
do not change. -/
def squarePerms : List Perm := [
  ⟨25, 31, [(0, 0), (1, 1), (2, 2), (5, 5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])⟩,
  ⟨25, 31, [(0, 0), (1, 1), (2, 2), (3, 3), (5, 5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
  [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0, 0, 1, 0], [0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0]], [[0, 0, 0, 1, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]])⟩,
  ⟨25, 31, [(1, 1), (2, 2), (3, 3), (5, 5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]])⟩,
  ⟨25, 31, [(0, 0), (4, 4), (5, 5), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]])⟩,
  ⟨25, 31, [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
  [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]])⟩,
  ⟨25, 31, [(3, 3), (4, 4), (5, 5), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]])⟩,
  ⟨25, 31, [(0, 0), (4, 4), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0,
  1, 0], [0, 0, 1]])⟩,
  ⟨25, 31, [(0, 0), (3, 3), (4, 4), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
  [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])⟩,
  ⟨25, 31, [(3, 3), (4, 4), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0,
  1, 0], [0, 0, 1]])⟩,
  ⟨26, 32, [(1, 1), (2, 2), (3, 3), (5, 5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]])⟩,
  ⟨26, 32, [(1, 1), (3, 3), (5, 5), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
  1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]])⟩,
  ⟨26, 32, [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
  [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1]], [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]])⟩]

/-- The label `κ` of the sector 25 or 26 has no numerators, and its lines occur in
`squarePerms`. -/
def squareFits (κ : ℕ) : Bool :=
  squarePerms.any fun r => decide (κ / 16 ^ 9 = r.k) && r.fits square κ (κ + 6 * 16 ^ 9)

/-- **A label without numerators has the same value with squares as numerators.** -/
theorem value_square {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) {κ : ℕ}
    (h : squareFits κ = true) : prob.value d t κ = square.value d t (κ + 6 * 16 ^ 9) := by
  obtain ⟨r, hr, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 : ∀ r ∈ squarePerms, r.ok square = true ∧ (r.k = 25 ∨ r.k = 26) ∧ r.k' = r.k + 6 := by
    decide +kernel
  obtain ⟨h4, h5, h6⟩ := h3 r hr
  have h7 : (κ + 6 * 16 ^ 9) / 16 ^ 9 = r.k' := by
    rw [Nat.add_mul_div_right _ _ (by positivity), h1, h6]
  rw [← value_square_prob d t (κ := κ) (by omega)]
  refine Perm.value_eq h4 h0 ht.le ?_ ?_ h1 h7 h2
  · rcases h5 with h5 | h5 <;> rw [h5]
    exacts [famsOnSquare25.fams.fine hd ht, famsOnSquare26.fams.fine hd ht]
  · rcases h5 with h5 | h5 <;> rw [h6, h5]
    exacts [fine31 hd ht, fine32 hd ht]

end QED.FourLoop.SetThree.Num

end
