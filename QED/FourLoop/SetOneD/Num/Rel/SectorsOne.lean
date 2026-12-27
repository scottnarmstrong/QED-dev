/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
# The sectors with one loop momentum

The two sectors with one loop momentum and the common rows of their polynomials. `prob_good`: all
labels of these sectors have values.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.RelOne

/-- **The sectors.** The second variable is the square of the external momentum. -/
def prob : Prob := ⟨1, 0, 1, [⟨2, 0, [⟨1, 0, [1, -1], [1, -1]⟩, ⟨1, 0, [1, 0], [1, 0]⟩]⟩, ⟨1, 1,
  [⟨1, 0, [1, 0], [1, 0]⟩, ⟨0, 0, [2, 0], [0, 1]⟩]⟩]⟩

/-- The sectors as lines and scalar products. -/
def sectors : List Sector := [⟨1, [(1, [1, -1]), (1, [1, 0])], []⟩, ⟨1, [(1, [1, 0])], [(0, 1)]⟩]

theorem prob_sq {t : ℝ} : prob.sq t = t := by simp [Prob.sq, prob]

/-- The polynomials of the sector 0. -/
def tab0 : Tab := ⟨[([0, 1], 1), ([1, 0], 1)], [([0, 2], 1, 0), ([1, 1], 2, 1), ([2, 0], 1, 0)]⟩

/-- The rows of the sector 0. -/
def rows0 : List (List ℤ) := [[-1, -1, 2], [0, 1, 0], [1, 0, 0], [1, 1, -1]]

/-- The completeness of the rows of the sector 0. -/
def cone0 : List (List ℤ × List (List ℤ)) := [([1, 1, -1], [[0, 1, 1], [1, 0, 1]])]

/-- The sector 0, two lines, has common rows for all positive values of the parameter. -/
theorem fams0 : prob.Fams 0 :=
  Prob.fams_of_ok (τ := tab0) (U := rows0) (w := [4, 4])
    (h := 5) (C := cone0) (D := 1)
    (A := [[1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 1. -/
def tab1 : Tab := ⟨[([1], 1)], [([2], 1, 0)]⟩

/-- The rows of the sector 1. -/
def rows1 : List (List ℤ) := [[1, -1], [-1, 2], [1, 0]]

/-- The completeness of the rows of the sector 1. -/
def cone1 : List (List ℤ × List (List ℤ)) := [([1, -1], [[1, 1]])]

/-- The sector 1, one line, has common rows for all positive values of the parameter. -/
theorem fams1 : prob.Fams 1 :=
  Prob.fams_of_ok (τ := tab1) (U := rows1) (w := [3])
    (h := 2) (C := cone1) (D := 1)
    (A := [[1]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < 2 := hk
  interval_cases k
  · exact fams0
  · exact fams1

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < 2
  · have h : ∀ k < 2, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = 2 := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

end QED.FourLoop.QuenchedLoop.Num.RelOne
end
