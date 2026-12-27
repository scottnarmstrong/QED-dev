/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.SectorsTwo

/-!
# The sectors of the words with one photon

`RelTwoWords`: the eight sectors with two loop momenta (0 to 7), and the lines of the words with the
scalar products that occur in the words (8 to 12). `RelTwoRest`: the same at rest, that is the lines
at rest (0), two tadpoles (1), and the lines at rest with the scalar products of the words (2). The
numerators are the doubled scalar products `2 p i · p j`. `prob_good`: all labels have values.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.RelTwoWords

/-- **The sectors.** The second variable is the square of the external momentum. -/
def prob : Prob := ⟨2, 0, 1, [⟨3, 2, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩,
  ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1,
  0]⟩, ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨5, 0, [⟨0, 0, [1, 0, 0],
  [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, 0], [1,
  -1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩]⟩, ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1,
  -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0,
  0], [0, 1, 0]⟩]⟩, ⟨2, 3, [⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2,
  0, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩, ⟨3, 2, [⟨0, 0,
  [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, -1], [1, -1, -1]⟩, ⟨0, 0,
  [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨3, 2, [⟨1, 0, [0, 1, -1], [0, 1, -1]⟩,
  ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0,
  [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨4, 1, [⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, 0, -1], [1, 0, -1]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩]⟩,
  ⟨4, 5, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1,
  0]⟩, ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩,
  ⟨0, 0, [0, 2, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩, ⟨4,
  5, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩, ⟨0,
  0, [0, 2, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩, ⟨5, 4,
  [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1,
  0, [1, -1, 0], [1, -1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0, 0], [1, 0, 0]⟩, ⟨0, 0,
  [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0, [0, 2, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨5, 4, [⟨0,
  0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0,
  [1, -1, 0], [1, -1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0,
  [0, 2, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩, ⟨5, 4, [⟨0,
  0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0,
  [1, -1, 0], [1, -1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0, 0], [1, 0, 0]⟩, ⟨0, 0,
  [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩]⟩

/-- The sectors as lines and scalar products. -/
def sectors : List Sector := [⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1, -1, 0])], [(0, 2), (1,
  2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0])], [(0, 2)]⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0]), (1, [1, -1, 1])], []⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 1])], [(0, 1)]⟩, ⟨2, [(1, [0, 1,
  0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1,
  -1, -1])], [(0, 1), (0, 2)]⟩, ⟨2, [(1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1),
  (0, 2)]⟩, ⟨2, [(1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, 0, -1]), (1, [1, 0, 0])], [(0, 1)]⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0])], [(0, 0), (0, 1), (1, 1), (0,
  2), (1, 2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 1])], [(0, 0),
  (0, 1), (1, 1), (0, 2), (1, 2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1,
  -1, 0]), (1, [1, -1, 1])], [(0, 0), (0, 1), (1, 1), (0, 2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1,
  -1]), (1, [0, 1, 0]), (1, [1, -1, 0]), (1, [1, -1, 1])], [(0, 1), (1, 1), (0, 2), (1, 2)]⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0]), (1, [1, -1, 1])], [(0, 0),
  (0, 1), (0, 2), (1, 2)]⟩]

theorem prob_sq {t : ℝ} : prob.sq t = t := by simp [Prob.sq, prob]

theorem fams0 : prob.Fams 0 :=
  Prob.fams_of_ok (τ := RelTwo.tab0) (U := RelTwo.rows0) (w := [5, 8, 8])
    (h := 8) (C := RelTwo.cone0) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams1 : prob.Fams 1 :=
  Prob.fams_of_ok (τ := RelTwo.tab1) (U := RelTwo.rows1) (w := [9, 10, 10, 14])
    (h := 16) (C := RelTwo.cone1) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams2 : prob.Fams 2 :=
  Prob.fams_of_ok (τ := RelTwo.tab2) (U := RelTwo.rows2) (w := [14, 17, 17, 17, 17])
    (h := 30) (C := RelTwo.cone2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams3 : prob.Fams 3 :=
  Prob.fams_of_ok (τ := RelTwo.tab3) (U := RelTwo.rows3) (w := [9, 10, 10, 14])
    (h := 16) (C := RelTwo.cone3) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams4 : prob.Fams 4 :=
  Prob.fams_of_ok (τ := RelTwo.tab4) (U := RelTwo.rows4) (w := [4, 4])
    (h := 3) (C := RelTwo.cone4) (D := -1)
    (A := [[0, -1], [-1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams5 : prob.Fams 5 :=
  Prob.fams_of_ok (τ := RelTwo.tab5) (U := RelTwo.rows5) (w := [5, 8, 8])
    (h := 8) (C := RelTwo.cone5) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams6 : prob.Fams 6 :=
  Prob.fams_of_ok (τ := RelTwo.tab6) (U := RelTwo.rows6) (w := [5, 5, 9])
    (h := 7) (C := RelTwo.cone6) (D := -1)
    (A := [[0, 0, -1], [-1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams7 : prob.Fams 7 :=
  Prob.fams_of_ok (τ := RelTwo.tab7) (U := RelTwo.rows7) (w := [11, 11, 11, 11])
    (h := 16) (C := RelTwo.cone7) (D := -1)
    (A := [[0, 0, -1, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams8 : prob.Fams 8 :=
  Prob.fams_of_ok (τ := RelTwo.tab1) (U := RelTwo.rows1) (w := [9, 10, 10, 14])
    (h := 16) (C := RelTwo.cone1) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams9 : prob.Fams 9 :=
  Prob.fams_of_ok (τ := RelTwo.tab3) (U := RelTwo.rows3) (w := [9, 10, 10, 14])
    (h := 16) (C := RelTwo.cone3) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams10 : prob.Fams 10 :=
  Prob.fams_of_ok (τ := RelTwo.tab2) (U := RelTwo.rows2) (w := [14, 17, 17, 17, 17])
    (h := 30) (C := RelTwo.cone2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams11 : prob.Fams 11 :=
  Prob.fams_of_ok (τ := RelTwo.tab2) (U := RelTwo.rows2) (w := [14, 17, 17, 17, 17])
    (h := 30) (C := RelTwo.cone2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem fams12 : prob.Fams 12 :=
  Prob.fams_of_ok (τ := RelTwo.tab2) (U := RelTwo.rows2) (w := [14, 17, 17, 17, 17])
    (h := 30) (C := RelTwo.cone2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < 13 := hk
  interval_cases k
  · exact fams0
  · exact fams1
  · exact fams2
  · exact fams3
  · exact fams4
  · exact fams5
  · exact fams6
  · exact fams7
  · exact fams8
  · exact fams9
  · exact fams10
  · exact fams11
  · exact fams12

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < 13
  · have h : ∀ k < 13, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = 13 := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

/-- **A certificate for the sectors is a relation of the statement.** -/
theorem relation_of_check {W D : ℕ} {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp prob)} (hE : ∀ p ∈ E, Rel.Proper sectors p.1) (hc : check W D T E l = true) :
    Expands (fun _ _ => 0) (Rel.combOf sectors false E) :=
  Rel.expands_of_check same_sectors (fun _ _ => by simp [prob_sq])
    (fun _ hd _ hs => prob_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.RelTwoWords

namespace QED.FourLoop.QuenchedLoop.Num.RelTwoRest

/-- **The sectors at rest.** -/
def prob : Prob := ⟨2, 0, 0, [⟨3, 0, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩]⟩, ⟨2, 1, [⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 0], [1, 0,
  0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩]⟩, ⟨3, 3, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0,
  1, 0]⟩, ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1,
  0]⟩, ⟨0, 0, [0, 2, 0], [0, 1, 0]⟩]⟩]⟩

/-- The sectors as lines and scalar products. -/
def sectors : List Sector := [⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1, -1, 0])], []⟩, ⟨2, [(1,
  [0, 1, 0]), (1, [1, 0, 0])], [(0, 1)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1, -1, 0])],
  [(0, 0), (0, 1), (1, 1)]⟩]

theorem prob_sq {t : ℝ} : prob.sq t = 0 := by simp [Prob.sq, prob]

theorem fams0 : prob.Fams 0 :=
  Prob.fams_of_ok (τ := RelTwo.tab0) (U := RelTwo.rows0) (w := [5, 8, 8])
    (h := 8) (C := RelTwo.cone0) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ _ => prob_sq ▸ le_rfl

theorem fams1 : prob.Fams 1 :=
  Prob.fams_of_ok (τ := RelTwo.tab4) (U := RelTwo.rows4) (w := [4, 4])
    (h := 3) (C := RelTwo.cone4) (D := -1)
    (A := [[0, -1], [-1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ _ => prob_sq ▸ le_rfl

theorem fams2 : prob.Fams 2 :=
  Prob.fams_of_ok (τ := RelTwo.tab0) (U := RelTwo.rows0) (w := [5, 8, 8])
    (h := 8) (C := RelTwo.cone0) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ _ => prob_sq ▸ le_rfl

theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < 3 := hk
  interval_cases k
  · exact fams0
  · exact fams1
  · exact fams2

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < 3
  · have h : ∀ k < 3, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = 3 := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

/-- **A certificate for the sectors is a relation of the statement.** -/
theorem relation_of_check {W D : ℕ} {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp prob)} (hE : ∀ p ∈ E, Rel.Proper sectors p.1) (hc : check W D T E l = true) :
    Expands (fun _ _ => 0) (Rel.combOf sectors true E) :=
  Rel.expands_of_check same_sectors (fun _ _ => by simp [prob_sq])
    (fun _ hd _ hs => prob_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.RelTwoRest
