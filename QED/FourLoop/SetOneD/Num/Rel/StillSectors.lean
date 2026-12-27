/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
# The sectors at rest

The sectors 0, 2, 4, 7, 11, 17, 27 have no external momentum in their lines. `stillProb` is the
problem with external square `0`; its sectors have the numbers of `sectors`, and the numbers that
do not occur stand for the sector 0. `still_relation_of_check`: a certificate for `stillProb` is a
relation between values at rest.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

/-- The numbers of the sectors at rest, with `0` for the numbers that do not occur. -/
def stillNumbers : List ℕ := (List.range 28).map fun k =>
  if k ∈ [2, 4, 7, 11, 17, 27] then k else 0

/-- **The problem with external square `0`.** -/
def stillProb : Prob := ⟨3, 0, 0, stillNumbers.map prob.sec⟩

/-- The sectors at rest. -/
def stillSectors : List Sector := stillNumbers.map fun k => sectors.getD k ⟨0, [], []⟩

theorem stillProb_sq {t : ℝ} : stillProb.sq t = 0 := by simp [Prob.sq, stillProb]

theorem same_still : Same stillProb stillSectors := by
  constructor <;> decide +kernel

theorem stillFine0 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 0 :=
  Prob.fine_of_ok (τ := tab0) (U := rows0) (w := [5, 5, 5])
    (h := 4) (C := cone0) (D := -1)
    (A := [[0, 0, -1], [0, -1, 0], [-1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine2 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 2 :=
  Prob.fine_of_ok (τ := tab2) (U := rows2) (w := [8, 8, 12, 12])
    (h := 11) (C := cone2) (D := -1)
    (A := [[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, -1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine4 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 4 :=
  Prob.fine_of_ok (τ := tab4) (U := rows4) (w := [7, 14, 10, 10])
    (h := 11) (C := cone4) (D := -1)
    (A := [[-1, 0, 0, 0], [0, 0, -1, 0], [0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine7 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 7 :=
  Prob.fine_of_ok (τ := tab7) (U := rows7) (w := [16, 16, 16, 16])
    (h := 17) (C := cone7) (D := -1)
    (A := [[-1, -1, -1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine11 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 11 :=
  Prob.fine_of_ok (τ := tab11) (U := rows11) (w := [16, 16, 24, 20, 24])
    (h := 27) (C := cone11) (D := -1)
    (A := [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine17 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 17 :=
  Prob.fine_of_ok (τ := tab17) (U := rows17) (w := [16, 27, 27, 27, 27])
    (h := 33) (C := cone17) (D := -1)
    (A := [[-1, 0, 0, 0, 0], [0, 0, -1, 0, 0], [0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine27 {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t 27 :=
  Prob.fine_of_ok (τ := tab27) (U := rows27) (w := [30, 30, 44, 44, 44, 44])
    (h := 63) (C := cone27) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht
    stillProb_sq.ge

theorem stillFine {d t : ℝ} (hd : Irr d) (ht : 0 < t) :
    ∀ k < stillProb.secs.length, stillProb.Fine d t k := by
  intro k hk
  have hk' : k < 28 := hk
  have h0 := stillFine0 hd ht
  interval_cases k
  · exact h0
  · exact h0
  · exact stillFine2 hd ht
  · exact h0
  · exact stillFine4 hd ht
  · exact h0
  · exact h0
  · exact stillFine7 hd ht
  · exact h0
  · exact h0
  · exact h0
  · exact stillFine11 hd ht
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact stillFine17 hd ht
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact stillFine27 hd ht

/-- **All labels of the sectors at rest have values.** -/
theorem stillProb_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : stillProb.Good d s where
  pos := by have := hd.1; linarith
  irr := irr_of_mem hd
  nonneg := hs.le
  le k := by
    by_cases hk : k < 28
    · have h : ∀ k < 28, (stillProb.sec k).N + (stillProb.sec k).M ≤ 9 := by decide +kernel
      exact h k hk
    · have h : stillProb.secs.length = 28 := rfl
      rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  fine := stillFine (irr_of_mem hd) hs

/-- **A certificate for the sectors at rest is a relation between values at rest.** -/
theorem still_relation_of_check {W D : ℕ} {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp stillProb)} (hE : ∀ p ∈ E, Proper stillSectors p.1)
    (hc : check W D T E l = true) : Expands (fun _ _ => 0) (combOf stillSectors true E) :=
  expands_of_check same_still (fun _ _ => stillProb_sq)
    (fun _ hd _ hs => stillProb_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.Rel
