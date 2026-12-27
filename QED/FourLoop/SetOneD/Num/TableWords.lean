/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Table00113
public import QED.FourLoop.SetOneD.Num.Table00131
public import QED.FourLoop.SetOneD.Num.Table00311
public import QED.FourLoop.SetOneD.Num.Table01013
public import QED.FourLoop.SetOneD.Num.Table01031
public import QED.FourLoop.SetOneD.Num.Table01103
public import QED.FourLoop.SetOneD.Num.Table01130
public import QED.FourLoop.SetOneD.Num.Table01301
public import QED.FourLoop.SetOneD.Num.Table01310
public import QED.FourLoop.SetOneD.Num.Table03011
public import QED.FourLoop.SetOneD.Num.Table03101
public import QED.FourLoop.SetOneD.Num.Table03110
public import QED.FourLoop.SetOneD.Num.Statement

/-!
# The tables of the 12 words with one photon and one mass insertion in `d` dimensions

`oneTableD l` is the table of the word `l` with traces in `d` dimensions.

* `massTablesAtFour`: at `d = 4` its density is the one of `oneTable l`, as a whole and for each of
  the two terms.
* `oneTableD_sets`: the conditions `Fan.SetsOK` hold, with the radius `1 / 6` in `d` and the margin
  `1 / 34`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

/-- The words and their tables with traces in `d` dimensions. -/
def oneTablesD : List (List ℕ × Data) := [
  (M00113.word.map massCode, InD.D00113.data),
  (M00131.word.map massCode, InD.D00131.data),
  (M00311.word.map massCode, InD.D00311.data),
  (M01013.word.map massCode, InD.D01013.data),
  (M01031.word.map massCode, InD.D01031.data),
  (M01103.word.map massCode, InD.D01103.data),
  (M01130.word.map massCode, InD.D01130.data),
  (M01301.word.map massCode, InD.D01301.data),
  (M01310.word.map massCode, InD.D01310.data),
  (M03011.word.map massCode, InD.D03011.data),
  (M03101.word.map massCode, InD.D03101.data),
  (M03110.word.map massCode, InD.D03110.data)]

/-- **The table of a word with one photon and one mass insertion in `d` dimensions.** -/
def oneTableD (l : List (Letter 1)) : Data :=
  (oneTablesD.lookup (l.map massCode)).getD ⟨[], [], [], []⟩

/-- **At `d = 4` the tables have the values of the tables `oneTable`.** -/
theorem massTablesAtFour : MassTablesAtFour oneTableD := by
  intro l hl n α
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨InD.D00113.four α, InD.D00113.four_only 0 α, InD.D00113.four_only 1 α⟩
  · exact ⟨InD.D00131.four α, InD.D00131.four_only 0 α, InD.D00131.four_only 1 α⟩
  · exact ⟨InD.D00311.four α, InD.D00311.four_only 0 α, InD.D00311.four_only 1 α⟩
  · exact ⟨InD.D01013.four α, InD.D01013.four_only 0 α, InD.D01013.four_only 1 α⟩
  · exact ⟨InD.D01031.four α, InD.D01031.four_only 0 α, InD.D01031.four_only 1 α⟩
  · exact ⟨InD.D01103.four α, InD.D01103.four_only 0 α, InD.D01103.four_only 1 α⟩
  · exact ⟨InD.D01130.four α, InD.D01130.four_only 0 α, InD.D01130.four_only 1 α⟩
  · exact ⟨InD.D01301.four α, InD.D01301.four_only 0 α, InD.D01301.four_only 1 α⟩
  · exact ⟨InD.D01310.four α, InD.D01310.four_only 0 α, InD.D01310.four_only 1 α⟩
  · exact ⟨InD.D03011.four α, InD.D03011.four_only 0 α, InD.D03011.four_only 1 α⟩
  · exact ⟨InD.D03101.four α, InD.D03101.four_only 0 α, InD.D03101.four_only 1 α⟩
  · exact ⟨InD.D03110.four α, InD.D03110.four_only 0 α, InD.D03110.four_only 1 α⟩

/-- **The tables satisfy the conditions**, for `d` in the disc of radius `1 / 6` around `4`. -/
theorem oneTableD_sets : ∀ l ∈ loopWords 1 1, ∃ R, Fan.SetsOK 6 1 6 1 34 (oneTableD l) R := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, InD.D00113.setsOK⟩
  · exact ⟨_, InD.D00131.setsOK⟩
  · exact ⟨_, InD.D00311.setsOK⟩
  · exact ⟨_, InD.D01013.setsOK⟩
  · exact ⟨_, InD.D01031.setsOK⟩
  · exact ⟨_, InD.D01103.setsOK⟩
  · exact ⟨_, InD.D01130.setsOK⟩
  · exact ⟨_, InD.D01301.setsOK⟩
  · exact ⟨_, InD.D01310.setsOK⟩
  · exact ⟨_, InD.D03011.setsOK⟩
  · exact ⟨_, InD.D03101.setsOK⟩
  · exact ⟨_, InD.D03110.setsOK⟩

end QED.FourLoop.QuenchedLoop.Num
end
