/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassLink00113
public import QED.FourLoop.SetOneD.ElectronMassLink00131
public import QED.FourLoop.SetOneD.ElectronMassLink00311
public import QED.FourLoop.SetOneD.ElectronMassLink01013
public import QED.FourLoop.SetOneD.ElectronMassLink01031
public import QED.FourLoop.SetOneD.ElectronMassLink01103
public import QED.FourLoop.SetOneD.ElectronMassLink01130
public import QED.FourLoop.SetOneD.ElectronMassLink01301
public import QED.FourLoop.SetOneD.ElectronMassLink01310
public import QED.FourLoop.SetOneD.ElectronMassLink03011
public import QED.FourLoop.SetOneD.ElectronMassLink03101
public import QED.FourLoop.SetOneD.ElectronMassLink03110

/-!
# The tables of the 12 words with one photon and one mass insertion

`oneTable l` is the table of the word `l`. For every word of `loopWords 1 1` it has two terms
(`oneTable_two`), and its term 0 is the word (`oneTable_link`). These are the fields `two` and
`link` of `Copies.OneTables oneTable`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron

/-- The words and their tables. -/
def oneTables : List (List ℕ × Data) := [
  (M00113.word.map massCode, M00113.data),
  (M00131.word.map massCode, M00131.data),
  (M00311.word.map massCode, M00311.data),
  (M01013.word.map massCode, M01013.data),
  (M01031.word.map massCode, M01031.data),
  (M01103.word.map massCode, M01103.data),
  (M01130.word.map massCode, M01130.data),
  (M01301.word.map massCode, M01301.data),
  (M01310.word.map massCode, M01310.data),
  (M03011.word.map massCode, M03011.data),
  (M03101.word.map massCode, M03101.data),
  (M03110.word.map massCode, M03110.data)]

/-- The table of a word with one photon and one mass insertion. -/
def oneTable (l : List (Letter 1)) : Data :=
  (oneTables.lookup (l.map massCode)).getD ⟨[], [], [], []⟩

theorem oneTable_two : ∀ l ∈ loopWords 1 1, (oneTable l).terms.length = 2 := by decide +kernel

theorem oneWords : ∀ l ∈ loopWords 1 1, l ∈ [
    M00113.word, M00131.word, M00311.word, M01013.word, M01031.word, M01103.word,
    M01130.word, M01301.word, M01310.word, M03011.word, M03101.word, M03110.word] := by
  decide +kernel

/-- **Term 0 of the table of a word is the word.** -/
theorem oneTable_link : ∀ l ∈ loopWords 1 1, Copies.LinkOne (oneTable l) l := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact M00113.linkOne
  · exact M00131.linkOne
  · exact M00311.linkOne
  · exact M01013.linkOne
  · exact M01031.linkOne
  · exact M01103.linkOne
  · exact M01130.linkOne
  · exact M01301.linkOne
  · exact M01310.linkOne
  · exact M03011.linkOne
  · exact M03101.linkOne
  · exact M03110.linkOne

end QED.FourLoop.QuenchedLoop.Electron
end
