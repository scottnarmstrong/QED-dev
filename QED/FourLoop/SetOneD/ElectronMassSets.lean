/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTables
public import QED.FourLoop.SetOneD.ElectronMassTable00113Check
public import QED.FourLoop.SetOneD.ElectronMassTable00131Check
public import QED.FourLoop.SetOneD.ElectronMassTable00311Check
public import QED.FourLoop.SetOneD.ElectronMassTable01013Check
public import QED.FourLoop.SetOneD.ElectronMassTable01031Check
public import QED.FourLoop.SetOneD.ElectronMassTable01103Check
public import QED.FourLoop.SetOneD.ElectronMassTable01130Check
public import QED.FourLoop.SetOneD.ElectronMassTable01301Check
public import QED.FourLoop.SetOneD.ElectronMassTable01310Check
public import QED.FourLoop.SetOneD.ElectronMassTable03011Check
public import QED.FourLoop.SetOneD.ElectronMassTable03101Check
public import QED.FourLoop.SetOneD.ElectronMassTable03110Check

/-!
# The conditions on the 12 tables with one photon and one mass insertion

`oneTable_sets`: for every word of `loopWords 1 1` the table `oneTable l` satisfies `Fan.SetsOK`
with six parameters of lines, radius `1 / 6` in `d` and margin `1 / 34`. This is the field `sets` of
`Copies.OneTables oneTable`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron

/-- **The tables of the words with one photon and one mass insertion satisfy the conditions.** -/
theorem oneTable_sets : ∀ l ∈ loopWords 1 1, ∃ R, Fan.SetsOK 6 1 6 1 34 (oneTable l) R := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, M00113.setsOK⟩
  · exact ⟨_, M00131.setsOK⟩
  · exact ⟨_, M00311.setsOK⟩
  · exact ⟨_, M01013.setsOK⟩
  · exact ⟨_, M01031.setsOK⟩
  · exact ⟨_, M01103.setsOK⟩
  · exact ⟨_, M01130.setsOK⟩
  · exact ⟨_, M01301.setsOK⟩
  · exact ⟨_, M01310.setsOK⟩
  · exact ⟨_, M03011.setsOK⟩
  · exact ⟨_, M03101.setsOK⟩
  · exact ⟨_, M03110.setsOK⟩

end QED.FourLoop.QuenchedLoop.Electron
