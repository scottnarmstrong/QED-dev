/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableShape
public import QED.FourLoop.SetOneD.Num.TableWords
public import QED.FourLoop.SetOneD.ElectronSum

/-!
# The shape of the tables

The condition `shapeOK` holds for the eight tables with two photons (`twoShape`) and for the twelve
tables with one photon and one mass insertion in `d` dimensions (`oneShape`).
-/

@[expose] public section

open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

theorem shape_00113 : shapeOK 6 2 14 16 InD.D00113.data = true := by
  decide +kernel

theorem shape_00131 : shapeOK 6 2 14 16 InD.D00131.data = true := by
  decide +kernel

theorem shape_00311 : shapeOK 6 2 14 16 InD.D00311.data = true := by
  decide +kernel

theorem shape_01013 : shapeOK 6 2 14 16 InD.D01013.data = true := by
  decide +kernel

theorem shape_01031 : shapeOK 6 2 14 16 InD.D01031.data = true := by
  decide +kernel

theorem shape_01103 : shapeOK 6 2 14 16 InD.D01103.data = true := by
  decide +kernel

theorem shape_01130 : shapeOK 6 2 14 16 InD.D01130.data = true := by
  decide +kernel

theorem shape_01301 : shapeOK 6 2 14 16 InD.D01301.data = true := by
  decide +kernel

theorem shape_01310 : shapeOK 6 2 14 16 InD.D01310.data = true := by
  decide +kernel

theorem shape_03011 : shapeOK 6 2 14 16 InD.D03011.data = true := by
  decide +kernel

theorem shape_03101 : shapeOK 6 2 14 16 InD.D03101.data = true := by
  decide +kernel

theorem shape_03110 : shapeOK 6 2 14 16 InD.D03110.data = true := by
  decide +kernel

theorem shape_001122 : shapeOK 8 3 27 29 W001122.data = true := by
  decide +kernel

theorem shape_001212 : shapeOK 8 3 27 29 W001212.data = true := by
  decide +kernel

theorem shape_001221 : shapeOK 8 3 27 29 W001221.data = true := by
  decide +kernel

theorem shape_010122 : shapeOK 8 3 27 29 W010122.data = true := by
  decide +kernel

theorem shape_010212 : shapeOK 8 3 27 29 W010212.data = true := by
  decide +kernel

theorem shape_011022 : shapeOK 8 3 27 29 W011022.data = true := by
  decide +kernel

theorem shape_012012 : shapeOK 8 3 27 29 W012012.data = true := by
  decide +kernel

theorem shape_012021 : shapeOK 8 3 27 29 W012021.data = true := by
  decide +kernel

/-- **The tables with two photons.** -/
theorem twoShape (i : Fin 8) : shapeOK 8 3 27 29 (classTable i) = true := by
  fin_cases i
  · exact shape_001122
  · exact shape_001212
  · exact shape_001221
  · exact shape_010122
  · exact shape_010212
  · exact shape_011022
  · exact shape_012012
  · exact shape_012021

/-- **The tables with one photon** and one mass insertion. -/
theorem oneShape : ∀ l ∈ loopWords 1 1, shapeOK 6 2 14 16 (oneTableD l) = true := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shape_00113
  · exact shape_00131
  · exact shape_00311
  · exact shape_01013
  · exact shape_01031
  · exact shape_01103
  · exact shape_01130
  · exact shape_01301
  · exact shape_01310
  · exact shape_03011
  · exact shape_03101
  · exact shape_03110

end QED.FourLoop.QuenchedLoop.Num
end
