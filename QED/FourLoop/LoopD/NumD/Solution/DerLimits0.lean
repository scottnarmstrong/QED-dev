/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Values
public import QED.FourLoop.LoopD.NumD.Solution.Derivs

/-!
# The relations of the derivatives tend to zero, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ}

theorem D.lim0 : ((D.rel 0).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d0_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim1 : ((D.rel 1).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d1_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim2 : ((D.rel 2).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d2_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim3 : ((D.rel 3).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d3_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim4 : ((D.rel 4).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d4_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim5 : ((D.rel 5).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d5_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim6 : ((D.rel 6).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d6_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim7 : ((D.rel 7).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d7_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim8 : ((D.rel 8).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d8_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim9 : ((D.rel 9).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d9_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim10 : ((D.rel 10).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d10_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim11 : ((D.rel 11).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d11_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim12 : ((D.rel 12).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d12_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim13 : ((D.rel 13).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d13_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim14 : ((D.rel 14).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d14_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim15 : ((D.rel 15).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d15_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim16 : ((D.rel 16).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d16_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim17 : ((D.rel 17).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d17_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim18 : ((D.rel 18).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d18_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim19 : ((D.rel 19).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d19_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim20 : ((D.rel 20).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d20_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim21 : ((D.rel 21).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d21_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim22 : ((D.rel 22).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d22_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim23 : ((D.rel 23).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d23_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim24 : ((D.rel 24).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d24_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim25 : ((D.rel 25).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d25_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim26 : ((D.rel 26).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d26_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim27 : ((D.rel 27).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d27_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim28 : ((D.rel 28).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d28_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim29 : ((D.rel 29).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d29_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim30 : ((D.rel 30).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d30_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim31 : ((D.rel 31).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d31_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim32 : ((D.rel 32).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d32_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim33 : ((D.rel 33).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d33_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim34 : ((D.rel 34).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d34_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim35 : ((D.rel 35).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d35_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim36 : ((D.rel 36).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d36_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim37 : ((D.rel 37).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d37_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim38 : ((D.rel 38).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d38_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim39 : ((D.rel 39).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d39_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim40 : ((D.rel 40).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d40_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim41 : ((D.rel 41).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d41_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim42 : ((D.rel 42).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d42_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim43 : ((D.rel 43).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d43_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim44 : ((D.rel 44).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d44_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim45 : ((D.rel 45).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d45_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim46 : ((D.rel 46).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d46_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim47 : ((D.rel 47).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d47_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim48 : ((D.rel 48).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d48_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim49 : ((D.rel 49).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d49_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim50 : ((D.rel 50).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d50_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim51 : ((D.rel 51).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d51_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim52 : ((D.rel 52).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d52_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim53 : ((D.rel 53).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d53_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim54 : ((D.rel 54).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d54_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim55 : ((D.rel 55).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d55_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim56 : ((D.rel 56).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d56_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim57 : ((D.rel 57).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d57_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim58 : ((D.rel 58).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d58_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim59 : ((D.rel 59).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d59_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim60 : ((D.rel 60).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d60_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim61 : ((D.rel 61).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d61_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim62 : ((D.rel 62).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d62_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim63 : ((D.rel 63).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d63_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim64 : ((D.rel 64).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d64_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim65 : ((D.rel 65).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d65_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim66 : ((D.rel 66).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d66_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim67 : ((D.rel 67).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d67_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim68 : ((D.rel 68).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d68_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim69 : ((D.rel 69).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d69_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim70 : ((D.rel 70).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d70_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim71 : ((D.rel 71).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d71_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim72 : ((D.rel 72).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d72_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim73 : ((D.rel 73).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d73_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim74 : ((D.rel 74).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d74_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim75 : ((D.rel 75).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d75_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim76 : ((D.rel 76).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d76_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem P.lim : ((P.rel 0).form P.col).Vanishes bad W :=
  GroupData.relVanishes_ord_of System2.p628_vanishes (by decide +kernel) rfl
    (labels_spec (by decide +kernel))

end QED.FourLoop.LoopD.NumD.Solution
