/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Values
public import QED.FourLoop.LoopD.NumD.Solution.Derivs

/-!
# The relations of the derivatives tend to zero, part 1
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ}

theorem D.lim77 : ((D.rel 77).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d77_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim78 : ((D.rel 78).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d78_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim79 : ((D.rel 79).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d79_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim80 : ((D.rel 80).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d80_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim81 : ((D.rel 81).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d81_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim82 : ((D.rel 82).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d82_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim83 : ((D.rel 83).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d83_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim84 : ((D.rel 84).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d84_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim85 : ((D.rel 85).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d85_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim86 : ((D.rel 86).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d86_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim87 : ((D.rel 87).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d87_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim88 : ((D.rel 88).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d88_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim89 : ((D.rel 89).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d89_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim90 : ((D.rel 90).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d90_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim91 : ((D.rel 91).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d91_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim92 : ((D.rel 92).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d92_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim93 : ((D.rel 93).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d93_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim94 : ((D.rel 94).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d94_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim95 : ((D.rel 95).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d95_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim96 : ((D.rel 96).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d96_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim97 : ((D.rel 97).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d97_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim98 : ((D.rel 98).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d98_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim99 : ((D.rel 99).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d99_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim100 : ((D.rel 100).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d100_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim101 : ((D.rel 101).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d101_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim102 : ((D.rel 102).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d102_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim103 : ((D.rel 103).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d103_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim104 : ((D.rel 104).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d104_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim105 : ((D.rel 105).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d105_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim106 : ((D.rel 106).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d106_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim107 : ((D.rel 107).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d107_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim108 : ((D.rel 108).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d108_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim109 : ((D.rel 109).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d109_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim110 : ((D.rel 110).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d110_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim111 : ((D.rel 111).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d111_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim112 : ((D.rel 112).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d112_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim113 : ((D.rel 113).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d113_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim114 : ((D.rel 114).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d114_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim115 : ((D.rel 115).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d115_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim116 : ((D.rel 116).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d116_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim117 : ((D.rel 117).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d117_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim118 : ((D.rel 118).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d118_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim119 : ((D.rel 119).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d119_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim120 : ((D.rel 120).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d120_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim121 : ((D.rel 121).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d121_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim122 : ((D.rel 122).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d122_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim123 : ((D.rel 123).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d123_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim124 : ((D.rel 124).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d124_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim125 : ((D.rel 125).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d125_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim126 : ((D.rel 126).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d126_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim127 : ((D.rel 127).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d127_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim128 : ((D.rel 128).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d128_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim129 : ((D.rel 129).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d129_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim130 : ((D.rel 130).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d130_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim131 : ((D.rel 131).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d131_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim132 : ((D.rel 132).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d132_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim133 : ((D.rel 133).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d133_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim134 : ((D.rel 134).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d134_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim135 : ((D.rel 135).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d135_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim136 : ((D.rel 136).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d136_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim137 : ((D.rel 137).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d137_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim138 : ((D.rel 138).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d138_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim139 : ((D.rel 139).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d139_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim140 : ((D.rel 140).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d140_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim141 : ((D.rel 141).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d141_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim142 : ((D.rel 142).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d142_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim143 : ((D.rel 143).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d143_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim144 : ((D.rel 144).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d144_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim145 : ((D.rel 145).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d145_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim146 : ((D.rel 146).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d146_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim147 : ((D.rel 147).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d147_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim148 : ((D.rel 148).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d148_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim149 : ((D.rel 149).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d149_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim150 : ((D.rel 150).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d150_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim151 : ((D.rel 151).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d151_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim152 : ((D.rel 152).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d152_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim153 : ((D.rel 153).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d153_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

end QED.FourLoop.LoopD.NumD.Solution
