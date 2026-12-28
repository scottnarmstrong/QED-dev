/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Values
public import QED.FourLoop.LoopD.NumD.Solution.Derivs

/-!
# The relations of the derivatives tend to zero, part 2
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ}

theorem D.lim154 : ((D.rel 154).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d154_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim155 : ((D.rel 155).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d155_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim156 : ((D.rel 156).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d156_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim157 : ((D.rel 157).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d157_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim158 : ((D.rel 158).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d158_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim159 : ((D.rel 159).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d159_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim160 : ((D.rel 160).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d160_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim161 : ((D.rel 161).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d161_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim162 : ((D.rel 162).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d162_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim163 : ((D.rel 163).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d163_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim164 : ((D.rel 164).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d164_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim165 : ((D.rel 165).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d165_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim166 : ((D.rel 166).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d166_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim167 : ((D.rel 167).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d167_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim168 : ((D.rel 168).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d168_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim169 : ((D.rel 169).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d169_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim170 : ((D.rel 170).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d170_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim171 : ((D.rel 171).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d171_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim172 : ((D.rel 172).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d172_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim173 : ((D.rel 173).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d173_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim174 : ((D.rel 174).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d174_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim175 : ((D.rel 175).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d175_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim176 : ((D.rel 176).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d176_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim177 : ((D.rel 177).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d177_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim178 : ((D.rel 178).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d178_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim179 : ((D.rel 179).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d179_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim180 : ((D.rel 180).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d180_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim181 : ((D.rel 181).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d181_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim182 : ((D.rel 182).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d182_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim183 : ((D.rel 183).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d183_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim184 : ((D.rel 184).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d184_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim185 : ((D.rel 185).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d185_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim186 : ((D.rel 186).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d186_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim187 : ((D.rel 187).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d187_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim188 : ((D.rel 188).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d188_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim189 : ((D.rel 189).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d189_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim190 : ((D.rel 190).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d190_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim191 : ((D.rel 191).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d191_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim192 : ((D.rel 192).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d192_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim193 : ((D.rel 193).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d193_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim194 : ((D.rel 194).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d194_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim195 : ((D.rel 195).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d195_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim196 : ((D.rel 196).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d196_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim197 : ((D.rel 197).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d197_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim198 : ((D.rel 198).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d198_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim199 : ((D.rel 199).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d199_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim200 : ((D.rel 200).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d200_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim201 : ((D.rel 201).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d201_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim202 : ((D.rel 202).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d202_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim203 : ((D.rel 203).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d203_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim204 : ((D.rel 204).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d204_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim205 : ((D.rel 205).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d205_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim206 : ((D.rel 206).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d206_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim207 : ((D.rel 207).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d207_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim208 : ((D.rel 208).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d208_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim209 : ((D.rel 209).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d209_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim210 : ((D.rel 210).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d210_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim211 : ((D.rel 211).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d211_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim212 : ((D.rel 212).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d212_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim213 : ((D.rel 213).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d213_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim214 : ((D.rel 214).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d214_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim215 : ((D.rel 215).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d215_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim216 : ((D.rel 216).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d216_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim217 : ((D.rel 217).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d217_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim218 : ((D.rel 218).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d218_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim219 : ((D.rel 219).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d219_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim220 : ((D.rel 220).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d220_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim221 : ((D.rel 221).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d221_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim222 : ((D.rel 222).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d222_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim223 : ((D.rel 223).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d223_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim224 : ((D.rel 224).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d224_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim225 : ((D.rel 225).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d225_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim226 : ((D.rel 226).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d226_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim227 : ((D.rel 227).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d227_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim228 : ((D.rel 228).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d228_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim229 : ((D.rel 229).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d229_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim230 : ((D.rel 230).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d230_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

end QED.FourLoop.LoopD.NumD.Solution
