/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdAsm
import QED.ThreeLoopE.SetEI1BrN122
import QED.ThreeLoopE.SetEI1BrN123
import QED.ThreeLoopE.SetEI1BrN126
import QED.ThreeLoopE.SetEI1BrN127
import QED.ThreeLoopE.SetEI1BrN134
import QED.ThreeLoopE.SetEI1BrN135
import QED.ThreeLoopE.SetEI1BrN136
import QED.ThreeLoopE.SetEI1BrN137
import QED.ThreeLoopE.SetEI1BrN82
import QED.ThreeLoopE.SetEI1BrN84
import QED.ThreeLoopE.SetEI1BrN86
import QED.ThreeLoopE.SetEI1BrN9
import QED.ThreeLoopE.SetEI1BrN95
import QED.ThreeLoopE.SetEI1BrP1
import QED.ThreeLoopE.SetEI1BrP3
import QED.ThreeLoopE.SetEI1BrR1191
import QED.ThreeLoopE.SetEI1BrR1195
import QED.ThreeLoopE.SetEI1BrR1293
import QED.ThreeLoopE.SetEI1BrR8114
import QED.ThreeLoopE.SetEI1BrR8122
import QED.ThreeLoopE.SetEI1BrR8126

/-!
# The bridges of the 29 terms, joined

`i1IdBridges_of`: `I1IdBridges d6` from the bridges at fixed parameters, **conditional** on the
bridges of the terms whose files do not exist yet: `T(10,12;2)`, `T(11,13;4)`, `T(12,13;6)`,
`T(12,13;7)`, `T(11,13;5)` and `T(12,9;7)`. They are the hypotheses.
-/

public section

namespace QED.ThreeLoopE

/-- **The bridges of the 29 terms**, from those of six terms. -/
theorem i1IdBridges_of {d6 : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hd2 : I1IdBridge i1BValG2 i1IdRowD10122)
    (hd4 : I1IdBridge i1BValG4 i1IdRowD11134)
    (hd6 : I1IdBridge d6 i1IdRowD12136)
    (hd7 : I1IdBridge i1BValG7 i1IdRowD12137)
    (hd5 : I1IdBridge i1BValG5 i1IdRowD11135)
    (hr7 : I1IdBridge i1BValR1297 i1IdRowR1297) :
    I1IdBridges d6 where
  n86 := .of_point (v := fun h D k m u => i1BValN86 h D k m u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n86_bridge P.hh P.hH P.hG P.hk P.hm P.hm2 P.hD G.hu hL
  n82 := .of_point (v := fun h D k _ u => i1BValN82 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n82_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n84 := .of_point (v := fun h D k _ u => i1BValN84 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n84_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n91 := .of_point (v := fun h D k _ u => i1BValN9 0 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n91_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n97 := .of_point (v := fun h D k _ u => i1BValN9 2 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n97_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n93 := .of_point (v := fun h D k _ u => -i1BValN9 1 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n93_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n95 := .of_point (v := fun h D k _ u => i1BValN95 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n95_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n122 := .of_point (v := fun h D k _ u => i1BValN122 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n122_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n127 := .of_point (v := fun h D k _ u => i1BValN127 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n127_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n123 := .of_point (v := fun h D k _ u => i1BValN123 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n123_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n126 := .of_point (v := fun h D k m u => i1BValN126 h D k m u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n126_bridge P.hh P.hH P.hG P.hk P.hm P.hm2 P.hD G.hu hL
  n134 := .of_point (v := fun h D k _ u => i1BValN134 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n134_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n137 := .of_point (v := fun h D k _ u => i1BValN137 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n137_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n135 := .of_point (v := fun h D k _ u => i1BValN135 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n135_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  n136 := .of_point (v := fun h D k m u => i1BValN136 h D k m u) (fun _ _ _ => ∅)
    fun P _ G hL _ => n136_bridge P.hh P.hH P.hG P.hk P.hm P.hm2 P.hD G.hu hL
  d2 := hd2
  d4 := hd4
  d6 := hd6
  d1 := .of_point (v := fun h D k _ u => i1BValP1 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => p1_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d3 := .of_point (v := fun h D k _ u => i1BValP3 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => p3_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d7 := hd7
  d5 := hd5
  r2 := .of_point (v := fun h D k _ u => i1BValR8122 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r8122_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  r4 := .of_point (v := fun h D k _ u => i1BValR8114 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r8114_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  r6 := .of_point (v := fun h D k m u => i1BValR8126 h D k m u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r8126_bridge P.hh P.hH P.hG P.hk P.hm P.hm2 P.hD G.hu hL
  r1 := .of_point (v := fun h D k _ u => i1BValR1191 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r1191_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  r3 := .of_point (v := fun h D k _ u => i1BValR1293 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r1293_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  r5 := .of_point (v := fun h D k _ u => i1BValR1195 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r1195_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  r7 := hr7

end QED.ThreeLoopE

end
