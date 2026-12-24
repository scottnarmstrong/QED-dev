/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdAsm
import QED.ThreeLoopE.SetEI1BrG2
import QED.ThreeLoopE.SetEI1BrG4
import QED.ThreeLoopE.SetEI1BrG5
import QED.ThreeLoopE.SetEI1BrG7
import QED.ThreeLoopE.SetEI1BrPair6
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
import QED.ThreeLoopE.SetEI1BrR1297
import QED.ThreeLoopE.SetEI1BrR8114
import QED.ThreeLoopE.SetEI1BrR8122
import QED.ThreeLoopE.SetEI1BrR8126

/-!
# The bridges of the 29 terms, joined

`i1IdBridges_all`: every one of the 29 terms is the sum of its rows in the common table, almost
everywhere, from the bridges at fixed parameters. No hypothesis is left, and no further set of
values of `u` is excluded.
-/

public section

namespace QED.ThreeLoopE

/-- **The bridges of the 29 terms.** -/
theorem i1IdBridges_all : I1IdBridges i1BValT6 where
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
  d2 := .of_point (v := fun h D k _ u => i1BValG2 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => g2_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d4 := .of_point (v := fun h D k _ u => i1BValG4 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => g4_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d6 := .of_point (v := fun h D k m u => i1BValG6 h D k m u) (fun _ _ _ => ∅)
    fun P _ G hL _ => g6_bridge P.hh P.hH P.hG P.hk P.hm P.hm2 P.hD G.hu hL
  d1 := .of_point (v := fun h D k _ u => i1BValP1 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => p1_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d3 := .of_point (v := fun h D k _ u => i1BValP3 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => p3_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d7 := .of_point (v := fun h D k _ u => i1BValG7 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => g7_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
  d5 := .of_point (v := fun h D k _ u => i1BValG5 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => g5_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL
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
  r7 := .of_point (v := fun h D k _ u => i1BValR1297 h D k u) (fun _ _ _ => ∅)
    fun P _ G hL _ => r1297_bridge P.hh P.hH P.hG P.hk P.hD G.hu hL

end QED.ThreeLoopE

end
