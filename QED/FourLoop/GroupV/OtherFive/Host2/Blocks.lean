/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.HostGroups
public import QED.FourLoop.GroupV.TraceLabels.Places

/-!
# The terms of the sets 1, 2, 4, 5 and 6 on the host 2: 24 words and 80 products in 76 groups

Written by a program.
-/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels
    QED.FourLoop.LineTrace.PackedSound.Groups

namespace QED.FourLoop.GroupV.OtherFive.Host2
noncomputable section

/-- The products with the long factor `.mass [1, 2, 3, 1, 3, 2] 0`. -/
noncomputable def group252 : Group := ⟨.mass [1, 2, 3, 1, 3, 2] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 1, 3, 2] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 1, 3, 2] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.mass [1, 2, 3, 3, 1, 2] 0`. -/
noncomputable def group253 : Group := ⟨.mass [1, 2, 3, 3, 1, 2] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 3, 1, 2] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 3, 1, 2] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.mass [2, 1, 3, 1, 3, 2] 0`. -/
noncomputable def group254 : Group := ⟨.mass [2, 1, 3, 1, 3, 2] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 3, 1, 3, 2] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 3, 1, 3, 2] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.mass [2, 3, 1, 3, 2, 1] 0`. -/
noncomputable def group255 : Group := ⟨.mass [2, 3, 1, 3, 2, 1] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [2, 3, 1, 3, 2, 1] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [2, 3, 1, 3, 2, 1] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 1 0 0`. -/
noncomputable def group257 : Group := ⟨.vertex false [1, 2, 3, 1, 3, 2] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 3, 2] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 2 0 0`. -/
noncomputable def group258 : Group := ⟨.vertex false [1, 2, 3, 1, 3, 2] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 3, 2] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 3 0 0`. -/
noncomputable def group259 : Group := ⟨.vertex false [1, 2, 3, 1, 3, 2] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 3, 2] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 4 0 0`. -/
noncomputable def group260 : Group := ⟨.vertex false [1, 2, 3, 1, 3, 2] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 3, 2] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 5 0 0`. -/
noncomputable def group261 : Group := ⟨.vertex false [1, 2, 3, 1, 3, 2] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 3, 2] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 1 0 0`. -/
noncomputable def group262 : Group := ⟨.vertex false [1, 2, 3, 3, 1, 2] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 1, 2] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 2 0 0`. -/
noncomputable def group263 : Group := ⟨.vertex false [1, 2, 3, 3, 1, 2] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 1, 2] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 3 0 0`. -/
noncomputable def group264 : Group := ⟨.vertex false [1, 2, 3, 3, 1, 2] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 1, 2] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 4 0 0`. -/
noncomputable def group265 : Group := ⟨.vertex false [1, 2, 3, 3, 1, 2] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 1, 2] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 5 0 0`. -/
noncomputable def group266 : Group := ⟨.vertex false [1, 2, 3, 3, 1, 2] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 1, 2] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 1 0 0`. -/
noncomputable def group267 : Group := ⟨.vertex false [2, 1, 3, 1, 3, 2] 1 0 0, 256, [
  ⟨(-1, [.vertex false [2, 1, 3, 1, 3, 2] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 2 0 0`. -/
noncomputable def group268 : Group := ⟨.vertex false [2, 1, 3, 1, 3, 2] 2 0 0, 256, [
  ⟨(-1, [.vertex false [2, 1, 3, 1, 3, 2] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 3 0 0`. -/
noncomputable def group269 : Group := ⟨.vertex false [2, 1, 3, 1, 3, 2] 3 0 0, 256, [
  ⟨(-1, [.vertex false [2, 1, 3, 1, 3, 2] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 4 0 0`. -/
noncomputable def group270 : Group := ⟨.vertex false [2, 1, 3, 1, 3, 2] 4 0 0, 256, [
  ⟨(-1, [.vertex false [2, 1, 3, 1, 3, 2] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 5 0 0`. -/
noncomputable def group271 : Group := ⟨.vertex false [2, 1, 3, 1, 3, 2] 5 0 0, 256, [
  ⟨(-1, [.vertex false [2, 1, 3, 1, 3, 2] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 1 0 0`. -/
noncomputable def group272 : Group := ⟨.vertex false [2, 3, 1, 3, 2, 1] 1 0 0, 256, [
  ⟨(-1, [.vertex false [2, 3, 1, 3, 2, 1] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 2 0 0`. -/
noncomputable def group273 : Group := ⟨.vertex false [2, 3, 1, 3, 2, 1] 2 0 0, 256, [
  ⟨(-1, [.vertex false [2, 3, 1, 3, 2, 1] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 3 0 0`. -/
noncomputable def group274 : Group := ⟨.vertex false [2, 3, 1, 3, 2, 1] 3 0 0, 256, [
  ⟨(-1, [.vertex false [2, 3, 1, 3, 2, 1] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 4 0 0`. -/
noncomputable def group275 : Group := ⟨.vertex false [2, 3, 1, 3, 2, 1] 4 0 0, 256, [
  ⟨(-1, [.vertex false [2, 3, 1, 3, 2, 1] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 5 0 0`. -/
noncomputable def group276 : Group := ⟨.vertex false [2, 3, 1, 3, 2, 1] 5 0 0, 256, [
  ⟨(-1, [.vertex false [2, 3, 1, 3, 2, 1] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 1 0 0`. -/
noncomputable def group280 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 1 0 1`. -/
noncomputable def group281 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 0 0`. -/
noncomputable def group283 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 0 1`. -/
noncomputable def group284 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 1 0`. -/
noncomputable def group285 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 0 0`. -/
noncomputable def group286 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 0 1`. -/
noncomputable def group287 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 3 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 1 0`. -/
noncomputable def group288 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 3 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 0 0`. -/
noncomputable def group289 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 0 1`. -/
noncomputable def group290 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 1 0`. -/
noncomputable def group291 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 5 0 0`. -/
noncomputable def group292 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 5 1 0`. -/
noncomputable def group294 : Group := ⟨.vertex true [1, 2, 3, 1, 3, 2] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 3, 2] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 1 0 0`. -/
noncomputable def group295 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 1 0 1`. -/
noncomputable def group296 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 0 0`. -/
noncomputable def group298 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 0 1`. -/
noncomputable def group299 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 1 0`. -/
noncomputable def group300 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 0 0`. -/
noncomputable def group301 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 0 1`. -/
noncomputable def group302 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 3 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 1 0`. -/
noncomputable def group303 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 3 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 0 0`. -/
noncomputable def group304 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 0 1`. -/
noncomputable def group305 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 1 0`. -/
noncomputable def group306 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 5 0 0`. -/
noncomputable def group307 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 5 1 0`. -/
noncomputable def group309 : Group := ⟨.vertex true [1, 2, 3, 3, 1, 2] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 1, 2] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 1 0 0`. -/
noncomputable def group310 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 1 0 1`. -/
noncomputable def group311 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 1 0 1, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 0 0`. -/
noncomputable def group313 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 0 1`. -/
noncomputable def group314 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 2 0 1, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 1 0`. -/
noncomputable def group315 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 2 1 0, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 0 0`. -/
noncomputable def group316 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 0 1`. -/
noncomputable def group317 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 3 0 1, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 1 0`. -/
noncomputable def group318 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 3 1 0, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 0 0`. -/
noncomputable def group319 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 0 1`. -/
noncomputable def group320 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 4 0 1, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 1 0`. -/
noncomputable def group321 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 4 1 0, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 5 0 0`. -/
noncomputable def group322 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 5 1 0`. -/
noncomputable def group324 : Group := ⟨.vertex true [2, 1, 3, 1, 3, 2] 5 1 0, 64, [
  ⟨(-1, [.vertex true [2, 1, 3, 1, 3, 2] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 1 0 0`. -/
noncomputable def group325 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 1 0 1`. -/
noncomputable def group326 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 1 0 1, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 0 0`. -/
noncomputable def group328 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 0 1`. -/
noncomputable def group329 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 2 0 1, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 1 0`. -/
noncomputable def group330 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 2 1 0, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 0 0`. -/
noncomputable def group331 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 0 1`. -/
noncomputable def group332 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 3 0 1, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 1 0`. -/
noncomputable def group333 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 3 1 0, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 0 0`. -/
noncomputable def group334 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 0 1`. -/
noncomputable def group335 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 4 0 1, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 1 0`. -/
noncomputable def group336 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 4 1 0, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 5 0 0`. -/
noncomputable def group337 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 5 1 0`. -/
noncomputable def group339 : Group := ⟨.vertex true [2, 3, 1, 3, 2, 1] 5 1 0, 64, [
  ⟨(-1, [.vertex true [2, 3, 1, 3, 2, 1] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 7),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 1),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 7),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 1),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 6),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 2),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 6),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 2),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 4),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 4),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 5),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 5),
  .word (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 3),
  .word (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 3),
  .group group252,
  .group group253,
  .group group254,
  .group group255,
  .group group257,
  .group group258,
  .group group259,
  .group group260,
  .group group261,
  .group group262,
  .group group263,
  .group group264,
  .group group265,
  .group group266,
  .group group267,
  .group group268,
  .group group269,
  .group group270,
  .group group271,
  .group group272,
  .group group273,
  .group group274,
  .group group275,
  .group group276,
  .group group280,
  .group group281,
  .group group283,
  .group group284,
  .group group285,
  .group group286,
  .group group287,
  .group group288,
  .group group289,
  .group group290,
  .group group291,
  .group group292,
  .group group294,
  .group group295,
  .group group296,
  .group group298,
  .group group299,
  .group group300,
  .group group301,
  .group group302,
  .group group303,
  .group group304,
  .group group305,
  .group group306,
  .group group307,
  .group group309,
  .group group310,
  .group group311,
  .group group313,
  .group group314,
  .group group315,
  .group group316,
  .group group317,
  .group group318,
  .group group319,
  .group group320,
  .group group321,
  .group group322,
  .group group324,
  .group group325,
  .group group326,
  .group group328,
  .group group329,
  .group group330,
  .group group331,
  .group group332,
  .group group333,
  .group group334,
  .group group335,
  .group group336,
  .group group337,
  .group group339]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 2.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 2).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel
end
end QED.FourLoop.GroupV.OtherFive.Host2
