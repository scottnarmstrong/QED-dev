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
# The terms of the sets 1, 2, 4, 5 and 6 on the host 0: 11 words and 249 products in 157 groups

Written by a program.
-/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels
    QED.FourLoop.LineTrace.PackedSound.Groups

namespace QED.FourLoop.GroupV.OtherFive.Host0
noncomputable section

/-- The products with the long factor `.mass [1, 2, 1, 3, 2, 3] 0`. -/
noncomputable def group3 : Group := ⟨.mass [1, 2, 1, 3, 2, 3] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 1, 3, 2, 3] 0]), -1, [20]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 1, 3, 2, 3] 0]), -1, [18]⟩]⟩
/-- The products with the long factor `.mass [1, 2, 1, 3, 3, 2] 0`. -/
noncomputable def group4 : Group := ⟨.mass [1, 2, 1, 3, 3, 2] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 1, 3, 3, 2] 0]), -1, [20]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 1, 3, 3, 2] 0]), -1, [18]⟩]⟩
/-- The products with the long factor `.mass [2, 1, 1, 3, 2, 3] 0`. -/
noncomputable def group6 : Group := ⟨.mass [2, 1, 1, 3, 2, 3] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 1, 3, 2, 3] 0]), -1, [20]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 1, 3, 2, 3] 0]), -1, [18]⟩]⟩
/-- The products with the long factor `.mass [2, 1, 1, 3, 3, 2] 0`. -/
noncomputable def group7 : Group := ⟨.mass [2, 1, 1, 3, 3, 2] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 1, 3, 3, 2] 0]), -1, [20]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 1, 3, 3, 2] 0]), -1, [18]⟩]⟩
/-- The products with the long factor `.mass [2, 3, 2, 3] 0`. -/
noncomputable def group10 : Group := ⟨.mass [2, 3, 2, 3] 0, 16384, [
  ⟨(1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 1, .mass [2, 3, 2, 3] 0]), 1, [20, 1]⟩,
  ⟨(2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]), 2, [21, 0]⟩,
  ⟨(1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 1, .mass [2, 3, 2, 3] 0]), 1, [18, 1]⟩,
  ⟨(2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]), 2, [19, 0]⟩,
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 3, 2, 3] 0]), 1, [10, 22]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 3, 2, 3] 0]), 1, [8, 24]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 3, 2, 3] 0]), 1, [9, 22]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 3, 2, 3] 0]), 1, [8, 23]⟩]⟩
/-- The products with the long factor `.mass [2, 3, 2, 3] 1`. -/
noncomputable def group11 : Group := ⟨.mass [2, 3, 2, 3] 1, 16384, [
  ⟨(1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 3, 2, 3] 1]), 1, [20, 0]⟩,
  ⟨(1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 1]), 1, [18, 0]⟩]⟩
/-- The products with the long factor `.mass [2, 3, 3, 2] 0`. -/
noncomputable def group12 : Group := ⟨.mass [2, 3, 3, 2] 0, 16384, [
  ⟨(1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 1, .mass [2, 3, 3, 2] 0]), 1, [20, 1]⟩,
  ⟨(2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]), 2, [21, 0]⟩,
  ⟨(1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 1, .mass [2, 3, 3, 2] 0]), 1, [18, 1]⟩,
  ⟨(2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]), 2, [19, 0]⟩,
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 3, 3, 2] 0]), 1, [10, 22]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 3, 3, 2] 0]), 1, [8, 24]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 3, 3, 2] 0]), 1, [9, 22]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 3, 3, 2] 0]), 1, [8, 23]⟩]⟩
/-- The products with the long factor `.mass [2, 3, 3, 2] 1`. -/
noncomputable def group13 : Group := ⟨.mass [2, 3, 3, 2] 1, 16384, [
  ⟨(1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 3, 3, 2] 1]), 1, [20, 0]⟩,
  ⟨(1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 1]), 1, [18, 0]⟩]⟩
/-- The products with the long factor `.mass [3, 3] 2`. -/
noncomputable def group16 : Group := ⟨.mass [3, 3] 2, 1048576, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 2]), -1, [20, 0,
      2]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 2]), -1, [18, 0,
      2]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 0 0`. -/
noncomputable def group17 : Group := ⟨.vertex false [0, 0] 1 0 0, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
      -1, [24, 2, 7]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
      -1, [23, 2, 7]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [25, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 0 1`. -/
noncomputable def group18 : Group := ⟨.vertex false [0, 0] 1 0 1, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 1]),
      -1, [22, 2, 7]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [23, 2, 6]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [24, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 0 2`. -/
noncomputable def group19 : Group := ⟨.vertex false [0, 0] 1 0 2, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 0 2, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [22, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 1 0`. -/
noncomputable def group20 : Group := ⟨.vertex false [0, 0] 1 1 0, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 1]),
      -1, [22, 2, 7]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [24, 2, 6]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [23, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 1 1`. -/
noncomputable def group21 : Group := ⟨.vertex false [0, 0] 1 1 1, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 1 1, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [22, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 0] 1 2 0`. -/
noncomputable def group22 : Group := ⟨.vertex false [0, 0] 1 2 0, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 2 0, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [22, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 1 0 0`. -/
noncomputable def group23 : Group := ⟨.vertex false [0, 1, 0, 1] 1 0 0, 16384, [
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [29]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [31]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [30]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 1 0 1`. -/
noncomputable def group24 : Group := ⟨.vertex false [0, 1, 0, 1] 1 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 1 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 1 1 0`. -/
noncomputable def group25 : Group := ⟨.vertex false [0, 1, 0, 1] 1 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 1 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 2 0 0`. -/
noncomputable def group26 : Group := ⟨.vertex false [0, 1, 0, 1] 2 0 0, 16384, [
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [31]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [29]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [30]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 2 0 1`. -/
noncomputable def group27 : Group := ⟨.vertex false [0, 1, 0, 1] 2 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 2 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 2 1 0`. -/
noncomputable def group28 : Group := ⟨.vertex false [0, 1, 0, 1] 2 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 2 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 3 0 0`. -/
noncomputable def group29 : Group := ⟨.vertex false [0, 1, 0, 1] 3 0 0, 16384, [
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [31]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [29]⟩,
  ⟨(1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [30]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 3 0 1`. -/
noncomputable def group30 : Group := ⟨.vertex false [0, 1, 0, 1] 3 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 3 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 1] 3 1 0`. -/
noncomputable def group31 : Group := ⟨.vertex false [0, 1, 0, 1] 3 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 0, 1] 3 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 1, 2] 1 0 0`. -/
noncomputable def group32 : Group := ⟨.vertex false [0, 1, 0, 2, 1, 2] 1 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 1, 2] 2 0 0`. -/
noncomputable def group33 : Group := ⟨.vertex false [0, 1, 0, 2, 1, 2] 2 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 1, 2] 3 0 0`. -/
noncomputable def group34 : Group := ⟨.vertex false [0, 1, 0, 2, 1, 2] 3 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 1, 2] 4 0 0`. -/
noncomputable def group35 : Group := ⟨.vertex false [0, 1, 0, 2, 1, 2] 4 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 1, 2] 4 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 1, 2] 5 0 0`. -/
noncomputable def group36 : Group := ⟨.vertex false [0, 1, 0, 2, 1, 2] 5 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 1, 2] 5 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 2, 1] 1 0 0`. -/
noncomputable def group37 : Group := ⟨.vertex false [0, 1, 0, 2, 2, 1] 1 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 2, 1] 2 0 0`. -/
noncomputable def group38 : Group := ⟨.vertex false [0, 1, 0, 2, 2, 1] 2 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 2, 1] 3 0 0`. -/
noncomputable def group39 : Group := ⟨.vertex false [0, 1, 0, 2, 2, 1] 3 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 2, 1] 4 0 0`. -/
noncomputable def group40 : Group := ⟨.vertex false [0, 1, 0, 2, 2, 1] 4 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 2, 1] 4 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 0, 2, 2, 1] 5 0 0`. -/
noncomputable def group41 : Group := ⟨.vertex false [0, 1, 0, 2, 2, 1] 5 0 0, 256, [
  ⟨(-1, [.vertex false [0, 1, 0, 2, 2, 1] 5 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 1 0 0`. -/
noncomputable def group42 : Group := ⟨.vertex false [0, 1, 1, 0] 1 0 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩,
  ⟨(1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 1 0 1`. -/
noncomputable def group43 : Group := ⟨.vertex false [0, 1, 1, 0] 1 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 1 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 1 1 0`. -/
noncomputable def group44 : Group := ⟨.vertex false [0, 1, 1, 0] 1 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 1 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 2 0 0`. -/
noncomputable def group45 : Group := ⟨.vertex false [0, 1, 1, 0] 2 0 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩,
  ⟨(1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 2 0 1`. -/
noncomputable def group46 : Group := ⟨.vertex false [0, 1, 1, 0] 2 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 2 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 2 1 0`. -/
noncomputable def group47 : Group := ⟨.vertex false [0, 1, 1, 0] 2 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 2 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 3 0 0`. -/
noncomputable def group48 : Group := ⟨.vertex false [0, 1, 1, 0] 3 0 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]), 1, [28, 6]⟩,
  ⟨(1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]), 1, [27, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 3 0 1`. -/
noncomputable def group49 : Group := ⟨.vertex false [0, 1, 1, 0] 3 0 1, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 3 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [0, 1, 1, 0] 3 1 0`. -/
noncomputable def group50 : Group := ⟨.vertex false [0, 1, 1, 0] 3 1 0, 16384, [
  ⟨(1, [.vertex false [0, 1, 1, 0] 3 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]), 1, [26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 1, 2] 1 0 0`. -/
noncomputable def group51 : Group := ⟨.vertex false [1, 0, 0, 2, 1, 2] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 1, 2] 2 0 0`. -/
noncomputable def group52 : Group := ⟨.vertex false [1, 0, 0, 2, 1, 2] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 1, 2] 3 0 0`. -/
noncomputable def group53 : Group := ⟨.vertex false [1, 0, 0, 2, 1, 2] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 1, 2] 4 0 0`. -/
noncomputable def group54 : Group := ⟨.vertex false [1, 0, 0, 2, 1, 2] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 1, 2] 4 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 1, 2] 5 0 0`. -/
noncomputable def group55 : Group := ⟨.vertex false [1, 0, 0, 2, 1, 2] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 1, 2] 5 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 2, 1] 1 0 0`. -/
noncomputable def group56 : Group := ⟨.vertex false [1, 0, 0, 2, 2, 1] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 2, 1] 2 0 0`. -/
noncomputable def group57 : Group := ⟨.vertex false [1, 0, 0, 2, 2, 1] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 2, 1] 3 0 0`. -/
noncomputable def group58 : Group := ⟨.vertex false [1, 0, 0, 2, 2, 1] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 2, 1] 4 0 0`. -/
noncomputable def group59 : Group := ⟨.vertex false [1, 0, 0, 2, 2, 1] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 2, 1] 4 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 0, 0, 2, 2, 1] 5 0 0`. -/
noncomputable def group60 : Group := ⟨.vertex false [1, 0, 0, 2, 2, 1] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 0, 0, 2, 2, 1] 5 0 0, .vertex true [3, 3] 1 0 0]), -1, [32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 1] 1 0 0`. -/
noncomputable def group61 : Group := ⟨.vertex false [1, 1] 1 0 0, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 2] 1 1 0, .mass
      [3, 3] 0]), -1, [8, 28, 6]⟩,
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 2] 1 0 1, .mass
      [3, 3] 0]), -1, [8, 27, 6]⟩]⟩
/-- The products with the long factor `.vertex false [1, 1] 1 0 1`. -/
noncomputable def group62 : Group := ⟨.vertex false [1, 1] 1 0 1, 524288, [
  ⟨(-2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 1, .vertex true [2, 2] 1 0 0, .mass
      [3, 3] 0]), -1, [8, 26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [1, 1] 1 1 0`. -/
noncomputable def group63 : Group := ⟨.vertex false [1, 1] 1 1 0, 524288, [
  ⟨(-2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 1 0, .vertex true [2, 2] 1 0 0, .mass
      [3, 3] 0]), -1, [8, 26, 6]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 1, 2] 1 0 0`. -/
noncomputable def group64 : Group := ⟨.vertex false [1, 2, 1, 2] 1 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 1, 2] 2 0 0`. -/
noncomputable def group65 : Group := ⟨.vertex false [1, 2, 1, 2] 2 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 1, 2] 3 0 0`. -/
noncomputable def group66 : Group := ⟨.vertex false [1, 2, 1, 2] 3 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 2, 1] 1 0 0`. -/
noncomputable def group67 : Group := ⟨.vertex false [1, 2, 2, 1] 1 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 2, 1] 2 0 0`. -/
noncomputable def group68 : Group := ⟨.vertex false [1, 2, 2, 1] 2 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 2, 1] 3 0 0`. -/
noncomputable def group69 : Group := ⟨.vertex false [1, 2, 2, 1] 3 0 0, 8192, [
  ⟨(2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]),
      1, [8, 32]⟩]⟩
/-- The products with the long factor `.vertex false [2, 2] 1 0 0`. -/
noncomputable def group70 : Group := ⟨.vertex false [2, 2] 1 0 0, 1048576, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex false [2, 2] 1 0 0, .vertex
      true [3, 3] 1 0 0]), -1, [8, 17, 32]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 0 1`. -/
noncomputable def group71 : Group := ⟨.vertex true [0, 0] 1 0 1, 262144, [
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 1]), -1, [0, 3,
      7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 0 2`. -/
noncomputable def group72 : Group := ⟨.vertex true [0, 0] 1 0 2, 131072, [
  ⟨(-2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1]), -1, [0, 2,
      7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 0 3`. -/
noncomputable def group73 : Group := ⟨.vertex true [0, 0] 1 0 3, 262144, [
  ⟨(-1, [.vertex true [0, 0] 1 0 3, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0]), -1, [0, 2,
      6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 1 0`. -/
noncomputable def group74 : Group := ⟨.vertex true [0, 0] 1 1 0, 262144, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 1]), -1, [0, 3,
      7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 2 0`. -/
noncomputable def group77 : Group := ⟨.vertex true [0, 0] 1 2 0, 131072, [
  ⟨(-2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1]), -1, [0, 2,
      7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 0] 1 3 0`. -/
noncomputable def group79 : Group := ⟨.vertex true [0, 0] 1 3 0, 262144, [
  ⟨(-1, [.vertex true [0, 0] 1 3 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0]), -1, [0, 2,
      6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 1 0 1`. -/
noncomputable def group80 : Group := ⟨.vertex true [0, 1, 0, 1] 1 0 1, 4096, [
  ⟨(-1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 1 0 2`. -/
noncomputable def group81 : Group := ⟨.vertex true [0, 1, 0, 1] 1 0 2, 4096, [
  ⟨(1, [.vertex true [0, 1, 0, 1] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 2 0 1`. -/
noncomputable def group85 : Group := ⟨.vertex true [0, 1, 0, 1] 2 0 1, 4096, [
  ⟨(-1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 2 0 2`. -/
noncomputable def group86 : Group := ⟨.vertex true [0, 1, 0, 1] 2 0 2, 4096, [
  ⟨(1, [.vertex true [0, 1, 0, 1] 2 0 2, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 2 1 0`. -/
noncomputable def group87 : Group := ⟨.vertex true [0, 1, 0, 1] 2 1 0, 4096, [
  ⟨(-1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 2 1 1`. -/
noncomputable def group88 : Group := ⟨.vertex true [0, 1, 0, 1] 2 1 1, 4096, [
  ⟨(1, [.vertex true [0, 1, 0, 1] 2 1 1, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 2 2 0`. -/
noncomputable def group89 : Group := ⟨.vertex true [0, 1, 0, 1] 2 2 0, 4096, [
  ⟨(1, [.vertex true [0, 1, 0, 1] 2 2 0, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 3 1 0`. -/
noncomputable def group92 : Group := ⟨.vertex true [0, 1, 0, 1] 3 1 0, 4096, [
  ⟨(-1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 1] 3 2 0`. -/
noncomputable def group94 : Group := ⟨.vertex true [0, 1, 0, 1] 3 2 0, 4096, [
  ⟨(1, [.vertex true [0, 1, 0, 1] 3 2 0, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 1 0 1`. -/
noncomputable def group95 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 1 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 1 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 2 0 1`. -/
noncomputable def group97 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 2 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 2 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 2 1 0`. -/
noncomputable def group98 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 2 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 2 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 4 0 1`. -/
noncomputable def group101 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 4 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 4 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 4 1 0`. -/
noncomputable def group102 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 4 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 4 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 1, 2] 5 1 0`. -/
noncomputable def group104 : Group := ⟨.vertex true [0, 1, 0, 2, 1, 2] 5 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 1, 2] 5 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 1 0 1`. -/
noncomputable def group105 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 1 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 1 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 2 0 1`. -/
noncomputable def group107 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 2 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 2 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 2 1 0`. -/
noncomputable def group108 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 2 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 2 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 4 0 1`. -/
noncomputable def group111 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 4 0 1, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 4 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 4 1 0`. -/
noncomputable def group112 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 4 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 4 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 0, 2, 2, 1] 5 1 0`. -/
noncomputable def group114 : Group := ⟨.vertex true [0, 1, 0, 2, 2, 1] 5 1 0, 64, [
  ⟨(-1, [.vertex true [0, 1, 0, 2, 2, 1] 5 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 1 0 1`. -/
noncomputable def group115 : Group := ⟨.vertex true [0, 1, 1, 0] 1 0 1, 4096, [
  ⟨(-1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 1 0 2`. -/
noncomputable def group116 : Group := ⟨.vertex true [0, 1, 1, 0] 1 0 2, 4096, [
  ⟨(1, [.vertex true [0, 1, 1, 0] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 2 0 1`. -/
noncomputable def group120 : Group := ⟨.vertex true [0, 1, 1, 0] 2 0 1, 4096, [
  ⟨(-1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 2 0 2`. -/
noncomputable def group121 : Group := ⟨.vertex true [0, 1, 1, 0] 2 0 2, 4096, [
  ⟨(1, [.vertex true [0, 1, 1, 0] 2 0 2, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 2 1 0`. -/
noncomputable def group122 : Group := ⟨.vertex true [0, 1, 1, 0] 2 1 0, 4096, [
  ⟨(-1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 2 1 1`. -/
noncomputable def group123 : Group := ⟨.vertex true [0, 1, 1, 0] 2 1 1, 4096, [
  ⟨(1, [.vertex true [0, 1, 1, 0] 2 1 1, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 2 2 0`. -/
noncomputable def group124 : Group := ⟨.vertex true [0, 1, 1, 0] 2 2 0, 4096, [
  ⟨(1, [.vertex true [0, 1, 1, 0] 2 2 0, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 3 1 0`. -/
noncomputable def group127 : Group := ⟨.vertex true [0, 1, 1, 0] 3 1 0, 4096, [
  ⟨(-1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 3, 2, 3] 0]), -64, [4]⟩,
  ⟨(-1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 3, 3, 2] 0]), -64, [5]⟩,
  ⟨(1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 2] 0, .mass [3, 3] 1]), 1, [2, 7]⟩]⟩
/-- The products with the long factor `.vertex true [0, 1, 1, 0] 3 2 0`. -/
noncomputable def group129 : Group := ⟨.vertex true [0, 1, 1, 0] 3 2 0, 4096, [
  ⟨(1, [.vertex true [0, 1, 1, 0] 3 2 0, .mass [2, 2] 0, .mass [3, 3] 0]), 1, [2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 1 0 1`. -/
noncomputable def group130 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 1 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 2 0 1`. -/
noncomputable def group132 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 2 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 2 1 0`. -/
noncomputable def group133 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 2 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 4 0 1`. -/
noncomputable def group136 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 4 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 4 1 0`. -/
noncomputable def group137 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 4 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 1, 2] 5 1 0`. -/
noncomputable def group139 : Group := ⟨.vertex true [1, 0, 0, 2, 1, 2] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 1, 2] 5 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 1 0 1`. -/
noncomputable def group140 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 1 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 2 0 1`. -/
noncomputable def group142 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 2 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 2 1 0`. -/
noncomputable def group143 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 2 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 4 0 1`. -/
noncomputable def group146 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 4 0 1, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 4 1 0`. -/
noncomputable def group147 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 4 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 0, 0, 2, 2, 1] 5 1 0`. -/
noncomputable def group149 : Group := ⟨.vertex true [1, 0, 0, 2, 2, 1] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 0, 0, 2, 2, 1] 5 1 0, .mass [3, 3] 0]), -1, [6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 1] 1 0 2`. -/
noncomputable def group152 : Group := ⟨.vertex true [1, 1] 1 0 2, 262144, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [8, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 1] 1 2 0`. -/
noncomputable def group155 : Group := ⟨.vertex true [1, 1] 1 2 0, 262144, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
      -1, [8, 2, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 1 0 0`. -/
noncomputable def group156 : Group := ⟨.vertex true [1, 2, 1, 2] 1 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 1 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 1 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 1 0 1`. -/
noncomputable def group157 : Group := ⟨.vertex true [1, 2, 1, 2] 1 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 1 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 1 1 0`. -/
noncomputable def group158 : Group := ⟨.vertex true [1, 2, 1, 2] 1 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 1 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 2 0 0`. -/
noncomputable def group159 : Group := ⟨.vertex true [1, 2, 1, 2] 2 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 2 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 2 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 2 0 1`. -/
noncomputable def group160 : Group := ⟨.vertex true [1, 2, 1, 2] 2 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 2 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 2 1 0`. -/
noncomputable def group161 : Group := ⟨.vertex true [1, 2, 1, 2] 2 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 2 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 3 0 0`. -/
noncomputable def group162 : Group := ⟨.vertex true [1, 2, 1, 2] 3 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 3 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 3 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 3 0 1`. -/
noncomputable def group163 : Group := ⟨.vertex true [1, 2, 1, 2] 3 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 3 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 2] 3 1 0`. -/
noncomputable def group164 : Group := ⟨.vertex true [1, 2, 1, 2] 3 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 3 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 2, 3] 1 0 0`. -/
noncomputable def group165 : Group := ⟨.vertex true [1, 2, 1, 3, 2, 3] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 1 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 2, 3] 2 0 0`. -/
noncomputable def group166 : Group := ⟨.vertex true [1, 2, 1, 3, 2, 3] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 2 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 2, 3] 3 0 0`. -/
noncomputable def group167 : Group := ⟨.vertex true [1, 2, 1, 3, 2, 3] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 3 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 2, 3] 4 0 0`. -/
noncomputable def group168 : Group := ⟨.vertex true [1, 2, 1, 3, 2, 3] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 4 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 2, 3] 5 0 0`. -/
noncomputable def group169 : Group := ⟨.vertex true [1, 2, 1, 3, 2, 3] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 5 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 3, 2] 1 0 0`. -/
noncomputable def group170 : Group := ⟨.vertex true [1, 2, 1, 3, 3, 2] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 1 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 3, 2] 2 0 0`. -/
noncomputable def group171 : Group := ⟨.vertex true [1, 2, 1, 3, 3, 2] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 2 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 3, 2] 3 0 0`. -/
noncomputable def group172 : Group := ⟨.vertex true [1, 2, 1, 3, 3, 2] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 3 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 3, 2] 4 0 0`. -/
noncomputable def group173 : Group := ⟨.vertex true [1, 2, 1, 3, 3, 2] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 4 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 1, 3, 3, 2] 5 0 0`. -/
noncomputable def group174 : Group := ⟨.vertex true [1, 2, 1, 3, 3, 2] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 5 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 1 0 0`. -/
noncomputable def group175 : Group := ⟨.vertex true [1, 2, 2, 1] 1 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 1 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 1 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 1 0 1`. -/
noncomputable def group176 : Group := ⟨.vertex true [1, 2, 2, 1] 1 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 1 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 1 1 0`. -/
noncomputable def group177 : Group := ⟨.vertex true [1, 2, 2, 1] 1 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 1 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 2 0 0`. -/
noncomputable def group178 : Group := ⟨.vertex true [1, 2, 2, 1] 2 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 2 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 2 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 2 0 1`. -/
noncomputable def group179 : Group := ⟨.vertex true [1, 2, 2, 1] 2 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 2 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 2 1 0`. -/
noncomputable def group180 : Group := ⟨.vertex true [1, 2, 2, 1] 2 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 2 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 3 0 0`. -/
noncomputable def group181 : Group := ⟨.vertex true [1, 2, 2, 1] 3 0 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 3 0 0, .mass [3, 3] 0]), 1, [10, 6]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 3 0 0, .mass [3, 3] 0]), 1, [9, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 3 0 1`. -/
noncomputable def group182 : Group := ⟨.vertex true [1, 2, 2, 1] 3 0 1, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 3 0 1, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 2, 1] 3 1 0`. -/
noncomputable def group183 : Group := ⟨.vertex true [1, 2, 2, 1] 3 1 0, 4096, [
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 3 1 0, .mass [3, 3] 0]), 1, [8, 6]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 2, 3] 1 0 0`. -/
noncomputable def group184 : Group := ⟨.vertex true [2, 1, 1, 3, 2, 3] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 1 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 2, 3] 2 0 0`. -/
noncomputable def group185 : Group := ⟨.vertex true [2, 1, 1, 3, 2, 3] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 2 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 2, 3] 3 0 0`. -/
noncomputable def group186 : Group := ⟨.vertex true [2, 1, 1, 3, 2, 3] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 3 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 2, 3] 4 0 0`. -/
noncomputable def group187 : Group := ⟨.vertex true [2, 1, 1, 3, 2, 3] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 4 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 2, 3] 5 0 0`. -/
noncomputable def group188 : Group := ⟨.vertex true [2, 1, 1, 3, 2, 3] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 5 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 3, 2] 1 0 0`. -/
noncomputable def group189 : Group := ⟨.vertex true [2, 1, 1, 3, 3, 2] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 1 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 3, 2] 2 0 0`. -/
noncomputable def group190 : Group := ⟨.vertex true [2, 1, 1, 3, 3, 2] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 2 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 3, 2] 3 0 0`. -/
noncomputable def group191 : Group := ⟨.vertex true [2, 1, 1, 3, 3, 2] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 3 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 3, 2] 4 0 0`. -/
noncomputable def group192 : Group := ⟨.vertex true [2, 1, 1, 3, 3, 2] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 4 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 1, 1, 3, 3, 2] 5 0 0`. -/
noncomputable def group193 : Group := ⟨.vertex true [2, 1, 1, 3, 3, 2] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 5 0 0]), -1, [8]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 2, 3] 1 0 0`. -/
noncomputable def group197 : Group := ⟨.vertex true [2, 3, 2, 3] 1 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [11]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [13]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [12]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 1 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
      1, [8, 17]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 2, 3] 2 0 0`. -/
noncomputable def group198 : Group := ⟨.vertex true [2, 3, 2, 3] 2 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [13]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [11]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [12]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 2 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
      1, [8, 17]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 2, 3] 3 0 0`. -/
noncomputable def group199 : Group := ⟨.vertex true [2, 3, 2, 3] 3 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [13]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [11]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [12]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 3 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
      1, [8, 17]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 3, 2] 1 0 0`. -/
noncomputable def group200 : Group := ⟨.vertex true [2, 3, 3, 2] 1 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 1 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
      1, [8, 17]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 3, 2] 2 0 0`. -/
noncomputable def group201 : Group := ⟨.vertex true [2, 3, 3, 2] 2 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 2 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
      1, [8, 17]⟩]⟩
/-- The products with the long factor `.vertex true [2, 3, 3, 2] 3 0 0`. -/
noncomputable def group202 : Group := ⟨.vertex true [2, 3, 3, 2] 3 0 0, 4096, [
  ⟨(-1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [16]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [14]⟩,
  ⟨(-1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 3 0 0]), -64, [15]⟩,
  ⟨(1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
      1, [8, 17]⟩]⟩
/-- The blocks from the place 120 on. -/
noncomputable def blocks2 : List Block := [
  .group group147,
  .group group149,
  .group group152,
  .group group155,
  .group group156,
  .group group157,
  .group group158,
  .group group159,
  .group group160,
  .group group161,
  .group group162,
  .group group163,
  .group group164,
  .group group165,
  .group group166,
  .group group167,
  .group group168,
  .group group169,
  .group group170,
  .group group171,
  .group group172,
  .group group173,
  .group group174,
  .group group175,
  .group group176,
  .group group177,
  .group group178,
  .group group179,
  .group group180,
  .group group181,
  .group group182,
  .group group183,
  .group group184,
  .group group185,
  .group group186,
  .group group187,
  .group group188,
  .group group189,
  .group group190,
  .group group191,
  .group group192,
  .group group193,
  .group group197,
  .group group198,
  .group group199,
  .group group200,
  .group group201,
  .group group202]
/-- The blocks from the place 60 on. -/
noncomputable def blocks1 : List Block := 
  .group group57 ::
  .group group58 ::
  .group group59 ::
  .group group60 ::
  .group group61 ::
  .group group62 ::
  .group group63 ::
  .group group64 ::
  .group group65 ::
  .group group66 ::
  .group group67 ::
  .group group68 ::
  .group group69 ::
  .group group70 ::
  .group group71 ::
  .group group72 ::
  .group group73 ::
  .group group74 ::
  .group group77 ::
  .group group79 ::
  .group group80 ::
  .group group81 ::
  .group group85 ::
  .group group86 ::
  .group group87 ::
  .group group88 ::
  .group group89 ::
  .group group92 ::
  .group group94 ::
  .group group95 ::
  .group group97 ::
  .group group98 ::
  .group group101 ::
  .group group102 ::
  .group group104 ::
  .group group105 ::
  .group group107 ::
  .group group108 ::
  .group group111 ::
  .group group112 ::
  .group group114 ::
  .group group115 ::
  .group group116 ::
  .group group120 ::
  .group group121 ::
  .group group122 ::
  .group group123 ::
  .group group124 ::
  .group group127 ::
  .group group129 ::
  .group group130 ::
  .group group132 ::
  .group group133 ::
  .group group136 ::
  .group group137 ::
  .group group139 ::
  .group group140 ::
  .group group142 ::
  .group group143 ::
  .group group146 ::
  blocks2
/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := 
  .word (bare 2 [0, 1, 0, 2, 1, 3, 2, 3] 1) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 1) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 7) ::
  .word (bare 2 [1, 0, 0, 2, 1, 3, 3, 2] 1) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 2, 3] 2) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 2) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 6) ::
  .word (bare 2 [1, 0, 0, 2, 1, 3, 3, 2] 2) ::
  .word (bare 1 [0, 1, 0, 2, 1, 3, 2, 3] 4) ::
  .word (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 4) ::
  .word (bare 1 [1, 0, 0, 2, 1, 3, 3, 2] 4) ::
  .group group3 ::
  .group group4 ::
  .group group6 ::
  .group group7 ::
  .group group10 ::
  .group group11 ::
  .group group12 ::
  .group group13 ::
  .group group16 ::
  .group group17 ::
  .group group18 ::
  .group group19 ::
  .group group20 ::
  .group group21 ::
  .group group22 ::
  .group group23 ::
  .group group24 ::
  .group group25 ::
  .group group26 ::
  .group group27 ::
  .group group28 ::
  .group group29 ::
  .group group30 ::
  .group group31 ::
  .group group32 ::
  .group group33 ::
  .group group34 ::
  .group group35 ::
  .group group36 ::
  .group group37 ::
  .group group38 ::
  .group group39 ::
  .group group40 ::
  .group group41 ::
  .group group42 ::
  .group group43 ::
  .group group44 ::
  .group group45 ::
  .group group46 ::
  .group group47 ::
  .group group48 ::
  .group group49 ::
  .group group50 ::
  .group group51 ::
  .group group52 ::
  .group group53 ::
  .group group54 ::
  .group group55 ::
  .group group56 ::
  blocks1

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 0.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 0).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel
end
end QED.FourLoop.GroupV.OtherFive.Host0
