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
# The terms of the sets 1, 2, 4, 5 and 6 on the host 1: 24 words and 40 products in 38 groups

Written by a program.
-/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels
    QED.FourLoop.LineTrace.PackedSound.Groups

namespace QED.FourLoop.GroupV.OtherFive.Host1
noncomputable section

/-- The products with the long factor `.mass [1, 2, 3, 1, 2, 3] 0`. -/
noncomputable def group205 : Group := ⟨.mass [1, 2, 3, 1, 2, 3] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 1, 2, 3] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 1, 2, 3] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.mass [1, 2, 3, 3, 2, 1] 0`. -/
noncomputable def group206 : Group := ⟨.mass [1, 2, 3, 3, 2, 1] 0, 256, [
  ⟨(-1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 3, 2, 1] 0]), -1, [4]⟩,
  ⟨(-1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 3, 2, 1] 0]), -1, [3]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 1 0 0`. -/
noncomputable def group208 : Group := ⟨.vertex false [1, 2, 3, 1, 2, 3] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 2, 3] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 2 0 0`. -/
noncomputable def group209 : Group := ⟨.vertex false [1, 2, 3, 1, 2, 3] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 2, 3] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 3 0 0`. -/
noncomputable def group210 : Group := ⟨.vertex false [1, 2, 3, 1, 2, 3] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 2, 3] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 4 0 0`. -/
noncomputable def group211 : Group := ⟨.vertex false [1, 2, 3, 1, 2, 3] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 2, 3] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 5 0 0`. -/
noncomputable def group212 : Group := ⟨.vertex false [1, 2, 3, 1, 2, 3] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 1, 2, 3] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 1 0 0`. -/
noncomputable def group213 : Group := ⟨.vertex false [1, 2, 3, 3, 2, 1] 1 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 2, 1] 1 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 2 0 0`. -/
noncomputable def group214 : Group := ⟨.vertex false [1, 2, 3, 3, 2, 1] 2 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 2, 1] 2 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 3 0 0`. -/
noncomputable def group215 : Group := ⟨.vertex false [1, 2, 3, 3, 2, 1] 3 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 2, 1] 3 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 4 0 0`. -/
noncomputable def group216 : Group := ⟨.vertex false [1, 2, 3, 3, 2, 1] 4 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 2, 1] 4 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 5 0 0`. -/
noncomputable def group217 : Group := ⟨.vertex false [1, 2, 3, 3, 2, 1] 5 0 0, 256, [
  ⟨(-1, [.vertex false [1, 2, 3, 3, 2, 1] 5 0 0, .vertex true [0, 0] 1 0 0]), -1, [2]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 1 0 0`. -/
noncomputable def group221 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 1 0 1`. -/
noncomputable def group222 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 0 0`. -/
noncomputable def group224 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 0 1`. -/
noncomputable def group225 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 1 0`. -/
noncomputable def group226 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 0 0`. -/
noncomputable def group227 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 0 1`. -/
noncomputable def group228 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 3 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 1 0`. -/
noncomputable def group229 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 3 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 0 0`. -/
noncomputable def group230 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 0 1`. -/
noncomputable def group231 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 1 0`. -/
noncomputable def group232 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 5 0 0`. -/
noncomputable def group233 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 5 1 0`. -/
noncomputable def group235 : Group := ⟨.vertex true [1, 2, 3, 1, 2, 3] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 1, 2, 3] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 1 0 0`. -/
noncomputable def group236 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 1 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 1 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 1 0 1`. -/
noncomputable def group237 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 1 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 1 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 0 0`. -/
noncomputable def group239 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 2 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 2 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 0 1`. -/
noncomputable def group240 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 2 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 2 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 1 0`. -/
noncomputable def group241 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 2 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 2 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 0 0`. -/
noncomputable def group242 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 3 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 3 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 0 1`. -/
noncomputable def group243 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 3 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 3 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 1 0`. -/
noncomputable def group244 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 3 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 3 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 0 0`. -/
noncomputable def group245 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 4 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 4 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 0 1`. -/
noncomputable def group246 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 4 0 1, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 4 0 1, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 1 0`. -/
noncomputable def group247 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 4 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 4 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 5 0 0`. -/
noncomputable def group248 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 5 0 0, 64, [
  ⟨(-1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 5 0 0]), -1, [1]⟩]⟩
/-- The products with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 5 1 0`. -/
noncomputable def group250 : Group := ⟨.vertex true [1, 2, 3, 3, 2, 1] 5 1 0, 64, [
  ⟨(-1, [.vertex true [1, 2, 3, 3, 2, 1] 5 1 0, .mass [0, 0] 0]), -1, [0]⟩]⟩
/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 7),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 1),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 7),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 1),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 6),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 2),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 6),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 2),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 4),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 4),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 5),
  .word (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 5),
  .word (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 5),
  .word (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 3),
  .group group205,
  .group group206,
  .group group208,
  .group group209,
  .group group210,
  .group group211,
  .group group212,
  .group group213,
  .group group214,
  .group group215,
  .group group216,
  .group group217,
  .group group221,
  .group group222,
  .group group224,
  .group group225,
  .group group226,
  .group group227,
  .group group228,
  .group group229,
  .group group230,
  .group group231,
  .group group232,
  .group group233,
  .group group235,
  .group group236,
  .group group237,
  .group group239,
  .group group240,
  .group group241,
  .group group242,
  .group group243,
  .group group244,
  .group group245,
  .group group246,
  .group group247,
  .group group248,
  .group group250]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 1.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 1).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel
end
end QED.FourLoop.GroupV.OtherFive.Host1
