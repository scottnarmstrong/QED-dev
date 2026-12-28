/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceLists

/-!
# The combination of labels for the function 211 at `x = 1`

* `terms`: the labels with their coefficients;
* `goal`: the same, packed, with one list for each family;
* `split`: the two are equal up to the order of the labels.

This file was written by a program.
-/

@[expose] public section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

/-- **The labels with their coefficients.** -/
def terms : List (ℕ × ℤ) := [
  (0x566668868676776, 13), (0x566668878676676, -3), (0x566668786786676, -2),
  (0x766687678776667, -2), (0x566668768786676, 12), (0x566686776867677, -4),
  (0x566668887677676, -2), (0x566676877a77666, -12), (0x566677766886776, -12),
  (0x566677766786777, 4), (0x566668877767766, -2), (0x566688676777766, 2),
  (0x566667886777676, -2), (0x666678677867767, -4), (0x666677777696677, -8),
  (0x566677777686677, -4), (0x566667876867776, 2), (0x666686777786676, 4),
  (0x6666876776a6767, -12), (0x666688677696767, -12), (0x566667986867676, -18),
  (0x566668887686676, -4), (0x566669878676676, 68), (0x666676877867677, 8),
  (0x566668768686677, -2), (0x566687768776677, 64), (0x566687867776677, 80),
  (0x566688777686667, 8), (0x766666a77787676, -136), (0x566689878667666, -48),
  (0x5666a8766876667, -336), (0x566699778667666, 96), (0x66667778776776, 4)]

/-- The labels of the family 0. -/
noncomputable def goal0 : Tab :=
  .cons 1 56 1 11 0x40466667778776776 <| .nil

/-- The labels of the family 5. -/
noncomputable def goal5 : Tab :=
  .cons 4 56 1 11 0x818cccd0ed0f0ccecff9999a1e19e199d9feb333443c33b33b40d66668868676776 <|
  .cons 4 56 1 11 0x7e8ccceeecd10ceecfd1999da1de9dd999ff33334443b3bb3b3fc66686776867677 <|
  .cons 4 56 1 11 0x7fcccccf10ceeeced00999a219d9dddd99ff3333443bbb3bb340466677766786777 <|
  .cons 4 56 1 11 0x7f8cccd110ed0ccecfb99999e61a19d9da0133333c3b433bbb3fc66677777686677 <|
  .cons 4 56 1 11 0x8a0ccd0f0ceeeccef10199a1dda1dd99ddff333343b434333bc4466669878676676 <|
  .cons 4 56 1 11 0x8c0ccd32ef0ccecccac199aa1d9a1d999de833344c3c333b3340866688777686667 <| .nil

/-- The labels of the family 6. -/
noncomputable def goal6 : Tab :=
  .cons 4 56 1 11 0x7e8ccd0eceed4cecf01199a19ddde199d9fc3333bbbbb4b33bbfc66678677867767 <|
  .cons 2 56 1 11 0x2043333b43bc33b3bbf466688677696767 <| .nil

/-- The labels of the family 7. -/
noncomputable def goal7 : Tab :=
  .cons 2 56 1 11 0x1bc3333353bbc3b3b3fe66687678776667 <| .nil

/-- **The packed combination**, one piece for each family. -/
noncomputable def goal : List (ℕ × Tab) := [(0, goal0), (5, goal5), (6, goal6), (7, goal7)]

/-- The packed combination has the labels of `terms`. -/
theorem split : ((List.range 4).flatMap fun i => packTarget [goal.getD i (0, .nil)]).Perm
    (terms.map fun q => (q.1, [(0, 0, q.2)])) := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Point.Rel211

end
