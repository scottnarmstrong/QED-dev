/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Relation
public import QED.FourLoop.LoopA.Families

/-!
# The labels of the 57 functions of the squared mass

* `labels`, `label i`: the packed labels of the functions, in the two families of `prob`;
* `lab d T κ`: the value of a label in the dimension `d` at the squared mass `T`;
* `pow i`: the power of `T` with which the function stays bounded for `T → 0`.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

/-- The labels of the 57 functions. -/
def labels : List ℕ := [
  0x66666977777777, 0x166666977777777, 0x66666967877777, 0x66666977767777, 0x166666978677777,
  0x66666966977777, 0x66666987767777, 0x66666977777776, 0x66666977777677, 0x66666977877677,
  0x66666977777767, 0x66666977877767, 0x66666977768776, 0x166666977777677, 0x166666977777687,
  0x66666977786677, 0x66666976877677, 0x66666977777768, 0x166666966977777, 0x166666967877776,
  0x166666977787677, 0x166666977777767, 0x66666977777678, 0x166666977877676, 0x66666976867777,
  0x66666977867776, 0x66666967886677, 0x66666978776677, 0x66666967886678, 0x66666987767677,
  0x66666986867677, 0x66666976878677, 0x66666976876678, 0x66666976976678, 0x66666976888667,
  0x66666978687667, 0x66666978796667, 0x66666967877776, 0x66666977767778, 0x66666967878776,
  0x66666966986678, 0x66666976866778, 0x66666966987677, 0x66666966998667, 0x66666987766678,
  0x66666977877676, 0x66666968887676, 0x66666976887668, 0x66666968896676, 0x6666697868666a,
  0x66666988686667, 0x66666986866678, 0x66666978686668, 0x66666978686669, 0x66666968886676,
  0x66666967896668, 0x66666966996669]

/-- The label of a function. -/
def label (i : Fin 57) : ℕ := labels.getD i 0

/-- The value of a label in the dimension `d` at the squared mass `T`. -/
noncomputable abbrev lab (d T : ℝ) : ℕ → ℂ := prob.packVal 14 d T

/-- The powers of `T` that make the functions bounded at `T = 0`. -/
def pow (i : Fin 57) : ℕ := [
  1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1,
  1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 1, 1].getD i 0

end QED.FourLoop.LoopA

end
