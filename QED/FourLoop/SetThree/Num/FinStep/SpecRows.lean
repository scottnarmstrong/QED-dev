/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Rows
public import QED.FourLoop.SetThree.Num.CtRed.Slopes
public import QED.FourLoop.SetThree.Num.FinStep.SpecBase

/-!
# The raised labels in the derivatives of the masters

Generated file.

Eight labels with a raised massive line in the derivatives of the masters, each with
its exact relation, with the coefficients in `t = d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

open CtRed

/-- The exact row of the label `1745525237354`, in `t = d - 4`. -/
def ex1745525237354 : PRow := ⟨6, [0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0x1e020103]⟩

/-- The label `1745525237354` by the independent integrals. -/
theorem lab1745525237354 : LabEq 1745525237354 ex1745525237354 :=
  .of_rel (-1) der40_00303 (by unfold qM1J40; isFacs) (by decide +kernel)

/-- The exact row of the label `1745475757946`, in `t = d - 4`. -/
def ex1745475757946 : PRow := ⟨6, [0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0x1e020103]⟩

/-- The label `1745475757946` by the independent integrals. -/
theorem lab1745475757946 : LabEq 1745475757946 ex1745475757946 :=
  .of_rel (-1) der40_11010 (by unfold qM1J40; isFacs) (by decide +kernel)

/-- The exact row of the label `1745493714538`, in `t = d - 4`. -/
def ex1745493714538 : PRow := ⟨6, [0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x1e020103]⟩

/-- The label `1745493714538` by the independent integrals. -/
theorem lab1745493714538 : LabEq 1745493714538 ex1745493714538 :=
  .of_rel (-1) der40_00221 (by unfold qM1J40; isFacs) (by decide +kernel)

/-- The exact row of the label `1745525245544`, in `t = d - 4`. -/
def ex1745525245544 : PRow := ⟨1, [1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20103, 0, 0,
  0x1e9a4030203, 0, 0, 0xc8010204]⟩

/-- The label `1745525245544` by the independent integrals. -/
theorem lab1745525245544 : LabEq 1745525245544 ex1745525245544 :=
  .of_rel (1) der22_00303 (by unfold qM1J22; isFacs) (by decide +kernel)

/-- The exact row of the label `1745475766136`, in `t = d - 4`. -/
def ex1745475766136 : PRow := ⟨1, [1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20103, 0, 0,
  0x1e9a4030203, 0, 0, 0xc8010204]⟩

/-- The label `1745475766136` by the independent integrals. -/
theorem lab1745475766136 : LabEq 1745475766136 ex1745475766136 :=
  .of_rel (1) der22_11010 (by unfold qM1J22; isFacs) (by decide +kernel)

/-- The exact row of the label `1745493722728`, in `t = d - 4`. -/
def ex1745493722728 : PRow := ⟨1, [1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20103, 0, 0,
  0x1e9a4030203, 0, 0, 0xc8010204]⟩

/-- The label `1745493722728` by the independent integrals. -/
theorem lab1745493722728 : LabEq 1745493722728 ex1745493722728 :=
  .of_rel (1) der22_00221 (by unfold qM1J22; isFacs) (by decide +kernel)

/-- The exact row of the label `1814213072534`, in `t = d - 4`. -/
def ex1814213072534 : PRow := ⟨2, [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20106, 0, 0, 0, 0, 0, 0x38a1020708103040030307, 0, 0,
  0x3e8c7e11265208c4210050305]⟩

/-- The label `1814213072534` by the independent integrals. -/
theorem lab1814213072534 : LabEq 1814213072534 ex1814213072534 :=
  .of_rel (1) red30021 (by unfold dS30021; isFacs) (by decide +kernel)

/-- The exact row of the label `1814213138054`, in `t = d - 4`. -/
def ex1814213138054 : PRow := ⟨2, [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x630830820820040206, 0xe002800020207, 0, 0,
  0x445182038c102040030307, 0, 0, 0x50c08070c080020308, 0, 0x1da98770420998820820820050306,
  0x8b2132424884210040305]⟩

/-- The label `1814213138054` by the independent integrals. -/
theorem lab1814213138054 : LabEq 1814213138054 ex1814213138054 :=
  .of_rel (-1) red20121 (by unfold dS20121; isFacs) (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
