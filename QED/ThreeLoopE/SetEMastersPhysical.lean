/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Final
public import QED.ThreeLoopE.SetEMastersI1Def
public import QED.ThreeLoopE.SetEMastersI4Def
public import QED.ThreeLoopE.SetEMastersI6Master
public import QED.ThreeLoopE.SetEMastersI7Master
public import QED.ThreeLoopE.SetEMastersI10Def
public import QED.ThreeLoopE.SetEMastersI17Def

/-!
# The physical masters of set (e)

`QED.ThreeLoopE.setEPhysicalMasters` is the record of the seventeen Laporta–Remiddi masters of
set (e) as integrals, in the common normalization `Iⱼ C(ε)⁻¹`. The eleven masters shared with
set (d) are those of `QED.ThreeLoopD.setDPhysicalMasters`. The other six are defined in
`QED/ThreeLoopE/SetEMastersI1Def.lean`, `QED/ThreeLoopE/SetEMastersI4Def.lean`,
`QED/ThreeLoopE/SetEMastersI6Master.lean`, `QED/ThreeLoopE/SetEMastersI7Master.lean`,
`QED/ThreeLoopE/SetEMastersI10Def.lean` and `QED/ThreeLoopE/SetEMastersI17Def.lean`.
-/

@[expose] public section

open QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The Laporta–Remiddi masters of set (e) in their common Laurent normalization. -/
noncomputable def setEPhysicalMasters : SetEMasters where
  toSetDMasters := setDPhysicalMasters
  I1 := setEMasterI1
  I4 := setEMasterI4
  I6 := setEMasterI6
  I7 := setEMasterI7
  I10 := setEMasterI10
  I17 := setEMasterI17

@[simp] theorem setEPhysicalMasters_toSetDMasters :
    setEPhysicalMasters.toSetDMasters = setDPhysicalMasters := rfl

theorem setEPhysicalMasters_I1 : setEPhysicalMasters.I1 = setEMasterI1 := rfl

theorem setEPhysicalMasters_I3 : setEPhysicalMasters.I3 = setDMasterI3 := rfl

theorem setEPhysicalMasters_I4 : setEPhysicalMasters.I4 = setEMasterI4 := rfl

theorem setEPhysicalMasters_I6 : setEPhysicalMasters.I6 = setEMasterI6 := rfl

theorem setEPhysicalMasters_I7 : setEPhysicalMasters.I7 = setEMasterI7 := rfl

theorem setEPhysicalMasters_I10 : setEPhysicalMasters.I10 = setEMasterI10 := rfl

theorem setEPhysicalMasters_I12 : setEPhysicalMasters.I12 = setDMasterI12 := rfl

theorem setEPhysicalMasters_I14 : setEPhysicalMasters.I14 = setDMasterI14 := rfl

theorem setEPhysicalMasters_I16 : setEPhysicalMasters.I16 = setDMasterI16 := rfl

theorem setEPhysicalMasters_I17 : setEPhysicalMasters.I17 = setEMasterI17 := rfl

theorem setEPhysicalMasters_I18 : setEPhysicalMasters.I18 = setDMasterI18 := rfl

end QED.ThreeLoopE
