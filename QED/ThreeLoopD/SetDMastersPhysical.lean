/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMasters
public import QED.ThreeLoopD.SetDMastersI2Final
public import QED.ThreeLoopD.SetDMastersI3Uncond
public import QED.ThreeLoopD.SetDMastersI5Final
public import QED.ThreeLoopD.SetDMastersI8R4
public import QED.ThreeLoopD.SetDMastersI9RemKuWire
public import QED.ThreeLoopD.SetDMastersI12Final
public import QED.ThreeLoopD.SetDMastersI13R4
public import QED.ThreeLoopD.SetDMastersGamma2
public import QED.ThreeLoopD.SetDMastersI15Final
public import QED.ThreeLoopD.SetDMastersGamma

/-!
# Set (d): the master expansions of the physical masters

All eleven set (d) masters have their truncated Laurent expansions unconditionally, so the
physical master record satisfies `SetDMasters.Expansions`, and the set (d) master combination
tends to the Jegerlehner–Nyffeler closed form `a1SixSetDJN` as `ε → 0`.
-/

@[expose] public section

open Filter Topology

namespace QED.ThreeLoopD

/-- The eleven physical set (d) masters have their truncated Laurent expansions. -/
theorem setDPhysicalMasters_expansions : setDPhysicalMasters.Expansions where
  I2 := hasTruncLaurent_setDMasterI2
  I3 := hasTruncLaurent_setDMasterI3
  I5 := hasTruncLaurent_setDMasterI5
  I8 := hasTruncLaurent_setDMasterI8
  I9 := hasTruncLaurent_setDMasterI9
  I12 := hasTruncLaurent_setDMasterI12
  I13 := hasTruncLaurent_setDMasterI13
  I14 := hasTruncLaurent_setDMasterI14
  I15 := hasTruncLaurent_setDMasterI15
  I16 := hasTruncLaurent_setDMasterI16
  I18 := hasTruncLaurent_setDMasterI18

/-- **Set (d) in dimensional regularization**: the master combination of the physical masters
tends to `a1SixSetDJN` as `ε → 0`, `ε ≠ 0`. -/
theorem tendsto_setDCombination_physical :
    Tendsto (setDCombination setDPhysicalMasters) (𝓝[≠] (0 : ℂ)) (𝓝 (a1SixSetDJN : ℂ)) :=
  setDPhysicalMasters_expansions.tendsto

end QED.ThreeLoopD
