/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Maps
public import QED.FourLoop.LoopA.Certificate
public import QED.FourLoop.LoopA.FunctionConv
public import QED.FourLoop.LoopA.RestConv
public import QED.FourLoop.LoopA.TargetSides
public import QED.FourLoop.LoopA.CertificateText
public meta import QED.FourLoop.LoopA.CertificateText

/-!
# The shared tables of the certificate for the target

* `tab`: the shared tables of the relations, moves and functions, `ready`: their tests.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.Target

open QED.DimReg.GaussCert QED.FourLoop.LoopA.Families QED.FourLoop.LoopB.NumberB

/-- The combinations behind the functions in the shared tables. -/
noncomputable def X (i : ℕ) : QED.Algebra.RowCert.Side := targetSides i

/-- The number of these combinations. -/
def M : ℕ := 2

mass_tables tab 82 54 19 23 16 mv labels "
000 001 002 004 010 011 012 014 020 021 022 024 100 101 102 104 110 111 112 114 120 121 122 124"
  targetLow targetHigh

theorem tab_ok : SysTab.Ok label X M tab where
  box := by decide +kernel
  shared :=
    { noTerm := QED.Algebra.RowCert.blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := by decide +kernel
  count := by decide +kernel

/-- **The shared tables have passed all tests.** -/
theorem ready : SysTab.Ready label X M tab convAll where
  conv := convLab_of_convAll
  labels := label_conv
  tab := tab_ok
  moves := ⟨_, maps_good, mv_ok⟩

end QED.FourLoop.LoopA.Target

end
