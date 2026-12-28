/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.HugeTables

/-!
# The tests of the shared tables

* `huge_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

/-- The certificates of the null combinations. -/
@[expose] noncomputable def huge_nulls : List SysRows :=
  []

theorem huge_written_ok : allFrom (huge.writtenOk N label) 0 4747 = true := by
  decide +kernel

theorem huge_terms_ok : allFrom huge.termsOk 4747 huge_nulls.length = true := by
  decide +kernel

theorem huge_nulls_ok : NullsOk huge 4747 4747 huge_nulls :=
  trivial

theorem huge_ok : huge.Ok N label huge_nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := huge_written_ok
  count := by decide +kernel
  terms := huge_terms_ok
  nulls := huge_nulls_ok

end QED.FourLoop.LoopC.NumC.System5
