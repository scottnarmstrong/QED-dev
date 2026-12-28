/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.WideTables

/-!
# The tests of the shared tables

* `wide_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

/-- The certificates of the null combinations. -/
@[expose] noncomputable def wide_nulls : List SysRows :=
  []

theorem wide_written_ok : allFrom (wide.writtenOk N label) 0 4927 = true := by
  decide +kernel

theorem wide_terms_ok : allFrom wide.termsOk 4927 wide_nulls.length = true := by
  decide +kernel

theorem wide_nulls_ok : NullsOk wide 4927 4927 wide_nulls :=
  trivial

theorem wide_ok : wide.Ok N label wide_nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := wide_written_ok
  count := by decide +kernel
  terms := wide_terms_ok
  nulls := wide_nulls_ok

end QED.FourLoop.LoopC.NumC.System8
