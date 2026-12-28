/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.AddTables

/-!
# The tests of the shared tables

* `add_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

/-- The certificates of the null combinations. -/
@[expose] noncomputable def add_nulls : List SysRows :=
  []

theorem add_written_ok : allFrom (add.writtenOk N label) 0 4927 = true := by
  decide +kernel

theorem add_terms_ok : allFrom add.termsOk 4927 add_nulls.length = true := by
  decide +kernel

theorem add_nulls_ok : NullsOk add 4927 4927 add_nulls :=
  trivial

theorem add_ok : add.Ok N label add_nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := add_written_ok
  count := by decide +kernel
  terms := add_terms_ok
  nulls := add_nulls_ok

end QED.FourLoop.LoopC.NumC.System8
