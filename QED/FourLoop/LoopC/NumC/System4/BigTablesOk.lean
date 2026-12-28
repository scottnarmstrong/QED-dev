/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.BigTables

/-!
# The tests of the shared tables

* `big_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System4

/-- The certificates of the null combinations. -/
@[expose] noncomputable def big_nulls : List SysRows :=
  []

theorem big_written_ok : allFrom (big.writtenOk N label) 0 4747 = true := by
  decide +kernel

theorem big_terms_ok : allFrom big.termsOk 4747 big_nulls.length = true := by
  decide +kernel

theorem big_nulls_ok : NullsOk big 4747 4747 big_nulls :=
  trivial

theorem big_ok : big.Ok N label big_nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := big_written_ok
  count := by decide +kernel
  terms := big_terms_ok
  nulls := big_nulls_ok

end QED.FourLoop.LoopC.NumC.System4
