/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Tables

/-!
# The tests of the shared tables

* `tab_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Long.System2

/-- The certificates of the null combinations. -/
@[expose] noncomputable def nulls : List SysRows :=
  []

theorem written_ok : allFrom (tab.writtenOk N label) 0 462 = true := by
  decide +kernel

theorem terms_ok : allFrom tab.termsOk 462 nulls.length = true := by
  decide +kernel

theorem nulls_ok : NullsOk tab 462 462 nulls :=
  trivial

theorem tab_ok : tab.Ok N label nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := written_ok
  count := by decide +kernel
  terms := terms_ok
  nulls := nulls_ok

end QED.FourLoop.LoopC.NumC.Long.System2
