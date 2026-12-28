/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.TopTables

/-!
# The tests of the shared tables

* `top_ok`: the terms belong to the relations and moves, the blocks are the functions, their
  derivatives and the null combinations, and these are null.
-/

public section

open QED.Algebra.RowCert QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System3

/-- The certificates of the null combinations. -/
@[expose] noncomputable def top_nulls : List SysRows :=
  []

theorem top_written_ok : allFrom (top.writtenOk N label) 0 4658 = true := by
  decide +kernel

theorem top_terms_ok : allFrom top.termsOk 4658 top_nulls.length = true := by
  decide +kernel

theorem top_nulls_ok : NullsOk top 4658 4658 top_nulls :=
  trivial

theorem top_ok : top.Ok N label top_nulls where
  box := by decide +kernel
  shared :=
    { noTerm := blockAt_constBlock _
      terms := by decide +kernel
      srcs := by decide +kernel }
  written := top_written_ok
  count := by decide +kernel
  terms := top_terms_ok
  nulls := top_nulls_ok

end QED.FourLoop.LoopC.NumC.System3
