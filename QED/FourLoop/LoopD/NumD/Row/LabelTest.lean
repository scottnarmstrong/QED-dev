/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Deriv
public import QED.FourLoop.LoopD.NumD.Row.Names

/-!
# The derivatives in the test of the last leg

The test of the last leg uses the derivatives of the functions in the list `labels`, and it has the
multipliers of their equations in the list `labs`, one entry for each block.

* `labs_length`: there are as many entries as blocks, so no block is left out;
* `labels_mem`: every entry of `labels`, the number of the function with the decay of the
  derivative, is an entry of the list of the proved bounds.
-/

public section

namespace QED.FourLoop.LoopD.NumD.Row

theorem labs_length : stored.far.length = labs.length := by
  decide +kernel

theorem labels_mem : ∀ e ∈ labels, e ∈ Deriv.derivs := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row

end
