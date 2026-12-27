/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceTable
public import QED.FourLoop.SetOneD.ValueGraphs

/-! # Trace tables: the last seven of the 15 words of `bareWords` -/

@[expose] public section
open QED.FourLoop.QuenchedLoop.Euclid
namespace QED.FourLoop.QuenchedLoop.Trace

/-- The computed traces agree with the tables, for
the last seven of the 15 words of `bareWords`. -/
theorem words_two : ∀ l ∈ bareWords.drop 8,
    agrees (rawTable l) (target l) = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Trace
end
