/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEntries

/-! # Counts of open representatives, including arbitrary counterterm levels -/

@[expose] public section
namespace QED.OpenCatalogue


theorem count7 : tally 9 7 = (410, 0, 0, 60, 350, 0) := by decide +kernel

end QED.OpenCatalogue
end
