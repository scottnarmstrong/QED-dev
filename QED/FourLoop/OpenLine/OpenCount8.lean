/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEntries

/-! # Counts of open representatives, including arbitrary counterterm levels -/

@[expose] public section
namespace QED.OpenCatalogue


theorem count8 : tally 9 8 = (300, 0, 0, 0, 300, 0) := by decide +kernel

end QED.OpenCatalogue
end
