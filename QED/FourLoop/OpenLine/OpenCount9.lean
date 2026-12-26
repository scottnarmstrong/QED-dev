/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEntries

/-! # Counts of open representatives, including arbitrary counterterm levels -/

@[expose] public section
namespace QED.OpenCatalogue


theorem count9 : tally 9 9 = (518, 0, 0, 0, 0, 518) := by decide +kernel

end QED.OpenCatalogue
end
