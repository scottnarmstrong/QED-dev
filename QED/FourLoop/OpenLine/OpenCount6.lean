/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEntries

/-! # Counts of open representatives, including arbitrary counterterm levels -/

@[expose] public section
namespace QED.OpenCatalogue


theorem count0 : tally 9 0 = (0, 0, 0, 0, 0, 0) := by decide +kernel


theorem count1 : tally 9 1 = (1, 1, 0, 0, 0, 0) := by decide +kernel


theorem count2 : tally 9 2 = (0, 0, 0, 0, 0, 0) := by decide +kernel


theorem count3 : tally 9 3 = (10, 0, 10, 0, 0, 0) := by decide +kernel


theorem count4 : tally 9 4 = (20, 0, 20, 0, 0, 0) := by decide +kernel


theorem count5 : tally 9 5 = (105, 0, 15, 90, 0, 0) := by decide +kernel


theorem count6 : tally 9 6 = (148, 0, 4, 144, 0, 0) := by decide +kernel

end QED.OpenCatalogue
end
