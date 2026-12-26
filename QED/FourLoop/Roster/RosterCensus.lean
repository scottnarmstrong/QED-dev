/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignTally
public import QED.FourLoop.Roster.RosterMain
public import QED.FourLoop.Results.Seven

/-!
# The signed, separately selected part of order nine

Membership is proved for every listed row. The final difference is kept
until the coverage theorem for arbitrary graded inputs is available.
-/

@[expose] public section

open QED.OrderNine QED.OrderNine.Campaign
namespace QED.OrderNine.Campaign.Ledger


def signedCounts : List (ℕ × ℕ) :=
  [(3,9),(15,53),(36,153),(6,54),(12,153),(150,825),(18,54),(60,108),(48,78),(18,18)]

theorem counts : childCounts roster = signedCounts := by decide +kernel

theorem census :
    childCounts roster = signedCounts ∧
    ((childCounts roster).map Prod.fst).sum = 366 ∧
    ((childCounts roster).map Prod.snd).sum = 1505 ∧
    total = knownPart + (openSector +
      (∑ j ∈ fresh.toFinset,signed roster j) + pending roster) := by
  refine ⟨counts,?_,?_,accounted roster⟩
  all_goals rw [counts]; decide +kernel

theorem scope :
    (Seven.ia ++ Seven.ib).length + ((childCounts roster).map Prod.fst).sum +
      (OpenCatalogue.entries 9 9).length = 891 ∧
    27 + 54 + ((childCounts roster).map Prod.snd).sum +
      (∑ n ∈ Finset.range 10, (OpenCatalogue.entries 9 n).length) = 3098 := by
  rw [List.length_append,Seven.counts.1,Seven.counts.2.1,census.2.1,census.2.2.1,
    OpenCatalogue.size.1,OpenCatalogue.size.2]
  decide

end QED.OrderNine.Campaign.Ledger
end
