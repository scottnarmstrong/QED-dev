/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.EndRanks
public import QED.FourLoop.GroupV.Bases
public import QED.FourLoop.GroupV.OtherFive.EndHosts

/-!
# The ranks of all sets of lines of the families for the other five sets

The table `rankTable k` of the ranks of all sets of lines of the host `k` is proved for all hosts in
`QED.FourLoop.GroupV.EndRanks`. The further families have the lines of the host `hostOf k`.

* `rankTable_ok`: the tables pass the check with the bases of each of the 124 families.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The host with the same lines. -/
def hostOf (k : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 0, 3, 0, 1, 1, 14, 1, 5, 10, 1, 1,
   6, 9, 9, 4, 11, 10, 2, 2, 1, 4, 5, 5, 5, 5, 9, 14, 0, 1, 1, 4, 4, 4, 5, 6, 8, 8, 8, 8, 8, 8, 8,
   8, 8, 8, 9, 9, 9, 10, 10, 1, 1, 9, 9, 9, 6, 4, 6, 14, 9, 15, 6, 4, 4, 9, 4, 9, 8, 8, 8, 8, 9,
   10, 9, 9, 5, 5, 10, 8, 8, 10, 10, 2, 8, 8, 10, 11, 4, 4, 8, 6, 15, 6, 6, 15, 15, 9, 10, 9, 10,
   10, 10, 6, 4, 4, 8].getD k 0

/-- The host of a family is one of the seventeen hosts. -/
theorem hostOf_lt : ∀ k : Fin 124, hostOf k < 17 := by decide

/-- The lines of a family have the loop momenta of the lines of its host. -/
theorem hostOf_lines : ∀ k : Fin 124, ((List.range (probAll.sec k).N).map fun i =>
    (i, (List.range 4).map fun j => ((probAll.sec k).var i).u.getD j 0)) =
      (List.range (prob.sec (hostOf k)).N).map fun i =>
        (i, (List.range 4).map fun j => ((prob.sec (hostOf k)).var i).u.getD j 0) := by
  decide +kernel

/-- The bases of a family are those of its host. -/
theorem bases_eq (k : Fin 124) : probAll.bases k = baseTable (hostOf k) := by
  rw [baseTable_eq ⟨hostOf k, hostOf_lt k⟩]
  exact congrArg (basesL 4 [] [] 4) (hostOf_lines k)

/-- **The tables of ranks are right** for each family. -/
theorem rankTable_ok (k : Fin 124) :
    rankOk (probAll.sec k).N (probAll.bases k) (rankTable (hostOf k)) = true := by
  rw [bases_eq, show (probAll.sec k).N = 11 by revert k; decide]
  exact rankTable_host ⟨hostOf k, hostOf_lt k⟩

end QED.FourLoop.GroupV.OtherFive

end
