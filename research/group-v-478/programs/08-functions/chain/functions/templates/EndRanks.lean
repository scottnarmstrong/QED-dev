/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@if sharedranks@@
public import QED.FourLoop.GroupV.EndRanks
@@else@@
public import QED.FourLoop.Ends.RankFast
@@fi@@
public import QED.FourLoop.GroupV.Bases
public import @@NS@@.EndHosts
@@if sharedranks@@
@@else@@
import Mathlib.Tactic.FinCases
@@fi@@

/-!
# The ranks of all sets of lines of the families for @@NAME@@

@@if sharedranks@@
The table `rankTable k` of the ranks of all sets of lines of the host `k` is proved for all hosts in
`QED.FourLoop.GroupV.EndRanks`. The further families have the lines of the host `hostOf k`.
@@else@@
`rankTable k` has four bits for each of the 2048 sets of lines of the host `k`: the rank of their
loop momenta. The further families have the lines of the host `hostOf k`.
@@fi@@

* `rankTable_ok`: the tables pass the check with the bases of each of the @@NFAM@@ families.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace @@NS@@

/-- The host with the same lines. -/
def hostOf (k : ℕ) : ℕ :=
  [@@hosts@@].getD k 0

/-- The host of a family is one of the seventeen hosts. -/
theorem hostOf_lt : ∀ k : Fin @@NFAM@@, hostOf k < 17 := by decide

/-- The lines of a family have the loop momenta of the lines of its host. -/
theorem hostOf_lines : ∀ k : Fin @@NFAM@@, ((List.range (probAll.sec k).N).map fun i =>
    (i, (List.range 4).map fun j => ((probAll.sec k).var i).u.getD j 0)) =
      (List.range (prob.sec (hostOf k)).N).map fun i =>
        (i, (List.range 4).map fun j => ((prob.sec (hostOf k)).var i).u.getD j 0) := by
  decide +kernel

/-- The bases of a family are those of its host. -/
theorem bases_eq (k : Fin @@NFAM@@) : probAll.bases k = baseTable (hostOf k) := by
  rw [baseTable_eq ⟨hostOf k, hostOf_lt k⟩]
  exact congrArg (basesL 4 [] [] 4) (hostOf_lines k)

@@if sharedranks@@
@@else@@
@@tables@@/-- The ranks of the sets of lines of a host. -/
def rankTable (h : ℕ) : ℕ :=
  [@@names@@].getD h 0

/-- The table of ranks of each host passes its check. -/
theorem rankTable_host (h : Fin 17) : rankOk 11 (baseTable h) (rankTable h) = true := by
  fin_cases h
  exacts [@@proofs@@]

@@fi@@
/-- **The tables of ranks are right** for each family. -/
theorem rankTable_ok (k : Fin @@NFAM@@) :
    rankOk (probAll.sec k).N (probAll.bases k) (rankTable (hostOf k)) = true := by
  rw [bases_eq, show (probAll.sec k).N = 11 by revert k; decide]
  exact rankTable_host ⟨hostOf k, hostOf_lt k⟩

end @@NS@@

end
