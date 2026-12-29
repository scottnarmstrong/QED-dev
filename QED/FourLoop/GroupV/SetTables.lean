/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HostTarget
public import QED.FourLoop.GroupV.SetOneTerms
public import QED.FourLoop.GroupV.SetTwoTerms
public import QED.FourLoop.GroupV.SetThreeTerms
public import QED.FourLoop.GroupV.SetFourTerms
public import QED.FourLoop.GroupV.SetFiveTerms
public import QED.FourLoop.GroupV.SetSixTerms
import Mathlib.Tactic.FinCases

/-!
# Every set of group V has a finite table

Each of the six sets of group V is a finite sum of terms on the 17 hosts. So for each set there is a
finite table of integrals that agrees with all photon words of the set (`exists_table_agrees`).
Nothing is said here about the values of the integrals.
-/

public section

namespace QED.FourLoop.GroupV

open Word

/-- Each of the six sets is given by a list of terms on the hosts. -/
theorem exists_representsSet (s : SetIndex) : ∃ C, RepresentsSet s C := by
  fin_cases s
  exacts [⟨_, setOneTerms_representSet⟩, ⟨_, setTwoTerms_representSet⟩,
    ⟨_, setThreeTerms_representSet⟩, ⟨_, setFourTerms_representSet⟩,
    ⟨_, setFiveTerms_representSet⟩, ⟨_, setSixTerms_representSet⟩]

/-- **For each of the six sets there is a finite table of integrals that agrees with all photon
words of the set.** -/
theorem exists_table_agrees (s : SetIndex) : ∃ P : ValueTable, P.Agrees wickWords s := by
  obtain ⟨C, hC⟩ := exists_representsSet s
  obtain ⟨P, hP, -⟩ := hC.exists_table (fun k => prob.sec k) 1 hostDots isWordSector_hosts
    fun k => isDotTable_sectorDots 7 3 prob k (scal k) rfl (sec_K k) (scalOk k) 1
  exact ⟨P, hP⟩

end QED.FourLoop.GroupV
