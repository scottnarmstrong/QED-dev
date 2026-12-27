/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFanBraid
public import QED.FourLoop.SetOneD.ElectronSum
public import QED.FourLoop.SetOneD.ElectronTable001122Check
public import QED.FourLoop.SetOneD.ElectronTable001212Check
public import QED.FourLoop.SetOneD.ElectronTable001221Check
public import QED.FourLoop.SetOneD.ElectronTable010122Check
public import QED.FourLoop.SetOneD.ElectronTable010212Check
public import QED.FourLoop.SetOneD.ElectronTable011022Check
public import QED.FourLoop.SetOneD.ElectronTable012012Check
public import QED.FourLoop.SetOneD.ElectronTable012021Check
import Mathlib.Tactic.FinCases

/-!
# The majorant of the tables of the eight classes of words with two photons

`classTable_ok`: every table satisfies the conditions `BraidOK`. `tableBound`: so the densities of
the eight tables at `d = 4` have a common majorant, `TableBound K`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR
open QED.ThreeLoopE.SetEPC (pMaj)

namespace QED.FourLoop.QuenchedLoop.Electron

/-- **The tables of the eight classes satisfy the conditions.** -/
theorem classTable_ok (i : Fin 8) : ∃ R, BraidOK (classTable i) R := by
  fin_cases i
  · exact ⟨_, W001122.braidOK⟩
  · exact ⟨_, W001212.braidOK⟩
  · exact ⟨_, W001221.braidOK⟩
  · exact ⟨_, W010122.braidOK⟩
  · exact ⟨_, W010212.braidOK⟩
  · exact ⟨_, W011022.braidOK⟩
  · exact ⟨_, W012012.braidOK⟩
  · exact ⟨_, W012021.braidOK⟩

/-- **The densities of the eight tables have a common majorant.** -/
theorem tableBound : ∃ K : ℝ, TableBound K := by
  have h (i : Fin 8) : ∃ K : ℝ, 0 ≤ K ∧ ∀ α : Fin 9 → ℝ, (∀ j, 0 < α j) →
      ‖(classTable i).dens 4 α‖ ≤ K * pMaj (1 / 34) α := by
    obtain ⟨R, hR⟩ := classTable_ok i
    obtain ⟨K, h0, H⟩ := braidStatement _ R hR
    exact ⟨K, h0, fun α hα => H 4 (by simp) α hα⟩
  choose K h0 H using h
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => h0 i, fun i α hα => (H i α hα).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)) ?_
  exact Finset.prod_nonneg fun j _ => div_nonneg (Real.exp_pos _).le (hα j).le

end QED.FourLoop.QuenchedLoop.Electron
