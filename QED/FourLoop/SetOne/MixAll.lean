/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixTable
public import QED.FourLoop.SetOne.MixData5
public import QED.FourLoop.SetOne.MixData6
public import QED.FourLoop.SetOne.MixData7
public import QED.FourLoop.SetOne.MixData8
public import QED.FourLoop.SetOne.MixData9

/-!
# Coverage by incidence and unimodular routing certificates
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

theorem routed : ∀ n, ∀ E ∈ table.rows n, RoutedEntry E := by
  intro n
  by_cases h : n < 5 ∨ 9 < n
  · intro E hE
    rw [show table.rows n = [] from empty n h] at hE
    contradiction
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact paths5
  · exact paths6
  · exact paths7
  · exact paths8
  · exact paths9

end QED.ChainPilot.Mixed
end
