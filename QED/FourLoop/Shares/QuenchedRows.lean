/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LimitsD
public import QED.FourLoop.Groups.DecideC
public import QED.FourLoop.Shares.PhotonRows
public import QED.FourLoop.Roster.SourceParity

/-!
# The three kinds of vacuum-polarization graphs of order `e⁶`

Every one-particle-irreducible vacuum-polarization graph of order `e⁶` is of exactly one kind: the
dressed fourth-order polarization (9 classes), a single closed loop or a `photonCt` alone (53
classes), or a graph with two closed loops of three photon fields each (2 classes). This is checked
on the complete table of the 64 classes.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink QED.ChainProof.SetALink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.Graded OrderNine.Campaign OrderNine.Campaign.Source

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ} {g : Grading κ}

instance : Decidable (IsQuenchedPolarization C) := by
  unfold IsQuenchedPolarization; infer_instance

theorem quenched_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 0 2 κ) :
    IsQuenchedPolarization (relabelK π hκ C) ↔ IsQuenchedPolarization C := by
  unfold IsQuenchedPolarization
  rw [← π.forall_congr_right]
  refine forall_congr' fun s => ?_
  rw [← π.forall_congr_right]
  exact forall_congr' fun t => same_relabel π hκ C s t

theorem kind_rows : ∀ n : Fin 7, ∀ e ∈ Pi.table.rows n.val,
    (EvenClosed e.rep ↔ IsDressedPolarization e.rep e.grad ∨ IsQuenchedPolarization e.rep) ∧
      ¬ (IsDressedPolarization e.rep e.grad ∧ IsQuenchedPolarization e.rep) := by
  decide +kernel

/-- An insertion has one counterterm vertex: an electron counterterm of level `1`, or a photon
counterterm of level `2`. -/
theorem insertion_kinds : ∀ n : Fin 7, ∀ e ∈ Pi.table.rows n.val,
    IsPolarizationInsertion e.rep e.grad → ∀ s t : CtVertex e.kinds, s = t ∧
      ((e.kinds t.1 ≠ .photonCt ∧ e.grad t = 1) ∨ (e.kinds t.1 = .photonCt ∧ e.grad t = 2)) := by
  decide +kernel

/-- A one-particle-irreducible graph of order `e⁶` is a row of the table, up to the numbering of the
vertices. -/
theorem exists_row (hi : IsOnePI C) (hg : gradedOrder κ g = 6) :
    ∃ e ∈ Pi.table.rows N, ∃ (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ (π t) = e.kinds t),
      C = relabelK π hκ e.rep ∧ g = gradMap π hκ e.grad := by
  obtain ⟨e, he, hh⟩ := List.mem_map.mp (QED.OrderNine.Campaign.Source.Pi.complete C g hi hg).2
  exact ⟨e, he, (QED.OrderNine.Campaign.identifies e.irreducible hi).mp hh⟩

/-- **The three kinds of graphs**: a one-particle-irreducible graph of order `e⁶` has no closed loop
with an odd number of photon fields if and only if it is a graph of the dressed fourth-order
polarization or has a single element. It is never both. -/
theorem polarization_kind (hi : IsOnePI C) (hg : gradedOrder κ g = 6) :
    (¬ CyclePilot.HasOddCycle C ↔ IsDressedPolarization C g ∨ IsQuenchedPolarization C) ∧
      ¬ (IsDressedPolarization C g ∧ IsQuenchedPolarization C) := by
  have hN : N < 7 := Nat.lt_succ_of_le (QED.OrderNine.Campaign.Source.Pi.complete C g hi hg).1
  obtain ⟨e, he, π, hκ, rfl, rfl⟩ := exists_row hi hg
  rw [← even_iff, even_map, dressed_relabel, quenched_relabel]
  exact kind_rows ⟨N, hN⟩ e he

theorem insertion_kind (hi : IsOnePI C) (hg : gradedOrder κ g = 6)
    (h : IsPolarizationInsertion C g) (s t : CtVertex κ) :
    s = t ∧ ((κ t.1 ≠ .photonCt ∧ g t = 1) ∨ (κ t.1 = .photonCt ∧ g t = 2)) := by
  have hN : N < 7 := Nat.lt_succ_of_le (QED.OrderNine.Campaign.Source.Pi.complete C g hi hg).1
  obtain ⟨e, he, π, hκ, rfl, rfl⟩ := exists_row hi hg
  obtain ⟨s, rfl⟩ := (ctMap π hκ).surjective s
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  obtain ⟨h₁, h₂⟩ := insertion_kinds ⟨N, hN⟩ e he ((insertion_relabel π hκ _ _).mp h) s t
  refine ⟨congrArg _ h₁, ?_⟩
  rw [gradMap, Equiv.symm_apply_apply, show κ (ctMap π hκ t).1 = e.kinds t.1 from hκ t.1]
  exact h₂

/-- **There are 53 classes of graphs with a single closed loop or a `photonCt` alone** in the
complete table of the 64 one-particle-irreducible vacuum-polarization graphs of order `e⁶`, and 15
of them have no counterterm. The other 11 are the 9 classes of the dressed fourth-order polarization
and 2 classes with odd loops. -/
theorem card_quenched :
    ((List.range 7).map fun n => ((Pi.table.rows n).filter
      fun e => decide (IsQuenchedPolarization e.rep)).length).sum = 53 ∧
    ((Pi.table.rows 6).filter fun e => decide (IsQuenchedPolarization e.rep)).length = 15 ∧
    ((List.range 7).map fun n => ((Pi.table.rows n).filter
      fun e => decide (IsDressedPolarization e.rep e.grad)).length).sum = 9 ∧
    ((List.range 7).map fun n => (Pi.table.rows n).length).sum = 64 := by
  decide +kernel

end QED.FourLoop.Shares
end
