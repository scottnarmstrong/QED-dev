/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.RelabelL

/-!
# The light-by-light shapes as a finite search

As `Groups/Decide.lean` for the other shapes. `LabelledL` is the property that is checked for each
row of the generated table.
-/

@[expose] public section

open QED.WickModel
open QED.OrderNine.Campaign
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-- A photon line from a field `s` of the open line to a field `t`, with a condition on both. -/
def Leg (C : Contraction 1 1 κ) (P : Wick.PhotonSlot κ → Wick.PhotonSlot κ → Prop) : Prop :=
  ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ t, C.1.2 (.inr s) = .inr t ∧ P s t

instance (P : Wick.PhotonSlot κ → Wick.PhotonSlot κ → Prop) [∀ s t, Decidable (P s t)] :
    Decidable (Leg C P) := by unfold Leg; infer_instance

/-- Two photon lines from the open line, not from `s`, to the element of `r`, and a condition `Q`. -/
def TwoLegs (C : Contraction 1 1 κ) (r s : Wick.PhotonSlot κ) (Q : Prop) : Prop :=
  Leg C fun s₁ t₁ => s₁ ≠ s ∧ SameElement C r.1 t₁.1 ∧
    Leg C fun s₂ t₂ => s₂ ≠ s ∧ s₂ ≠ s₁ ∧ SameElement C r.1 t₂.1 ∧ Q

instance (r s : Wick.PhotonSlot κ) (Q : Prop) [Decidable Q] : Decidable (TwoLegs C r s Q) := by
  unfold TwoLegs; infer_instance

/-- The search for `IsSetIVa`: from the external photon to the loop, then along the photon line with
the element, then along the two other photon lines. -/
def SearchA (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r, C.1.2 (.inl 0) = .inr r ∧ ¬ OnOpenLine C r.1 ∧
    Leg C fun s x => ¬ SameElement C r.1 x.1 ∧ Step C g 1 x fun t => SameElement C r.1 t.1 ∧
      TwoLegs C r s (∀ v : Fin N, OnOpenLine C v ∨ SameElement C r.1 v ∨ SameElement C x.1 v)

instance : Decidable (SearchA C g) := by unfold SearchA; infer_instance

theorem isSetIVa_iff : IsSetIVa C g ↔ SearchA C g := by
  simp only [IsSetIVa, SearchA, TwoLegs, Leg, step_iff]
  constructor
  · rintro ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, or, hs, hx, hn, he, hy, ht, n₁, hs₁, hx₁, ht₁, n₂,
      n₃, hs₂, hx₂, ht₂, hv⟩
    exact ⟨r, hr, or, s, hs, x, hx, hn, y, t, he, hy, ht, s₁, hs₁, t₁, hx₁, n₁, ht₁, s₂, hs₂, t₂,
      hx₂, n₂, n₃, ht₂, hv⟩
  · rintro ⟨r, hr, or, s, hs, x, hx, hn, y, t, he, hy, ht, s₁, hs₁, t₁, hx₁, n₁, ht₁, s₂, hs₂, t₂,
      hx₂, n₂, n₃, ht₂, hv⟩
    exact ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, or, hs, hx, hn, he, hy, ht, n₁, hs₁, hx₁, ht₁, n₂,
      n₃, hs₂, hx₂, ht₂, hv⟩

/-- The search for `IsLightByLightVertex`. -/
def SearchB (k : ℕ) (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r, C.1.2 (.inl 0) = .inr r ∧ ¬ OnOpenLine C r.1 ∧
    ∑ t ∈ Finset.univ.filter (SameElement C r.1), vertexOrder g t = k ∧
    (∀ v : Fin N, OnOpenLine C v ∨ SameElement C r.1 v) ∧
    Leg C fun s₁ t₁ => SameElement C r.1 t₁.1 ∧ TwoLegs C r s₁ True

instance (k : ℕ) : Decidable (SearchB k C g) := by unfold SearchB; infer_instance

theorem isLightByLightVertex_iff {k : ℕ} : IsLightByLightVertex k C g ↔ SearchB k C g := by
  simp only [IsLightByLightVertex, SearchB, TwoLegs, Leg, and_true, elementOrder_eq]
  constructor
  · rintro ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, hr, or, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃, l₃, hl,
      hv⟩
    exact ⟨r, hr, or, hl, hv, s₁, o₁, t₁, h₁, l₁, s₂, o₂, t₂, h₂, n₁, l₂, s₃, o₃, t₃, h₃, n₂, n₃,
      l₃⟩
  · rintro ⟨r, hr, or, hl, hv, s₁, o₁, t₁, h₁, l₁, s₂, o₂, t₂, h₂, n₁, l₂, s₃, o₃, t₃, h₃, n₂, n₃,
      l₃⟩
    exact ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, hr, or, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃, l₃, hl,
      hv⟩

/-- A photon line from the open line, not from `s₁, s₂, s₃`, to the element of `r`. -/
def LastLeg (C : Contraction 1 1 κ) (r s₁ s₂ s₃ : Wick.PhotonSlot κ) : Prop :=
  Leg C fun s₄ t₄ => s₄ ≠ s₁ ∧ s₄ ≠ s₂ ∧ s₄ ≠ s₃ ∧ SameElement C r.1 t₄.1

instance (r s₁ s₂ s₃ : Wick.PhotonSlot κ) : Decidable (LastLeg C r s₁ s₂ s₃) := by
  unfold LastLeg; infer_instance

/-- Three photon lines from the open line, not from `s₁`, to the element of `r`. -/
def ThreeLegs (C : Contraction 1 1 κ) (r s₁ : Wick.PhotonSlot κ) : Prop :=
  Leg C fun s₂ t₂ => s₂ ≠ s₁ ∧ SameElement C r.1 t₂.1 ∧
    Leg C fun s₃ t₃ => s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧ SameElement C r.1 t₃.1 ∧ LastLeg C r s₁ s₂ s₃

instance (r s₁ : Wick.PhotonSlot κ) : Decidable (ThreeLegs C r s₁) := by
  unfold ThreeLegs; infer_instance

/-- The search for `IsSetIVd`. -/
def SearchD (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r, C.1.2 (.inl 0) = .inr r ∧ OnOpenLine C r.1 ∧
    Leg C fun s₁ t₁ => ¬ OnOpenLine C t₁.1 ∧
      ∑ t ∈ Finset.univ.filter (SameElement C t₁.1), vertexOrder g t = 4 ∧
      (∀ v : Fin N, OnOpenLine C v ∨ SameElement C t₁.1 v) ∧ ThreeLegs C t₁ s₁

instance : Decidable (SearchD C g) := by unfold SearchD; infer_instance

theorem isSetIVd_iff : IsSetIVd C g ↔ SearchD C g := by
  simp only [IsSetIVd, SearchD, ThreeLegs, LastLeg, Leg, elementOrder_eq]
  constructor
  · rintro ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, s₄, t₄, hr, or, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃,
      l₃, n₄, n₅, n₆, o₄, h₄, l₄, hl, hv⟩
    exact ⟨r, hr, or, s₁, o₁, t₁, h₁, l₁, hl, hv, s₂, o₂, t₂, h₂, n₁, l₂, s₃, o₃, t₃, h₃, n₂, n₃,
      l₃, s₄, o₄, t₄, h₄, n₄, n₅, n₆, l₄⟩
  · rintro ⟨r, hr, or, s₁, o₁, t₁, h₁, l₁, hl, hv, s₂, o₂, t₂, h₂, n₁, l₂, s₃, o₃, t₃, h₃, n₂, n₃,
      l₃, s₄, o₄, t₄, h₄, n₄, n₅, n₆, l₄⟩
    exact ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, s₄, t₄, hr, or, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃,
      l₃, n₄, n₅, n₆, o₄, h₄, l₄, hl, hv⟩

instance : Decidable (IsSetIVa C g) := decidable_of_iff _ isSetIVa_iff.symm
instance : Decidable (IsSetIVb C g) :=
  decidable_of_iff (SearchB 6 C g) isLightByLightVertex_iff.symm
instance : Decidable (IsSetIVc C g) :=
  decidable_of_iff (SearchB 4 C g) isLightByLightVertex_iff.symm
instance : Decidable (IsSetIVd C g) := decidable_of_iff _ isSetIVd_iff.symm

/-- The label of the row is one of the four light-by-light labels exactly if the graph has this
shape. -/
def LabelledL {N : ℕ} (E : Entry N) : Prop :=
  (IsSetIVa E.row.rep E.row.grad ↔ E.job = .IVa) ∧
    (IsSetIVb E.row.rep E.row.grad ↔ E.job = .IVb) ∧
    (IsSetIVc E.row.rep E.row.grad ↔ E.job = .IVc) ∧
    (IsSetIVd E.row.rep E.row.grad ↔ E.job = .IVd)

instance {N : ℕ} (E : Entry N) : Decidable (LabelledL E) := by unfold LabelledL; infer_instance

end QED.FourLoop

end
