/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# A vacuum-polarization graph on the photon of the one-loop vertex

For a contraction `B` of two photon fields, `attach B` is the contraction of the vertex function
with three more `gauge` vertices on the open line: vertex `0` next to the outgoing electron, vertex
`1` with the external photon, vertex `2` next to the incoming electron. The external photon legs `0`
and `1` of `B` become the photon fields of the vertices `0` and `2`. The vertices of `B` follow in
their order, so the internal lines of `B` keep their orientation.
-/

@[expose] public section

open QED.WickModel QED.Graded

namespace QED.FourLoop.DressedLoop.Nest

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The kinds of the attached graph: three `gauge` vertices, then those of the inner graph. -/
abbrev kinds (κ : Fin N → Wick.VertexKind) : Fin (N + 3) → Wick.VertexKind :=
  Fin.cons .gauge (Fin.cons .gauge (Fin.cons .gauge κ))

/-- The place of a vertex of the inner graph. -/
abbrev place (t : Fin N) : Fin (N + 3) := t.succ.succ.succ

/-- The three vertices of the open line: outgoing, probe, incoming. -/
def corner : Fin 3 → Fin (N + 3)
  | 0 => 0
  | 1 => (0 : Fin (N + 2)).succ
  | 2 => (0 : Fin (N + 1)).succ.succ

theorem kinds_corner (κ : Fin N → Wick.VertexKind) (i : Fin 3) :
    kinds κ (corner i) = .gauge := by
  fin_cases i <;> rfl

/-- The fermion fields of a vertex of the open line. -/
def fermionAt (κ : Fin N → Wick.VertexKind) (i : Fin 3) : Wick.FermionVertex (kinds κ) :=
  ⟨corner i, by rw [kinds_corner]; decide⟩

/-- The photon field of a vertex of the open line. -/
def photonAt (κ : Fin N → Wick.VertexKind) : Fin 3 → Wick.PhotonSlot (kinds κ)
  | 0 => ⟨0, ⟨0, Nat.one_pos⟩⟩
  | 1 => ⟨(0 : Fin (N + 2)).succ, ⟨0, Nat.one_pos⟩⟩
  | 2 => ⟨(0 : Fin (N + 1)).succ.succ, ⟨0, Nat.one_pos⟩⟩

/-- The fermion fields of a vertex of the inner graph. -/
def fermionIn (t : Wick.FermionVertex κ) : Wick.FermionVertex (kinds κ) := ⟨place t.1, t.2⟩

/-- A photon field of the inner graph. -/
def photonIn (a : Wick.PhotonSlot κ) : Wick.PhotonSlot (kinds κ) := ⟨place a.1, a.2⟩

/-- The fermion fields are those of the open line and those of the inner graph. -/
def fermions (κ : Fin N → Wick.VertexKind) :
    Fin 3 ⊕ Wick.FermionVertex κ ≃ Wick.FermionVertex (kinds κ) where
  toFun := Sum.elim (fermionAt κ) fermionIn
  invFun t := Fin.cases (motive := fun t => kinds κ t ≠ .photonCt → Fin 3 ⊕ Wick.FermionVertex κ)
    (fun _ => .inl 0) (fun t => Fin.cases
      (motive := fun t => kinds κ t.succ ≠ .photonCt → Fin 3 ⊕ Wick.FermionVertex κ)
      (fun _ => .inl 1) (fun t => Fin.cases
        (motive := fun t => kinds κ t.succ.succ ≠ .photonCt → Fin 3 ⊕ Wick.FermionVertex κ)
        (fun _ => .inl 2) (fun t h => .inr ⟨t, h⟩) t) t) t.1 t.2
  left_inv := by
    rintro (i | t)
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    rintro ⟨t, h⟩
    revert h
    refine Fin.cases (fun _ => rfl) (fun t => ?_) t
    refine Fin.cases (fun _ => rfl) (fun t => ?_) t
    exact Fin.cases (fun _ => rfl) (fun t _ => rfl) t

/-- The photon fields are those of the open line and those of the inner graph. -/
def photons (κ : Fin N → Wick.VertexKind) :
    Fin 3 ⊕ Wick.PhotonSlot κ ≃ Wick.PhotonSlot (kinds κ) where
  toFun := Sum.elim (photonAt κ) photonIn
  invFun a := Fin.cases (motive := fun t => Fin (kinds κ t).photonSlots → Fin 3 ⊕ Wick.PhotonSlot κ)
    (fun _ => .inl 0) (fun t => Fin.cases
      (motive := fun t => Fin (kinds κ t.succ).photonSlots → Fin 3 ⊕ Wick.PhotonSlot κ)
      (fun _ => .inl 1) (fun t => Fin.cases
        (motive := fun t => Fin (kinds κ t.succ.succ).photonSlots → Fin 3 ⊕ Wick.PhotonSlot κ)
        (fun _ => .inl 2) (fun t h => .inr ⟨t, h⟩) t) t) a.1 a.2
  left_inv := by
    rintro (i | t)
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    have one (a : Fin 1) : (⟨0, Nat.one_pos⟩ : Fin 1) = a := Subsingleton.elim _ _
    rintro ⟨t, h⟩
    revert h
    refine Fin.cases (fun h => ?_) (fun t => ?_) t
    · exact congrArg (Sigma.mk _) (one h)
    refine Fin.cases (fun h => ?_) (fun t => ?_) t
    · exact congrArg (Sigma.mk _) (one h)
    refine Fin.cases (fun h => ?_) (fun t _ => rfl) t
    exact congrArg (Sigma.mk _) (one h)

/-- The four fields of the open line, apart from those of the inner graph. -/
def splitFermion (κ : Fin N → Wick.VertexKind) :
    (Fin 1 ⊕ Fin 3) ⊕ (Fin 0 ⊕ Wick.FermionVertex κ) ≃ Fin 1 ⊕ Wick.FermionVertex (kinds κ) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum _ _)).trans (Equiv.sumAssoc _ _ _)).trans
    (Equiv.sumCongr (Equiv.refl _) (fermions κ))

/-- The external photon and the probe, apart from the photon fields that see the inner graph. The
fields of the vertices `0` and `2` take the places of the external legs of the inner graph. -/
def splitPhoton (κ : Fin N → Wick.VertexKind) :
    Fin 2 ⊕ (Fin 2 ⊕ Wick.PhotonSlot κ) ≃ Fin 1 ⊕ Wick.PhotonSlot (kinds κ) where
  toFun
    | .inl 0 => .inl 0
    | .inl 1 => .inr (photonAt κ 1)
    | .inr (.inl 0) => .inr (photonAt κ 0)
    | .inr (.inl 1) => .inr (photonAt κ 2)
    | .inr (.inr a) => .inr (photonIn a)
  invFun
    | .inl _ => .inl 0
    | .inr a => match (photons κ).symm a with
      | .inl 0 => .inr (.inl 0)
      | .inl 1 => .inl 1
      | .inl 2 => .inr (.inl 1)
      | .inr a => .inr (.inr a)
  left_inv := by
    rintro (i | i | a)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    rintro (i | a)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · obtain ⟨b, rfl⟩ := (photons κ).surjective a
      rcases b with i | b
      · fin_cases i <;> rfl
      · rfl

/-- The open line: from the outgoing electron through the vertices `0`, `1`, `2`. -/
def openPart : Equiv.Perm (Fin 1 ⊕ Fin 3) where
  toFun
    | .inl _ => .inr 0
    | .inr 0 => .inr 1
    | .inr 1 => .inr 2
    | .inr 2 => .inl 0
  invFun
    | .inl _ => .inr 2
    | .inr 0 => .inl 0
    | .inr 1 => .inr 0
    | .inr 2 => .inr 1
  left_inv := by decide
  right_inv := by decide

/-- **The inner graph on the photon of the one-loop vertex.** -/
def attach (B : Contraction 0 2 κ) : Contraction 1 1 (kinds κ) :=
  ⟨((splitFermion κ).permCongr (Equiv.sumCongr openPart B.1.1),
    (splitPhoton κ).permCongr (Equiv.sumCongr (Equiv.swap 0 1) B.1.2)), by
    intro b
    obtain ⟨b, rfl⟩ := (splitPhoton κ).surjective b
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
      ne_eq]
    rcases b with i | b
    · fin_cases i <;> exact ⟨rfl, by simp⟩
    · exact ⟨congrArg Sum.inr (B.2 b).1, fun h => (B.2 b).2 (Sum.inr_injective h)⟩⟩

/-- The levels of the counterterm vertices, which all belong to the inner graph. -/
def attachGrade (g : Grading κ) : Grading (kinds κ) := fun t =>
  Fin.cases (motive := fun t => kinds κ t ≠ .gauge → ℕ) (fun _ => 0) (fun t => Fin.cases
    (motive := fun t => kinds κ t.succ ≠ .gauge → ℕ) (fun _ => 0) (fun t => Fin.cases
      (motive := fun t => kinds κ t.succ.succ ≠ .gauge → ℕ) (fun _ => 0)
      (fun t h => g ⟨t, h⟩) t) t) t.1 t.2

variable (B : Contraction 0 2 κ)

theorem fermion_out (i : Fin 1) : (attach B).1.1 (.inl i) = .inr (fermionAt κ 0) := by
  fin_cases i; rfl

theorem fermion_zero : (attach B).1.1 (.inr (fermionAt κ 0)) = .inr (fermionAt κ 1) := rfl

theorem fermion_one : (attach B).1.1 (.inr (fermionAt κ 1)) = .inr (fermionAt κ 2) := rfl

theorem fermion_two : (attach B).1.1 (.inr (fermionAt κ 2)) = .inl 0 := rfl

theorem splitFermion_inr (t : Fin 0 ⊕ Wick.FermionVertex κ) :
    splitFermion κ (.inr t) = .inr (fermionIn (t.elim (fun i => i.elim0) id)) := by
  rcases t with i | t
  · exact i.elim0
  · rfl

theorem fermion_in (t : Wick.FermionVertex κ) : (attach B).1.1 (.inr (fermionIn t)) =
    .inr (fermionIn ((B.1.1 (.inr t)).elim (fun i => i.elim0) id)) := by
  rw [← splitFermion_inr]
  rfl

theorem photon_ext (i : Fin 1) : (attach B).1.2 (.inl i) = .inr (photonAt κ 1) := by
  fin_cases i; rfl

theorem photon_one : (attach B).1.2 (.inr (photonAt κ 1)) = .inl 0 := rfl

theorem photon_zero : (attach B).1.2 (.inr (photonAt κ 0)) =
    splitPhoton κ (.inr (B.1.2 (.inl 0))) := rfl

theorem photon_two : (attach B).1.2 (.inr (photonAt κ 2)) =
    splitPhoton κ (.inr (B.1.2 (.inl 1))) := rfl

theorem photon_in (a : Wick.PhotonSlot κ) : (attach B).1.2 (.inr (photonIn a)) =
    splitPhoton κ (.inr (B.1.2 (.inr a))) := rfl

/-- **The fermion sign does not change**: three vertices and a cycle of four fields. -/
theorem sign_attach : fermionSign (attach B) = fermionSign B := by
  have h : Equiv.Perm.sign openPart = -1 := by decide +kernel
  unfold fermionSign
  rw [← Fintype.card_congr (fermions κ), Fintype.card_sum, Fintype.card_fin,
    show (attach B).1.1 = (splitFermion κ).permCongr (Equiv.sumCongr openPart B.1.1) from rfl,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, h, pow_add]
  push_cast
  ring

end QED.FourLoop.DressedLoop.Nest

end
