/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactContour
public import Mathlib.GroupTheory.Perm.Finite

/-!
# Restoring the kinetic counterterm at the distinguished photon
-/

@[expose] public section

open Equiv Relation QED.WickModel QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt)

private theorem contactPhoton_delete (B : Contraction nf (na + 1) (contactKinds κ v))
    (h : B.1.2 (.inl (Fin.last na)) = .inr (contactNewPhoton κ v)) :
    ∃ τ : Perm (Fin na ⊕ Wick.PhotonSlot κ),
      (∀ a, τ (τ a) = a ∧ τ a ≠ a) ∧
        (contactLight v hv na).permCongr (extendLight τ) = B.1.2 := by
  let p := (contactLight v hv na).symm.permCongr B.1.2
  have h₁ : p (.inr (.inl ())) = .inr (.inr ()) := by
    apply (contactLight v hv na).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      contactLight_new_external, contactLight_new_internal, h]
  have h₂ : p (.inr (.inr ())) = .inr (.inl ()) := by
    have hh := (B.2 (.inl (Fin.last na))).1
    rw [h] at hh
    apply (contactLight v hv na).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      contactLight_new_external, contactLight_new_internal, hh]
  have hp : Set.MapsTo p (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨r, rfl⟩
    rcases r with u | u
    · have hu : u = () := Subsingleton.elim _ _
      subst u
      exact ⟨.inr (), h₁.symm⟩
    · have hu : u = () := Subsingleton.elim _ _
      subst u
      exact ⟨.inl (), h₂.symm⟩
  have hr := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr p).mpr hp)
  obtain ⟨⟨τ, r⟩, hr⟩ := hr
  change Equiv.sumCongr τ r = p at hr
  have hr' : r = extraPhotonPair := by
    ext x
    rcases x with u | u
    · have hu : u = () := Subsingleton.elim _ _
      subst u
      have hx := congrArg (fun p => p (.inr (.inl ()))) hr
      rw [h₁] at hx
      exact Sum.inr.inj hx
    · have hu : u = () := Subsingleton.elim _ _
      subst u
      have hx := congrArg (fun p => p (.inr (.inr ()))) hr
      rw [h₂] at hx
      exact Sum.inr.inj hx
  subst r
  have hh : (contactLight v hv na).permCongr (extendLight τ) = B.1.2 := by
    rw [extendLight, hr]
    exact (contactLight v hv na).permCongr.apply_symm_apply _
  refine ⟨τ, ?_, hh⟩
  intro a
  have ha (x : Fin na ⊕ Wick.PhotonSlot κ) :
      B.1.2 (contactLight v hv na (.inl x)) = contactLight v hv na (.inl (τ x)) := by
    rw [← hh, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have he := B.2 (contactLight v hv na (.inl a))
  rw [ha, ha] at he
  exact ⟨Sum.inl.inj ((contactLight v hv na).injective he.1),
    fun h => he.2 (congrArg (fun y => contactLight v hv na (.inl y)) h)⟩

/-- A contraction with the final photon paired to the replaced vertex comes from
a contraction before the kinetic contact replacement. -/
theorem contactGraph_surjective (B : Contraction nf (na + 1) (contactKinds κ v))
    (h : B.1.2 (.inl (Fin.last na)) = .inr (contactNewPhoton κ v)) :
    ∃ C : Contraction nf na κ, contactGraph v hv C = B := by
  obtain ⟨τ, hτ, he⟩ := contactPhoton_delete v hv B h
  let C : Contraction nf na κ := ⟨((contactSpin v hv nf).symm.permCongr B.1.1, τ), hτ⟩
  refine ⟨C, Subtype.ext (Prod.ext ?_ he)⟩
  exact (contactSpin v hv nf).permCongr.apply_symm_apply _

/-- Two original pairings yielding the same contact graph are identical. -/
theorem contactGraph_injective :
    Function.Injective (contactGraph v hv (nf := nf) (na := na)) := by
  intro A C h
  apply Subtype.ext
  apply Prod.ext
  · exact (contactSpin v hv nf).permCongr.injective
      (congrArg (fun B : Contraction nf (na + 1) (contactKinds κ v) => B.1.1) h)
  · have he := (contactLight v hv na).permCongr.injective
      (congrArg (fun B : Contraction nf (na + 1) (contactKinds κ v) => B.1.2) h)
    ext a
    exact Sum.inl.inj (congrArg
      (fun p : Perm ((Fin na ⊕ Wick.PhotonSlot κ) ⊕ (Unit ⊕ Unit)) => p (.inl a)) he)

/-- In the converted graph the only photon slot at the marked vertex is the added one. -/
theorem contactPhoton_at (s : Wick.PhotonSlot (contactKinds κ v)) (hs : s.1 = v) :
    s = contactNewPhoton κ v := by
  rcases s with ⟨u, i⟩
  change u = v at hs
  subst u
  unfold contactNewPhoton
  apply congrArg (Sigma.mk v)
  apply Fin.ext
  have hi := i.isLt
  simp only [contactKinds, Function.update_self, Wick.VertexKind.photonSlots] at hi
  change i.val = 0
  omega

variable (C : Contraction nf na κ)

private theorem contactPaths_reverse (S : Set (Line (contactGraph v hv C))) :
    Joined (contactGraph v hv C) S = Joined C ((contactLine v hv C) ⁻¹' S) := by
  funext a b
  exact propext (contactJoined v hv C S a b)

/-- The graph before the kinetic contact replacement is proper if the graph after it is proper. -/
theorem contactOnePI_reverse (h : IsOnePI (contactGraph v hv C)) : IsOnePI C := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j he
    apply h.1.1 i j
    simpa only [contactSpin_external, he] using contactGraph_spin v hv C (.inl i)
  · intro i j he
    apply h.1.2 i.castSucc j.castSucc
    simpa only [contactLight_external, he] using contactGraph_light v hv C (.inl i)
  · intro a b
    have he := h.2.1 a b
    rwa [contactPaths_reverse v hv C, Set.preimage_empty] at he
  · intro i
    have he := not_not.mp (h.2.2 (contactLine v hv C i))
    rw [contactPaths_reverse v hv C, contactLine_ends] at he
    have hs : (contactLine v hv C) ⁻¹' {(contactLine v hv C) i} = {i} := by
      ext j
      simp [(contactLine v hv C).injective.eq_iff]
    rw [hs] at he
    exact not_not.mpr he

/-- Both directions of kinetic contact replacement preserve one-particle irreducibility. -/
theorem contactOnePI_iff : IsOnePI (contactGraph v hv C) ↔ IsOnePI C :=
  ⟨contactOnePI_reverse v hv C, contactOnePI v hv C⟩

end

end QED.Textbook.Insertion

end
