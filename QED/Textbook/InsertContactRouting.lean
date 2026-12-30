/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactLines
public import QED.GradedProof.Homogeneity

/-!
# The frozen momenta and the grading of a kinetic contact replacement
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting QED.GradedProof.X0
open QED.TwoLoop.Enumeration (lineData)
open QED.ChainProof.RepsIntBB QED.TwoLoop.Relabel QED.TwoLoop.Bridge
open QED.LeptonFamilies
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt) (C : Contraction nf na κ)

/-- The complete internal edge data, including all labels, are unchanged. -/
theorem contactLineData : lineData (contactGraph v hv C) = lineData C := by
  unfold lineData
  rw [← Finset.map_univ_equiv (contactLine v hv C)]
  change (((Finset.univ : Finset (Line C)).val.map (contactLine v hv C)).map _) = _
  rw [Multiset.map_map]
  congr 1
  funext i
  simp

/-- The kinetic counterterm's level is removed from the grading;
all other counterterm levels are retained. -/
def contactGrade (g : Grading κ) : Grading (contactKinds κ v) :=
  fun t => g ⟨t.1, by
    have hn : t.1 ≠ v := by
      intro h
      have ht := t.2
      simp [h, contactKinds] at ht
    have ht := t.2
    simpa [contactKinds, Function.update_of_ne hn] using ht⟩

/-- The grade of an unmarked vertex is unchanged. -/
theorem contactGrade_level (g : Grading κ) (u : Fin N) (hu : u ≠ v) :
    level (contactGrade v g) u = level g u := by
  have he : contactKinds κ v u = κ u := Function.update_of_ne hu _ _
  by_cases h : κ u = .gauge
  · simp [level, he, h]
  · simp [level, he, h, contactGrade]

/-- The replaced vertex is an ordinary vertex of level zero. -/
@[simp] theorem contactGrade_probe (g : Grading κ) : level (contactGrade v g) v = 0 := by
  simp [level, contactKinds]

include hv in
/-- The contact replacement removes two powers of the charge for each unit of the
counterterm level including its base order, and adds the ordinary gauge factor. -/
theorem contactGrade_order (g : Grading κ) :
    gradedOrder (contactKinds κ v) (contactGrade v g) =
      gradedOrder κ g + 1 - 2 * (level g v + 1) := by
  rw [← QED.GradedProof.sum_order_add_level, ← QED.GradedProof.sum_order_add_level]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have he : (∑ u ∈ Finset.univ.erase v,
      ((contactKinds κ v u).order + 2 * level (contactGrade v g) u)) =
      ∑ u ∈ Finset.univ.erase v, ((κ u).order + 2 * level g u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hn := (Finset.mem_erase.mp hu).1
    rw [contactGrade_level v g u hn]
    simp [contactKinds, Function.update_of_ne hn]
  change (∑ u ∈ Finset.univ.erase v,
      ((contactKinds κ v u).order + 2 * level (contactGrade v g) u)) +
        ((contactKinds κ v v).order + 2 * level (contactGrade v g) v) =
      (∑ u ∈ Finset.univ.erase v, ((κ u).order + 2 * level g u)) +
        ((κ v).order + 2 * level g v) + 1 - 2 * (level g v + 1)
  rw [he]
  rw [contactGrade_probe, show (contactKinds κ v v).order = 1 by
    simp [contactKinds, Wick.VertexKind.order], show (κ v).order = 2 by
    simp [hv, Wick.VertexKind.order]]
  omega

private theorem contactExtSpinIn (u : Fin N) (i : Fin nf) :
    (∃ t : Wick.FermionVertex (contactKinds κ v), t.1 = u ∧ (contactGraph v hv C).1.1 (.inr t) =
      .inl i) ↔
      ∃ t : Wick.FermionVertex κ, t.1 = u ∧ C.1.1 (.inr t) = .inl i := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨s, rfl⟩ := (contactFermion v hv).surjective t
    have he := contactGraph_spin v hv C (.inr s)
    rw [contactSpin_internal, hs, ← contactSpin_external v hv i] at he
    exact ⟨s, ht, ((contactSpin v hv nf).injective he).symm⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨(contactFermion v hv) s, hs, ?_⟩
    simpa only [contactSpin_internal, he, contactSpin_external] using
      contactGraph_spin v hv C (.inr s)

private theorem contactExtSpinOut (u : Fin N) (i : Fin nf) :
    (∃ t : Wick.FermionVertex (contactKinds κ v), t.1 = u ∧ (contactGraph v hv C).1.1 (.inl i) =
      .inr t) ↔
      ∃ t : Wick.FermionVertex κ, t.1 = u ∧ C.1.1 (.inl i) = .inr t := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨s, rfl⟩ := (contactFermion v hv).surjective t
    have he := contactGraph_spin v hv C (.inl i)
    rw [contactSpin_external, hs, ← contactSpin_internal v hv s] at he
    exact ⟨s, ht, ((contactSpin v hv nf).injective he).symm⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨(contactFermion v hv) s, hs, by
      simpa only [contactSpin_external, he, contactSpin_internal] using
        contactGraph_spin v hv C (.inl i)⟩

private theorem contactExtLight (u : Fin N) (i : Fin na) :
    (∃ a : Wick.PhotonSlot (contactKinds κ v),
      a.1 = u ∧ (contactGraph v hv C).1.2 (.inl i.castSucc) = .inr a) ↔
      ∃ a : Wick.PhotonSlot κ, a.1 = u ∧ C.1.2 (.inl i) = .inr a := by
  constructor
  · rintro ⟨a, ha, hs⟩
    obtain ⟨s, rfl⟩ := (contactPhoton v hv).surjective a
    have he := contactGraph_light v hv C (.inl i)
    rcases s with s | s
    · change (contactOldPhoton v hv s).1 = u at ha
      change (contactGraph v hv C).1.2 (.inl i.castSucc) = .inr (contactOldPhoton v hv s) at hs
      rw [contactLight_external, hs, ← contactLight_internal v hv s] at he
      exact ⟨s, ha, (Sum.inl.inj ((contactLight v hv na).injective he)).symm⟩
    · change (contactGraph v hv C).1.2 (.inl i.castSucc) = .inr (contactNewPhoton κ v) at hs
      have hp := contactGraph_probe v hv C
      exact (Fin.castSucc_ne_last i (Sum.inl.inj ((contactGraph v hv C).1.2.injective
        (hs.trans hp.symm)))).elim
  · rintro ⟨a, ha, hs⟩
    exact ⟨contactOldPhoton v hv a, ha, by
      simpa only [contactLight_external, hs, contactLight_internal] using
        contactGraph_light v hv C (.inl i)⟩

/-- Adding an external photon with momentum zero leaves the momentum injected into
each vertex unchanged. -/
theorem contactExternalMomentum (po pi : Fin nf → Vec) (q : Fin na → Vec) (u : Fin N) :
    externalMomentum (contactGraph v hv C) po pi (Fin.snoc q 0) u = externalMomentum C po pi
      q u := by
  unfold externalMomentum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_self, add_zero, contactExtSpinIn,
    contactExtSpinOut, contactExtLight]

/-- The real external offset of every line is unchanged. -/
theorem contactExtPart (po pi : Fin nf → Vec) (q : Fin na → Vec) (i : Line C) :
    extPart (contactGraph v hv C) po pi (Fin.snoc q 0) (contactLine v hv C i) = extPart C po
      pi q i := by
  unfold extPart edgeOf
  simp only [contactLineData, contactLine_label, contactLine_ends, contactExternalMomentum]

/-- All integer coefficients of each internal line momentum are unchanged. -/
theorem contactCoefficients (i : Line C) (j : Fin (n (contactGraph v hv C))) :
    coefficients (contactGraph v hv C) (contactLine v hv C i) j = coefficients C i
      (Fin.cast (contactLoopCount v hv C) j) := by
  simp only [coefficients, loopCoeff, edgeOf, contactLineData, contactLine_label,
    contactLine_ends, Fin.val_cast]

/-- The imaginary energy contour agrees pointwise under the unchanged loop labels. -/
theorem contactImaginaryMomenta (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (x : Loops (n C)) (i : Line C) :
    imaginaryMomenta (contactGraph v hv C) po pi (Fin.snoc q 0) 0
      (fun j => x (Fin.cast (contactLoopCount v hv C) j)) (contactLine v hv C i) =
      imaginaryMomenta C po pi q 0 x i := by
  unfold imaginaryMomenta lc
  rw [contactExtPart]
  simp only [contactCoefficients]
  congr 1
  rw [← Equiv.sum_comp (finCongr (contactLoopCount v hv C))]
  rfl

end

end QED.Textbook.Insertion

end
