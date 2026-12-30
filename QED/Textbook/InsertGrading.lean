/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLabels
public import QED.TwoLoop.RelabelCountertermValue

/-!
# The grades and the fermion flavour cycles after insertion
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting QED.TwoLoop.Relabel
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C) {F : Type}

/-- Appending an ordinary gauge vertex leaves precisely the old counterterm vertices. -/
def ctAppend (κ : Fin N → Wick.VertexKind) : CtVertex κ ≃ CtVertex (appendGauge κ) :=
  Equiv.ofBijective (fun t => ⟨t.1.castSucc, by simpa [appendGauge] using t.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      rcases Fin.eq_castSucc_or_eq_last t with ⟨u, rfl⟩ | rfl
      · exact ⟨⟨u, by simpa [appendGauge] using ht⟩, rfl⟩
      · exact (ht (by simp [appendGauge])).elim)

/-- The old grades are unchanged and there is no grade on the added ordinary vertex. -/
def appendGrading (g : Grading κ) : Grading (appendGauge κ) :=
  fun t => g ((ctAppend κ).symm t)

/-- Every original vertex reads its original counterterm level. -/
theorem level_append (g : Grading κ) (t : Fin N) :
    level (appendGrading g) t.castSucc = level g t := by
  unfold level
  by_cases h : κ t = .gauge
  · simp [appendGauge, h]
  · have h' : appendGauge κ t.castSucc ≠ .gauge := by simpa [appendGauge] using h
    rw [dite_eq_right h', dite_eq_right h, appendGrading]
    have he : ctAppend κ ⟨t, h⟩ = ⟨t.castSucc, h'⟩ := rfl
    rw [← he, Equiv.symm_apply_apply]

/-- The new ordinary vertex has charge order one. No other order has changed. -/
theorem gradedOrder_append (g : Grading κ) :
    gradedOrder (appendGauge κ) (appendGrading g) = gradedOrder κ g + 1 := by
  unfold gradedOrder
  rw [Fin.sum_univ_castSucc]
  have hkind (t : Fin N) : appendGauge κ t.castSucc = κ t := by simp [appendGauge]
  have hlast : appendGauge κ (Fin.last N) = .gauge := by simp [appendGauge]
  simp only [hkind, hlast, Wick.VertexKind.order]
  have h : (∑ t : CtVertex (appendGauge κ), 2 * appendGrading g t) =
      ∑ t : CtVertex κ, 2 * g t :=
    (Fintype.sum_equiv (ctAppend κ) _ _ fun t => by
      simp only [appendGrading, Equiv.symm_apply_apply]).symm
  rw [h]
  omega

/-- Two old fermion slots are on the same cycle exactly when their images under
the ordinary insertion are on the same cycle. -/
theorem sameCycle_append_old (a b : SpinEnds C) :
    (appendInsertion C f).1.1.SameCycle
      (spinAppend nf κ (.inl a)) (spinAppend nf κ (.inl b)) ↔ C.1.1.SameCycle a b := by
  change ((spinAppend nf κ).permCongr (splicePerm C.1.1 (.inr f.1))).SameCycle _ _ ↔ _
  rw [sameCycle_permCongr_iff, splice_sameCycle]

/-- The new fermion slot is on the cycle of the marked internal line. -/
theorem sameCycle_append_new :
    (appendInsertion C f).1.1.SameCycle
      (.inr (oldFermion f.1)) (.inr (newFermion κ)) := by
  rw [← spinAppend_internal (nf := nf), ← spinAppend_new (nf := nf)]
  change ((spinAppend nf κ).permCongr (splicePerm C.1.1 (.inr f.1))).SameCycle _ _
  rw [sameCycle_permCongr_iff]
  exact splice_new_cycle C.1.1 _

/-- Map each fermion cycle to the cycle containing the corresponding old slot. -/
def cycleMap : Classes C → Classes (appendInsertion C f) :=
  Quotient.map' (fun a => spinAppend nf κ (.inl a)) (fun a b h =>
    (sameCycle_append_old f a b).mpr h)

private theorem cycleMap_mk (a : SpinEnds C) :
    cycleMap f (Quotient.mk _ a) = Quotient.mk _ (spinAppend nf κ (.inl a)) := rfl

/-- The fermion pairing cycles before and after inserting the new slot are in
bijection, since the new slot belongs to an original cycle. -/
def cycleAppend : Classes C ≃ Classes (appendInsertion C f) :=
  Equiv.ofBijective (cycleMap f) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro h
      apply Quotient.sound
      exact (sameCycle_append_old f _ _).mp (Quotient.exact h)
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        obtain ⟨a, rfl⟩ := (spinAppend nf κ).surjective x
        rcases a with a | u
        · exact ⟨Quotient.mk _ a, rfl⟩
        · have hu : u = () := Subsingleton.elim _ _
          subst u
          refine ⟨Quotient.mk _ (.inr f.1), ?_⟩
          rw [cycleMap_mk, spinAppend_internal, spinAppend_new]
          exact Quotient.sound (sameCycle_append_new f))

/-- The cycle map takes the cycle of an old slot to the cycle of its old-label image. -/
theorem cycleAppend_mk (a : SpinEnds C) :
    cycleAppend f (Quotient.mk _ a) = Quotient.mk _ (spinAppend nf κ (.inl a)) := rfl

/-- The closed fermion cycles before and after insertion are in bijection; the
external fermion slots have not changed. -/
def closedLoopAppend : ClosedLoop C ≃ ClosedLoop (appendInsertion C f) :=
  Equiv.subtypeEquiv (cycleAppend f) fun q => by
    refine forall_congr' fun i => not_congr ?_
    rw [← (cycleAppend f).injective.eq_iff, cycleAppend_mk, spinAppend_external]

/-- Transport the independent flavour assigned to each closed fermion cycle. -/
def colorAppend (F : Type) : Color C F ≃ Color (appendInsertion C f) F :=
  Equiv.arrowCongr (closedLoopAppend f) (Equiv.refl F)

/-- The closed-loop tag of an old fermion slot is transported by the cycle bijection. -/
theorem tag_append_old (a : SpinEnds C) :
    tag (appendInsertion C f) (spinAppend nf κ (.inl a)) =
      (tag C a).map (closedLoopAppend f) := by
  have hq : orbit (appendInsertion C f) (spinAppend nf κ (.inl a)) =
      cycleAppend f (orbit C a) := rfl
  unfold tag classify
  rw [hq]
  by_cases h : ∀ i : Fin nf, orbit C (.inl i) ≠ orbit C a
  · have h' : ∀ i : Fin nf, orbit (appendInsertion C f) (.inl i) ≠
        cycleAppend f (orbit C a) := fun i e => h i ((cycleAppend f).injective
      (by exact e))
    rw [dite_eq_left h, dite_eq_left h']
    rfl
  · have h' : ¬ ∀ i : Fin nf, orbit (appendInsertion C f) (.inl i) ≠
        cycleAppend f (orbit C a) := by
      intro hh
      apply h
      intro i e
      apply hh i
      rw [← e]
      rfl
    rw [dite_eq_right h, dite_eq_right h']
    rfl

/-- The flavour on an original fermion vertex is unchanged by insertion. -/
theorem flavor_append_old (Φ : Lepton.Flavors F) (x : Color C F)
    (t : Wick.FermionVertex κ) :
    coloring Φ (colorAppend f F x) (oldFermion t) = coloring Φ x t := by
  unfold coloring
  rw [← spinAppend_internal (nf := nf), tag_append_old]
  cases h : tag C (.inr t)
  · rfl
  · simp [colorAppend]

/-- The inserted vertex has the flavour of the split propagator's original cycle. -/
theorem flavor_append_new (Φ : Lepton.Flavors F) (x : Color C F) :
    coloring Φ (colorAppend f F x) (newFermion κ) = coloring Φ x f.1 := by
  have ht : tag (appendInsertion C f) (.inr (newFermion κ)) =
      tag (appendInsertion C f) (.inr (oldFermion f.1)) := by
    unfold tag orbit
    exact congrArg (classify (appendInsertion C f)) (Quotient.sound (sameCycle_append_new f).symm)
  unfold coloring
  rw [ht]
  exact flavor_append_old f Φ x f.1

/-- The product of the Pauli–Villars weights of the closed fermion cycles is
unchanged after inserting a photon on one of the fermion lines. -/
theorem loopWeights_append (Φ : Lepton.Flavors F) (x : Color C F) :
    (∏ z, (Φ.coeff (colorAppend f F x z) : ℂ)) =
      ∏ z, (Φ.coeff (x z) : ℂ) := by
  symm
  exact Fintype.prod_equiv (closedLoopAppend f) _ _ fun z => by simp [colorAppend]

end

end QED.Textbook.Insertion

end
