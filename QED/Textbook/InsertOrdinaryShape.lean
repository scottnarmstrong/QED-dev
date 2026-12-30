/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertOrdinaryIntegral
public import QED.Textbook.InsertBookGrade

/-!
# The labelled graph sum for an ordinary insertion
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- The gradings of a fixed kind sequence that have the specified total charge order. -/
def ordinaryGrades (κ : Fin N → Wick.VertexKind) (K : ℕ) : Finset (Grading κ) :=
  (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
    (fun g => gradedOrder κ g = K)

/-- Fitting in the finite range of grades is automatic at the given charge order. -/
theorem mem_ordinaryGrades (g : Grading κ) (K : ℕ) :
    g ∈ ordinaryGrades κ K ↔ gradedOrder κ g = K := by
  unfold ordinaryGrades
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro t
  have ht := twice_grade_le_order g t
  rw [Finset.mem_range]
  omega

/-- The final external photon is at a specified ordinary vertex of an irreducible
graph, on a closed fermion cycle or an open path according to the flag. -/
def ordinaryAt (C : Contraction nf (na + 1) κ) (v : Fin N) (closed : Bool) : Prop :=
  IsOnePI C ∧ κ v = .gauge ∧ ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
    t.1 = v ∧ s.1 = v ∧ C.1.2 (.inl (Fin.last na)) = .inr s ∧
      (tag C (.inr t)).isSome = closed

/-- The distinguished external photon identifies a unique vertex label. -/
theorem ordinaryAt_unique {C : Contraction nf (na + 1) κ} {v u : Fin N}
    {closed : Bool} (hv : ordinaryAt C v closed) (hu : ordinaryAt C u closed) : v = u := by
  obtain ⟨_, _, t, s, _, hs, hp, _⟩ := hv
  obtain ⟨_, _, t', s', _, hs', hp', _⟩ := hu
  exact hs.symm.trans ((congrArg Sigma.fst (Sum.inr.inj (hp.symm.trans hp'))).trans hs')

/-- Selecting ordinary marks without regard to their label is equivalent to
selecting a mark at some vertex label. -/
theorem ordinaryAt_exists (C : Contraction nf (na + 1) κ) (closed : Bool) :
    (IsOnePI C ∧ markedKind C .gauge closed) ↔ ∃ v, ordinaryAt C v closed := by
  constructor
  · rintro ⟨hc, t, s, hs, hp, hk, hz⟩
    exact ⟨t.1, hc, hk, t, s, rfl, hs, hp, hz⟩
  · rintro ⟨v, hc, hk, t, s, ht, hs, hp, hz⟩
    exact ⟨hc, t, s, hs.trans ht.symm, hp, ht.symm ▸ hk, hz⟩

/-- The sum over all possible labels of the marked vertex counts a selected
contraction exactly once. -/
theorem ordinaryAt_sum (C : Contraction nf (na + 1) κ) (closed : Bool) (W : ℂ) :
    (if IsOnePI C ∧ markedKind C .gauge closed then W else 0) =
      ∑ v, if ordinaryAt C v closed then W else 0 := by
  by_cases h : IsOnePI C ∧ markedKind C .gauge closed
  · obtain ⟨v, hv⟩ := (ordinaryAt_exists C closed).mp h
    rw [ite_eq_left h, Finset.sum_eq_single v]
    · rw [ite_eq_left hv]
    · intro u _ hu
      exact ite_eq_right (fun hx => hu (ordinaryAt_unique hx hv))
    · simp
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun hv =>
      h ((ordinaryAt_exists C closed).mpr ⟨v, hv⟩)

/-- Any kind sequence with an ordinary last vertex is the extension of its
restriction to the previous vertices. -/
theorem exists_appendGauge (κ' : Fin (N + 1) → Wick.VertexKind)
    (hk : κ' (Fin.last N) = .gauge) : ∃ κ, appendGauge κ = κ' := by
  refine ⟨fun j => κ' j.castSucc, ?_⟩
  funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · simp [appendGauge]
  · simp [appendGauge, hk]

/-- Extending the grading is a bijection, since the new vertex is ordinary. -/
def ordinaryGradeEquiv (κ : Fin N → Wick.VertexKind) :
    Grading κ ≃ Grading (appendGauge κ) :=
  Equiv.arrowCongr (ctAppend κ) (Equiv.refl ℕ)

/-- At the appended ordinary vertex there is exactly one fermion slot and one
photon slot. The selection at that vertex is precisely the attachment of
the distinguished photon and the required closed-cycle flag. -/
theorem ordinaryAt_last (B : Contraction nf (na + 1) (appendGauge κ)) (closed : Bool) :
    ordinaryAt B (Fin.last N) closed ↔
      (IsOnePI B ∧ B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) ∧
        (tag B (.inr (newFermion κ))).isSome = closed := by
  constructor
  · rintro ⟨hc, _, t, s, ht, hs, hp, hz⟩
    have ht' : t = newFermion κ := Subtype.ext ht
    have hs' : s = newPhoton κ := by
      obtain ⟨u, hu⟩ := (photonAppend κ).surjective s
      rcases u with u | u
      · change oldPhoton u = s at hu
        exact (Fin.castSucc_ne_last _ ((congrArg Sigma.fst hu).trans hs)).elim
      · exact hu.symm
    subst t
    subst s
    exact ⟨⟨hc, hp⟩, hz⟩
  · rintro ⟨⟨hc, hp⟩, hz⟩
    exact ⟨hc, by simp [appendGauge], newFermion κ, newPhoton κ, rfl, rfl, hp, hz⟩

/-- The new vertex belongs to a closed fermion cycle precisely when the old
propagator belonged to a closed cycle. -/
theorem ordinaryTag_append {C : Contraction nf na κ} (f : FermionLine C) :
    (tag (appendInsertion C f) (.inr (newFermion κ))).isSome =
      (tag C (.inr f.1)).isSome := by
  have ht : tag (appendInsertion C f) (.inr (newFermion κ)) =
      tag (appendInsertion C f) (.inr (oldFermion f.1)) := by
    unfold tag orbit
    exact congrArg (classify (appendInsertion C f))
      (Quotient.sound (sameCycle_append_new f).symm)
  rw [ht, ← spinAppend_internal (nf := nf), tag_append_old]
  cases tag C (.inr f.1) <;> rfl

/-- Relabelling the slots gives a bijection of contractions, as each of the
two pairings is conjugated by its own slot equivalence. -/
def ordinaryRelabelEquiv (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) :
    Contraction nf na κ ≃ Contraction nf na κ' :=
  Equiv.subtypeEquiv ((extFK (nf := nf) π hκ).permCongr.prodCongr
    (extPK (nA := na) π hκ).permCongr) fun p => by
    constructor
    · intro h b
      obtain ⟨a, rfl⟩ := (extPK (nA := na) π hκ).surjective b
      change (extPK π hκ).permCongr p.2 ((extPK π hκ).permCongr p.2
        (extPK π hκ a)) = extPK π hκ a ∧
        (extPK π hκ).permCongr p.2 (extPK π hκ a) ≠ extPK π hκ a
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact ⟨by rw [(h a).1], fun he => (h a).2 ((extPK π hκ).injective he)⟩
    · intro h a
      have hh := h (extPK (nA := na) π hκ a)
      change (extPK π hκ).permCongr p.2 ((extPK π hκ).permCongr p.2
        (extPK π hκ a)) = extPK π hκ a ∧
        (extPK π hκ).permCongr p.2 (extPK π hκ a) ≠ extPK π hκ a at hh
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hh
      exact ⟨(extPK π hκ).injective hh.1,
        fun he => hh.2 (congrArg (extPK π hκ) he)⟩

/-- The relabelling of the grades is a bijection. -/
def ordinaryRelabelGrades (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) :
    Grading κ ≃ Grading κ' :=
  Equiv.arrowCongr (ctMap π hκ) (Equiv.refl ℕ)

end

end QED.Textbook.Insertion

end
