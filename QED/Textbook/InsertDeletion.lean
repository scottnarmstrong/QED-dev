/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertGraph
public import Mathlib.GroupTheory.Perm.Finite

/-!
# Deleting the last ordinary photon vertex from an irreducible graph
-/

@[expose] public section

open Equiv Relation QED.WickModel QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable {B : Contraction nf (na + 1) (appendGauge κ)}

private def crossesLast (i : Line B) : Prop :=
  (i.ends.1 = Fin.last N) ≠ (i.ends.2 = Fin.last N)

private theorem crossing_edge {S : Set (Line B)} {u v : Fin (N + 1)}
    (h : ReflTransGen (Joined B S) u v) :
    (u = Fin.last N) ≠ (v = Fin.last N) → ∃ i ∉ S, crossesLast i := by
  induction h with
  | refl =>
    intro hn
    exact (hn rfl).elim
  | @tail b c _ hbc ih =>
    intro hn
    by_cases he : (b = Fin.last N) = (c = Fin.last N)
    · exact ih (fun h => hn (h.trans he))
    · obtain ⟨i, hi, hend | hend⟩ := hbc
      · refine ⟨i, hi, ?_⟩
        rwa [crossesLast, hend]
      · refine ⟨i, hi, ?_⟩
        rw [crossesLast, hend]
        exact Ne.symm he

private theorem photon_at_last (s : Wick.PhotonSlot (appendGauge κ))
    (h : s.1 = Fin.last N) : s = newPhoton κ := by
  obtain ⟨r, hr⟩ := (photonAppend κ).surjective s
  rcases r with t | u
  · change oldPhoton t = s at hr
    exact (Fin.castSucc_ne_last _ ((congrArg Sigma.fst hr).trans h)).elim
  · exact hr.symm

private theorem no_photon_at_last
    (he : B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) (u : PhotonLine B) :
    u.1.1 ≠ Fin.last N ∧ u.head.1 ≠ Fin.last N := by
  constructor
  · intro h
    have hh := back u
    rw [photon_at_last u.1 h] at hh
    have hx := B.1.2.injective (hh.trans he.symm)
    cases hx
  · intro h
    have hh := photon u
    rw [photon_at_last u.head h] at hh
    have hx := B.1.2.injective (hh.trans he.symm)
    cases hx

private theorem crossing_fermions
    (he : B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) {i : Line B}
    (h : crossesLast i) :
    ∃ f : FermionLine B, i = .inl f ∧
      ((f.1 = newFermion κ ∧ f.tail ≠ newFermion κ) ∨
       (f.tail = newFermion κ ∧ f.1 ≠ newFermion κ)) := by
  rcases i with f | u
  · refine ⟨f, rfl, ?_⟩
    have hh : (f.1.1 = Fin.last N) ≠ (f.tail.1 = Fin.last N) := Ne.symm h
    by_cases ha : f.1.1 = Fin.last N
    · left
      refine ⟨Subtype.ext ha, ?_⟩
      intro hb
      exact hh (propext ⟨fun _ => congrArg Subtype.val hb, fun _ => ha⟩)
    · right
      refine ⟨Subtype.ext ?_, fun hb => ha (congrArg Subtype.val hb)⟩
      by_contra hn
      exact hh (propext ⟨fun h => (ha h).elim, fun h => (hn h).elim⟩)
  · obtain ⟨h₁, h₂⟩ := no_photon_at_last he u
    exact (h (propext ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩)).elim

/-- In a non-singleton irreducible graph whose last ordinary gauge vertex carries
the last external photon, the fermion fields of that vertex are attached to two
distinct internal propagators going to other vertices. -/
theorem probe_two_fermion_lines (hN : 0 < N) (hc : IsOnePI B)
    (he : B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) :
    ∃ f g : FermionLine B,
      f.1 = newFermion κ ∧ g.tail = newFermion κ ∧
      f.tail ≠ newFermion κ ∧ g.1 ≠ newFermion κ := by
  let v : Fin N := ⟨0, hN⟩
  have h := hc.2.1 (Fin.last N) v.castSucc
  obtain ⟨i, _, hi⟩ := crossing_edge h (by
    intro h
    exact Fin.castSucc_ne_last v (h ▸ rfl))
  have hj := not_not.mp (hc.2.2 i)
  obtain ⟨j, hij, hj'⟩ := crossing_edge hj hi
  obtain ⟨f, rfl, hf⟩ := crossing_fermions he hi
  obtain ⟨g, rfl, hg⟩ := crossing_fermions he hj'
  have hfg : f ≠ g := fun h => hij (Set.mem_singleton_iff.mpr (congrArg Sum.inl h.symm))
  rcases hf with ⟨hf, hf'⟩ | ⟨hf, hf'⟩
  · rcases hg with ⟨hg, hg'⟩ | ⟨hg, hg'⟩
    · exact (hfg (Subtype.ext (hf.trans hg.symm))).elim
    · exact ⟨f, g, hf, hg, hf', hg'⟩
  · rcases hg with ⟨hg, hg'⟩ | ⟨hg, hg'⟩
    · exact ⟨g, f, hg, hf, hg', hf'⟩
    · exact (hfg (tail_inj (hf.trans hg.symm))).elim

private theorem oldFermion_of_ne_new (t : Wick.FermionVertex (appendGauge κ))
    (h : t ≠ newFermion κ) : ∃ u, oldFermion u = t := by
  obtain ⟨u, hu⟩ := (fermionAppend κ).surjective t
  rcases u with u | r
  · exact ⟨u, hu⟩
  · exact (h hu.symm).elim

private theorem photon_delete (B : Contraction nf (na + 1) (appendGauge κ))
    (h : B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) :
    ∃ τ : Perm (Fin na ⊕ Wick.PhotonSlot κ),
      (∀ a, τ (τ a) = a ∧ τ a ≠ a) ∧
        (lightAppend na κ).permCongr (extendLight τ) = B.1.2 := by
  let p := (lightAppend na κ).symm.permCongr B.1.2
  have h₁ : p (.inr (.inl ())) = .inr (.inr ()) := by
    apply (lightAppend na κ).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      lightAppend_new_external, lightAppend_new_internal, h]
  have h₂ : p (.inr (.inr ())) = .inr (.inl ()) := by
    have hh := (B.2 (.inl (Fin.last na))).1
    rw [h] at hh
    apply (lightAppend na κ).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      lightAppend_new_external, lightAppend_new_internal, hh]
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
  have hh : (lightAppend na κ).permCongr (extendLight τ) = B.1.2 := by
    rw [extendLight, hr]
    exact (lightAppend na κ).permCongr.apply_symm_apply _
  refine ⟨τ, ?_, hh⟩
  intro a
  have ha (x : Fin na ⊕ Wick.PhotonSlot κ) :
      B.1.2 (lightAppend na κ (.inl x)) = lightAppend na κ (.inl (τ x)) := by
    rw [← hh, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have he := B.2 (lightAppend na κ (.inl a))
  rw [ha, ha] at he
  exact ⟨Sum.inl.inj ((lightAppend na κ).injective he.1),
    fun h => he.2 (congrArg (fun y => lightAppend na κ (.inl y)) h)⟩

/-- Deleting the last gauge vertex with its distinguished photon from a proper
non-singleton graph gives a unique original pairing with a marked internal
fermion line, whose insertion recovers the graph. -/
theorem appendInsertion_delete (hN : 0 < N) (hc : IsOnePI B)
    (he : B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)) :
    ∃ (C : Contraction nf na κ) (f : FermionLine C), appendInsertion C f = B := by
  obtain ⟨f, g, hf, hg, hf', hg'⟩ := probe_two_fermion_lines hN hc he
  obtain ⟨u, hu⟩ := oldFermion_of_ne_new f.tail hf'
  obtain ⟨t, ht⟩ := oldFermion_of_ne_new g.1 hg'
  let p := (spinAppend nf κ).symm.permCongr B.1.1
  have h₁ : p (.inr ()) = .inl (.inr u) := by
    have hh := sigma f
    rw [hf, ← hu] at hh
    apply (spinAppend nf κ).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      spinAppend_new, spinAppend_internal, hh]
  have h₂ : p (.inl (.inr t)) = .inr () := by
    have hh := sigma g
    rw [← ht, hg] at hh
    apply (spinAppend nf κ).injective
    simp only [p, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      spinAppend_new, spinAppend_internal, hh]
  obtain ⟨σ, a, hσ⟩ := splice_surjective p (by rw [h₁]; simp)
  have ha : a = .inr t := by
    have h := (splicePerm σ a).injective (show splicePerm σ a (.inl a) =
        splicePerm σ a (.inl (.inr t)) by rw [splice_at, hσ, h₂])
    exact Sum.inl.inj h
  subst a
  have hu' : σ (.inr t) = .inr u := by
    have hh := congrArg (fun s : Perm ((Fin nf ⊕ Wick.FermionVertex κ) ⊕ Unit) =>
      s (.inr ())) hσ
    rw [splice_new, h₁] at hh
    exact Sum.inl.inj hh
  obtain ⟨τ, hτ, hh⟩ := photon_delete B he
  let C : Contraction nf na κ := ⟨(σ, τ), hτ⟩
  let f : FermionLine C := ⟨t, by change (σ (.inr t)).isRight; rw [hu']; rfl⟩
  refine ⟨C, f, Subtype.ext (Prod.ext ?_ hh)⟩
  change (spinAppend nf κ).permCongr (splicePerm σ (.inr t)) = B.1.1
  rw [hσ]
  exact (spinAppend nf κ).permCongr.apply_symm_apply _

/-- Attachment of the external fields of the inserted graph implies attachment
of the original graph's external fields. -/
theorem appendInsertion_remove_attached {C : Contraction nf na κ} (f : FermionLine C)
    (h : ExternalsAttached (appendInsertion C f)) : ExternalsAttached C := by
  constructor
  · intro i j he
    apply h.1 i j
    have hh := appendInsertion_spin_other f (.inl i) (by simp)
    rw [spinAppend_external, he, spinAppend_external] at hh
    exact hh
  · intro i j he
    apply h.2 i.castSucc j.castSucc
    have hh := appendInsertion_light_other f (.inl i)
    rw [lightAppend_external, he, lightAppend_external] at hh
    exact hh

/-- Deleting the last inserted ordinary photon from a proper graph with more than
one vertex recovers a proper graph. -/
theorem appendInsertion_remove_onePI {C : Contraction nf na κ} (f : FermionLine C)
    (h : IsOnePI (appendInsertion C f)) : IsOnePI C :=
  ⟨appendInsertion_remove_attached f h.1, appendInsertion_remove_graph f h⟩

private theorem labelled_injective :
    Function.Injective (fun p : Σ C : Contraction nf na κ, FermionLine C =>
      appendInsertion p.1 p.2) := by
  intro p q h
  obtain ⟨C, f⟩ := p
  obtain ⟨D, g⟩ := q
  have hσ : splicePerm C.1.1 (.inr f.1) = splicePerm D.1.1 (.inr g.1) :=
    (spinAppend nf κ).permCongr.injective (congrArg (fun B => B.1.1) h)
  have hh : (C.1.1, (.inr f.1 : SpinEnds C)) = (D.1.1, (.inr g.1 : SpinEnds D)) :=
    @splice_injective (SpinEnds C) _ _ hσ
  have hσ' : C.1.1 = D.1.1 := congrArg (fun x : Perm (SpinEnds C) × SpinEnds C => x.1) hh
  have hf : f.1 = g.1 := Sum.inr.inj (congrArg (fun x : Perm (SpinEnds C) × SpinEnds C => x.2) hh)
  have hτ : extendLight C.1.2 = extendLight D.1.2 :=
    (lightAppend na κ).permCongr.injective (congrArg (fun B => B.1.2) h)
  have hτ' : C.1.2 = D.1.2 := by
    ext x
    exact Sum.inl.inj (congrArg (fun p => p (.inl x)) hτ)
  have hCD : C = D := Subtype.ext (Prod.ext hσ' hτ')
  subst D
  have hfg : f = g := Subtype.ext hf
  subst g
  rfl

/-- Insert the final ordinary gauge vertex on a marked line of an irreducible contraction. -/
def appendInsertionMap
    (p : Σ C : {C : Contraction nf na κ // IsOnePI C}, FermionLine C.1) :
    {B : Contraction nf (na + 1) (appendGauge κ) //
      IsOnePI B ∧ B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)} :=
  ⟨appendInsertion p.1.1 p.2, appendInsertion_onePI p.2 p.1.2,
    appendInsertion_photon p.1.1 p.2⟩

/-- The enlarged irreducible pairing determines both the original pairing and the marked line. -/
theorem appendInsertionMap_injective :
    Function.Injective (appendInsertionMap (nf := nf) (na := na) (κ := κ)) := by
  rintro ⟨⟨C, hc⟩, f⟩ ⟨⟨D, hd⟩, g⟩ h
  have he : (⟨C, f⟩ : Σ C : Contraction nf na κ, FermionLine C) = ⟨D, g⟩ :=
    labelled_injective (congrArg Subtype.val h)
  have hCD : C = D := congrArg Sigma.fst he
  subst D
  have hfg : f = g := eq_of_heq (Sigma.mk.inj he).2
  subst g
  rfl

/-- Every irreducible pairing with the final marked gauge vertex is obtained by insertion. -/
theorem appendInsertionMap_surjective (hN : 0 < N) :
    Function.Surjective (appendInsertionMap (nf := nf) (na := na) (κ := κ)) := by
  intro B
  obtain ⟨C, f, h⟩ := appendInsertion_delete hN B.2.1 B.2.2
  have hC : IsOnePI C := appendInsertion_remove_onePI f (h.symm ▸ B.2.1)
  exact ⟨⟨⟨C, hC⟩, f⟩, Subtype.ext h⟩

/-- For any original positive vertex count, insertion of the last ordinary gauge
vertex is a bijection between irreducible Wick pairings with a marked internal
fermion line and irreducible enlarged pairings with the last external photon
attached to that last gauge vertex. -/
def appendInsertionEquiv (hN : 0 < N) :
    (Σ C : {C : Contraction nf na κ // IsOnePI C}, FermionLine C.1) ≃
      {B : Contraction nf (na + 1) (appendGauge κ) //
        IsOnePI B ∧ B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)} :=
  Equiv.ofBijective appendInsertionMap
    ⟨appendInsertionMap_injective, appendInsertionMap_surjective hN⟩

end

end QED.Textbook.Insertion

end
