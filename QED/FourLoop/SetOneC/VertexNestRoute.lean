/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestFactor
public import QED.GradedProof.X1CRoute
public import QED.TwoLoop.LoopBoundTwoExact

/-!
# The loop momenta of the attached graph

The attached graph has one loop more than the inner graph. The photon momentum `k` and the loop
momenta `q` of the inner graph are loop momenta of the attached graph: they differ from its
canonical loop momenta by an integer matrix of determinant `±1` and a shift.
-/

@[expose] public section

open QED.WickModel QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Relabel

namespace QED.FourLoop.DressedLoop.Nest

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ}
  {a₀ a₁ : Wick.PhotonSlot κ}

/-! ### Connectivity -/

theorem ends_electron (f : Fin 2 ⊕ FermionLine B) : Line.ends (.inl (electrons B f)) =
    f.elim ![(corner 1, corner 0), (corner 2, corner 1)]
      fun f => (place f.tail.1, place f.1.1) := by
  rcases f with i | f
  · fin_cases i <;> rfl
  · exact Prod.ext (congrArg Subtype.val (tail_in f)) rfl

theorem ends_light (h : Legs B a₀ a₁) (u : Fin 2 ⊕ PhotonLine B) :
    Line.ends (.inr (lights h u)) =
    u.elim ![(corner 0, place a₀.1), (corner 2, place a₁.1)]
      fun u => (place u.1.1, place u.head.1) := by
  rcases u with i | u
  · fin_cases i
    · exact Prod.ext rfl (congrArg Sigma.fst (head_zero h))
    · exact Prod.ext rfl (congrArg Sigma.fst (head_one h))
  · exact Prod.ext rfl (congrArg Sigma.fst (head_in h u))

theorem vertex_cases (v : Fin (N + 3)) : (∃ i, v = corner i) ∨ ∃ t : Fin N, v = place t := by
  refine Fin.cases (.inl ⟨0, rfl⟩) (fun v => ?_) v
  refine Fin.cases (.inl ⟨1, rfl⟩) (fun v => ?_) v
  exact Fin.cases (.inl ⟨2, rfl⟩) (fun v => .inr ⟨v, rfl⟩) v

theorem connected_attach (h : Legs B a₀ a₁) (hc : VerticesConnected B) :
    VerticesConnected (attach B) := by
  have symm {u v : Fin (N + 3)} := QED.TwoLoop.LoopBound.reflTransGen_joined_symm
    (C := attach B) (S := ∅) (u := u) (w := v)
  have inner (s t : Fin N) : Relation.ReflTransGen (Joined (attach B) ∅) (place s) (place t) := by
    refine Relation.ReflTransGen.lift place ?_ _ _ (hc s t)
    rintro u w ⟨f, -, hf⟩
    rcases f with f | f
    · refine ⟨.inl (electrons B (.inr f)), id, ?_⟩
      rw [ends_electron]
      refine hf.imp ?_ ?_ <;> intro e <;> cases e <;> rfl
    · refine ⟨.inr (lights h (.inr f)), id, ?_⟩
      rw [ends_light]
      refine hf.imp ?_ ?_ <;> intro e <;> cases e <;> rfl
  have e0 : Relation.ReflTransGen (Joined (attach B) ∅) (corner 0) (place a₀.1) :=
    .single ⟨.inr (lights h (.inl 0)), id, .inl (ends_light h _)⟩
  have e2 : Relation.ReflTransGen (Joined (attach B) ∅) (corner 2) (place a₀.1) :=
    .head ⟨.inr (lights h (.inl 1)), id, .inl (ends_light h _)⟩ (inner _ _)
  have e1 : Relation.ReflTransGen (Joined (attach B) ∅) (corner 1) (place a₀.1) :=
    .head ⟨.inl (electrons B (.inl 0)), id, .inl (ends_electron _)⟩ e0
  have all (v : Fin (N + 3)) : Relation.ReflTransGen (Joined (attach B) ∅) v (place a₀.1) := by
    rcases vertex_cases v with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · fin_cases i
      exacts [e0, e1, e2]
    · exact inner _ _
  exact fun u v => (all u).trans (symm (all v))

theorem attached_attach (B : Contraction 0 2 κ) : ExternalsAttached (attach B) := by
  constructor
  · intro i j
    rw [fermion_out]; simp
  · intro i j
    rw [photon_ext]; simp

theorem loopCount_attach (h : Legs B a₀ a₁) (hc : VerticesConnected B) :
    loopCount (attach B) = loopCount B + 1 := by
  have h1 := QED.TwoLoop.LoopBoundTwo.loopCount_add_eq (connected_attach h hc) (Nat.succ_pos _)
  have h2 := QED.TwoLoop.LoopBoundTwo.loopCount_add_eq hc a₀.1.pos
  have h3 : Nat.card (Line (attach B)) = Nat.card (Line B) + 4 := by
    rw [Nat.card_sum, Nat.card_sum, ← Nat.card_congr (electrons B), ← Nat.card_congr (lights h),
      Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin]
    ring
  omega

/-! ### Conservation -/

variable (h : Legs B a₀ a₁) (p' p k : Vec) (q : Line B → Vec)

theorem inflow_split {nf nA M : ℕ} {κ' : Fin M → Wick.VertexKind} {C : Contraction nf nA κ'}
    {i₁ : Fintype (FermionLine C)} {i₂ : Fintype (PhotonLine C)} (P : Line C → Vec) (v : Fin M) :
    inflow P v =
      ∑ f : FermionLine C, ((if f.1.1 = v then P (.inl f) else 0) -
        (if f.tail.1 = v then P (.inl f) else 0)) +
      ∑ u : PhotonLine C, ((if u.head.1 = v then P (.inr u) else 0) -
        (if u.1.1 = v then P (.inr u) else 0)) := by
  exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans
    (@Fintype.sum_sum_type _ _ _ i₁ i₂ _ fun g : Line C =>
      (if g.ends.2 = v then P g else 0) - (if g.ends.1 = v then P g else 0))

theorem inflow_attach (P : Line (attach B) → Vec) (v : Fin (N + 3)) : inflow P v =
    (∑ f, ((if (Line.ends (.inl (electrons B f))).2 = v then P (.inl (electrons B f)) else 0) -
      (if (Line.ends (.inl (electrons B f))).1 = v then P (.inl (electrons B f)) else 0))) +
    ∑ u, ((if (Line.ends (.inr (lights h u))).2 = v then P (.inr (lights h u)) else 0) -
      (if (Line.ends (.inr (lights h u))).1 = v then P (.inr (lights h u)) else 0)) := by
  rw [inflow_split (i₁ := inferInstance) (i₂ := inferInstance)]
  exact congrArg₂ _ (Fintype.sum_equiv (electrons B) _ _ fun _ => rfl).symm
    (Fintype.sum_equiv (lights h) _ _ fun _ => rfl).symm

theorem corner_val (i : Fin 3) : (corner (N := N) i).val = i.val := by
  fin_cases i <;> rfl

theorem corner_injective : Function.Injective (corner (N := N)) := fun i j h =>
  Fin.ext ((corner_val i).symm.trans ((congrArg Fin.val h).trans (corner_val j)))

theorem corner_ne_place (i : Fin 3) (t : Fin N) : corner i ≠ place t := by
  intro h
  have h' := congrArg Fin.val h
  fin_cases i
  · exact absurd (show 0 = t.val + 3 from h') (by omega)
  · exact absurd (show 1 = t.val + 3 from h') (by omega)
  · exact absurd (show 2 = t.val + 3 from h') (by omega)

theorem external_attach (v : Fin (N + 3)) :
    externalMomentum (attach B) (fun _ => p') (fun _ => p) (fun _ => p' - p) v =
      (if corner 2 = v then p else 0) + (if corner 1 = v then p' - p else 0) -
        (if corner 0 = v then p' else 0) := by
  unfold externalMomentum
  simp only [Fin.sum_univ_one]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine if_congr ?_ rfl rfl
  · constructor
    · rintro ⟨t, rfl, ht⟩
      obtain ⟨t, rfl⟩ := (fermions κ).surjective t
      rcases t with t | t
      · fin_cases t
        · exact absurd ((fermion_zero B).symm.trans ht) (by simp)
        · exact absurd ((fermion_one B).symm.trans ht) (by simp)
        · rfl
      · exact absurd ((fermion_in B t).symm.trans ht) (by simp)
    · rintro rfl
      exact ⟨fermionAt κ 2, rfl, fermion_two B⟩
  · constructor
    · rintro ⟨a, rfl, ha⟩
      rw [← Sum.inr_injective ((photon_ext B 0).symm.trans ha)]
      rfl
    · rintro rfl
      exact ⟨photonAt κ 1, rfl, photon_ext B 0⟩
  · constructor
    · rintro ⟨a, rfl, ha⟩
      rw [← Sum.inr_injective ((fermion_out B 0).symm.trans ha)]
      rfl
    · rintro rfl
      exact ⟨fermionAt κ 0, rfl, fermion_out B 0⟩

include h in
theorem external_inner (t : Fin N) : externalMomentum B ![] ![] ![k, -k] t =
    (if a₀.1 = t then k else 0) + (if a₁.1 = t then -k else 0) := by
  unfold externalMomentum
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, sub_zero, Fin.sum_univ_two]
  refine congrArg₂ _ ?_ ?_ <;> refine if_congr ?_ rfl rfl
  · constructor
    · rintro ⟨a, rfl, ha⟩
      rw [Sum.inr_injective (h.zero.symm.trans ha)]
    · exact fun e => ⟨a₀, e, h.zero⟩
  · constructor
    · rintro ⟨a, rfl, ha⟩
      rw [Sum.inr_injective (h.one.symm.trans ha)]
    · exact fun e => ⟨a₁, e, h.one⟩

/-- **Conservation**: if the inner momenta are conserved with external momenta `k` and `-k`, then
the momenta of the attached graph are conserved. -/
theorem conserved_spread (hq : IsConserved B ![] ![] ![k, -k] q) :
    IsConserved (attach B) (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (spread h (p' + k) (p + k) k q) := by
  have hp {s t : Fin N} : place s = place t ↔ s = t := by simp [place]
  intro v
  rw [inflow_attach h, external_attach, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ends_electron, ends_light h, spread_electron, spread_light, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases vertex_cases v with ⟨i, rfl⟩ | ⟨t, rfl⟩
  · simp only [corner_injective.eq_iff, (corner_ne_place _ _).symm, ite_false, sub_self,
      Finset.sum_const_zero, add_zero]
    fin_cases i <;> (simp; try abel)
  · simp only [corner_ne_place, ite_false, hp, sub_zero, add_zero, zero_add]
    have hh := hq t
    rw [external_inner h, inflow_split (i₁ := inferInstance) (i₂ := inferInstance)] at hh
    linear_combination hh

/-! ### The change of the loop momenta -/

/-- The momenta of the attached graph at loop momenta `(k, q)`. -/
noncomputable def nested (h : Legs B a₀ a₁) (p' p : Vec) (ℓ : Fin (loopCount B + 1) → Vec) :
    Line (attach B) → Vec :=
  spread h (p' + ℓ 0) (p + ℓ 0) (ℓ 0) (lineMomentum₂ B ![] ![] ![ℓ 0, -ℓ 0] (Fin.tail ℓ))

theorem exists_route (hc : VerticesConnected B) :
    ∃ M : Matrix (Fin (loopCount B + 1)) (Fin (loopCount B + 1)) ℤ, IsUnit M.det ∧
      ∃ a : Fin (loopCount B + 1) → Vec, ∀ ℓ, nested h p' p ℓ =
        lineMomentum₂ (attach B) (fun _ => p') (fun _ => p) (fun _ => p' - p) (matAct M ℓ + a) := by
  refine QED.GradedProof.X1C.exists_routing_change_of_isConserved (loopCount_attach h hc)
    (nested h p' p) (fun ℓ => ?_) (fun f => ?_) (fun r => ?_)
  · refine conserved_spread h p' p _ _ (isConserved_lineMomentum₂ hc ?_ _)
    simp only [external_inner h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, add_neg_cancel]
  · have hin (f : Line B) : IsIntAffine fun ℓ : Fin (loopCount B + 1) → Vec =>
        lineMomentum₂ B ![] ![] ![ℓ 0, -ℓ 0] (Fin.tail ℓ) f := by
      classical
      have h0 := IsIntAffine.apply (L := loopCount B + 1) 0
      have hch (g : Line B) : IsIntAffine fun ℓ : Fin (loopCount B + 1) → Vec =>
          chordMomentum (Fin.tail ℓ) g := by
        unfold chordMomentum
        split_ifs with hg
        · exact IsIntAffine.apply _
        · exact IsIntAffine.const 0
      unfold lineMomentum₂
      split_ifs with hf
      · exact hch f
      · refine IsIntAffine.sum _ fun v => IsIntAffine.add ?_ (IsIntAffine.sum _ fun g => ?_)
        · simp only [external_inner h]
          exact (IsIntAffine.ite _ h0 (.const 0)).add (IsIntAffine.ite _ h0.neg (.const 0))
        · exact (IsIntAffine.ite _ (hch g) (.const 0)).sub (IsIntAffine.ite _ (hch g) (.const 0))
    have h0 := IsIntAffine.apply (L := loopCount B + 1) 0
    rcases f with f | u
    · obtain ⟨f, rfl⟩ := (electrons B).surjective f
      simp only [nested, spread_electron]
      rcases f with i | f
      · fin_cases i
        · exact (IsIntAffine.const p').add h0
        · exact (IsIntAffine.const p).add h0
      · exact hin (.inl f)
    · obtain ⟨u, rfl⟩ := (lights h).surjective u
      simp only [nested, spread_light]
      rcases u with i | u
      · fin_cases i
        · exact h0
        · exact h0.neg
      · exact hin (.inr u)
  · refine Fin.cases ?_ (fun r => ?_) r
    · exact ⟨.inr (lights h (.inl 0)), fun ℓ => by rw [nested, spread_light]; rfl⟩
    · let g := (chordEquiv (C := B)).symm r
      have hg (ℓ : Fin (loopCount B + 1) → Vec) :
          lineMomentum₂ B ![] ![] ![ℓ 0, -ℓ 0] (Fin.tail ℓ) g.1 = ℓ r.succ :=
        congrFun (chordValues_lineMomentum₂ rfl ![] ![] ![ℓ 0, -ℓ 0] (Fin.tail ℓ)) r
      rcases hgl : g.1 with f | u
      · refine ⟨.inl (electrons B (.inr f)), fun ℓ => ?_⟩
        rw [nested, spread_electron]
        exact (congrArg _ hgl.symm).trans (hg ℓ)
      · refine ⟨.inr (lights h (.inr u)), fun ℓ => ?_⟩
        rw [nested, spread_light]
        exact (congrArg _ hgl.symm).trans (hg ℓ)

end QED.FourLoop.DressedLoop.Nest

end
