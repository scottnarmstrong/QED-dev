/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Roster.CampaignOdd

/-!
# The shapes do not depend on the numbering of the vertices, and have no odd loop
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainPilot
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### Elements -/

theorem SameElement.refl (s : Fin N) : SameElement C s s := .inl rfl

theorem SameElement.symm {s t : Fin N} (h : SameElement C s t) : SameElement C t s := by
  rcases h with h | ⟨v, w, hv, hw, h⟩
  · exact .inl h.symm
  · exact .inr ⟨w, v, hw, hv, h.symm⟩

theorem SameElement.trans {s t u : Fin N} (h : SameElement C s t) (h' : SameElement C t u) :
    SameElement C s u := by
  rcases h with rfl | ⟨v, w, hv, hw, h⟩
  · exact h'
  · rcases h' with rfl | ⟨v', w', hv', hw', h'⟩
    · exact .inr ⟨v, w, hv, hw, h⟩
    · have e : w = v' := Subtype.ext (hw.trans hv'.symm)
      subst e
      exact .inr ⟨v, w', hv, hw', h.trans h'⟩

theorem OnOpenLine.same {s t : Fin N} (h : OnOpenLine C s) (h' : SameElement C s t) :
    OnOpenLine C t := by
  obtain ⟨v, hv, h⟩ := h
  rcases h' with rfl | ⟨v', w, hv', hw, h'⟩
  · exact ⟨v, hv, h⟩
  · have e : v = v' := Subtype.ext (hv.trans hv'.symm)
    subst e
    exact ⟨w, hw, h.trans h'⟩

theorem sameElement_fermion {v w : Wick.FermionVertex κ} :
    SameElement C v.1 w.1 ↔ C.1.1.SameCycle (.inr v) (.inr w) := by
  constructor
  · rintro (h | ⟨v', w', hv, hw, h⟩)
    · rw [Subtype.ext h]
    · rwa [Subtype.ext hv, Subtype.ext hw] at h
  · exact fun h => .inr ⟨v, w, rfl, rfl, h⟩

/-- The order of an element depends only on the element. -/
theorem IsVPElement.order_unique {k k' : ℕ} {x y x' y' : Wick.PhotonSlot κ}
    (h : IsVPElement C g k x y) (h' : IsVPElement C g k' x' y')
    (he : SameElement C x.1 x'.1) : k = k' := by
  classical
  have e : (Finset.univ.filter (SameElement C x.1)) =
      Finset.univ.filter (SameElement C x'.1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he.symm.trans, he.trans⟩
  have a := h.2.2.2.2
  have b := h'.2.2.2.2
  have c : ∑ t ∈ Finset.univ.filter (SameElement C x.1), vertexOrder g t =
      ∑ t ∈ Finset.univ.filter (SameElement C x'.1), vertexOrder g t := by rw [e]
  have := a.symm.trans ((by convert c) : _ = _) |>.trans b
  omega

/-! ### Relabelling -/

section Relabel

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem vertexOrder_relabel (g : Graded.Grading κ) (t : Fin N) :
    vertexOrder (gradMap π hκ g) (π t) = vertexOrder g t :=
  OpenCatalogue.cost_map π hκ g t

theorem onOpenLine_relabel (C : Contraction 1 1 κ) (t : Fin N) :
    OnOpenLine (relabelK π hκ C) (π t) ↔ OnOpenLine C t := by
  unfold OnOpenLine
  rw [← (fvMap π hκ).exists_congr_right]
  refine exists_congr fun v => and_congr ?_ ?_
  · exact π.injective.eq_iff
  · exact ChainProof.SetALink.sameCycle_relabelK π hκ C (.inl 0) (.inr v)

theorem sameElement_relabel (C : Contraction 1 1 κ) (s t : Fin N) :
    SameElement (relabelK π hκ C) (π s) (π t) ↔ SameElement C s t := by
  unfold SameElement
  rw [← (fvMap π hκ).exists_congr_right]
  refine or_congr π.injective.eq_iff (exists_congr fun v => ?_)
  rw [← (fvMap π hκ).exists_congr_right]
  refine exists_congr fun w => and_congr ?_ (and_congr ?_ ?_)
  · exact π.injective.eq_iff
  · exact π.injective.eq_iff
  · exact ChainProof.SetALink.sameCycle_relabelK π hκ C (.inr v) (.inr w)

theorem photon_relabel (C : Contraction 1 1 κ) (x y : Wick.PhotonSlot κ) :
    (relabelK π hκ C).1.2 (.inr (psMap π hκ x)) = .inr (psMap π hκ y) ↔
      C.1.2 (.inr x) = .inr y := by
  have h := relabelK_snd_apply π hκ C (.inr x)
  rw [extPK_inr] at h
  rw [h, ← extPK_inr]
  exact (extPK π hκ).injective.eq_iff

theorem isVPElement_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) (k : ℕ)
    (x y : Wick.PhotonSlot κ) :
    IsVPElement (relabelK π hκ C) (gradMap π hκ g) k (psMap π hκ x) (psMap π hκ y) ↔
      IsVPElement C g k x y := by
  classical
  refine and_congr (not_congr (onOpenLine_relabel π hκ C x.1))
    (and_congr (not_congr (psMap π hκ).injective.eq_iff)
      (and_congr (sameElement_relabel π hκ C x.1 y.1) (and_congr ?_ ?_)))
  · rw [← (psMap π hκ).forall_congr_right]
    refine forall_congr' fun z => ?_
    rw [← (psMap π hκ).exists_congr_right]
    simp only [psMap_fst, sameElement_relabel, (psMap π hκ).injective.eq_iff, photon_relabel,
      ne_eq]
  · refine Eq.congr ?_ rfl
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact if_congr (sameElement_relabel π hκ C x.1 t) (vertexOrder_relabel π hκ g t) rfl

theorem isSetIIa_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIIa (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIIa C g := by
  unfold IsSetIIa
  iterate 4
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

theorem isSetIIc_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIIc (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIIc C g := by
  unfold IsSetIIc
  iterate 6
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

theorem isSetIb_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIb (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIb C g := by
  unfold IsSetIb
  iterate 6
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

end Relabel

/-! ### Parity -/

/-- A set of photon fields that the photon pairing maps to itself has an even number of elements. -/
theorem even_of_paired (S : Finset (Wick.PhotonSlot κ))
    (h : ∀ z ∈ S, ∃ z' ∈ S, C.1.2 (.inr z) = .inr z') : Even S.card := by
  classical
  choose! p hp hc using h
  have e : ∑ _z ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun z _ => p z) (fun _ _ => by decide)
      (fun z hz _ e => (C.2 (.inr z)).2 ((hc z hz).trans (congrArg Sum.inr e)))
      (fun z hz => hp z hz)
      (fun z hz => Sum.inr_injective (by
        rw [← hc _ (hp z hz), ← hc z hz, (C.2 _).1]))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at e
  exact (ZMod.natCast_eq_zero_iff_even).mp e

/-- The number of photon fields of a vacuum-polarization element is even if `x` and `y` are
contracted outside it. -/
theorem IsVPElement.even {k : ℕ} {x y : Wick.PhotonSlot κ} (h : IsVPElement C g k x y)
    (hxo : ∀ z, C.1.2 (.inr x) = .inr z → ¬ SameElement C x.1 z.1)
    (hyo : ∀ z, C.1.2 (.inr y) = .inr z → ¬ SameElement C x.1 z.1)
    (v : Wick.FermionVertex κ) (hv : SameElement C x.1 v.1) : Mixed.count C v % 2 = 0 := by
  classical
  obtain ⟨-, hxy, hy, hz, -⟩ := h
  have hcard : Mixed.count C v =
      (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1).card := by
    have hs : (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1) =
        (Finset.univ.filter fun t : Fin N => SameElement C x.1 t).sigma fun _ => Finset.univ := by
      ext z
      simp
    rw [hs, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    unfold Mixed.count
    refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hv.trans (sameElement_fermion.mpr ht)
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hvt := hv.symm.trans ht
      have hn : κ t ≠ .photonCt := by
        rcases hvt with e | ⟨_, w, _, e, _⟩
        · exact e ▸ v.2
        · exact e ▸ w.2
      exact ⟨⟨t, hn⟩, sameElement_fermion.mp hvt, rfl⟩
    · exact fun _ _ => rfl
  rw [hcard]
  set S := Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1 with hS
  have mem (z) : z ∈ S ↔ SameElement C x.1 z.1 := by simp [hS]
  have hx : x ∈ S := (mem x).mpr (.refl _)
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, (mem y).mpr hy⟩
  have hpair : Even ((S.erase x).erase y).card := by
    apply even_of_paired (C := C)
    intro z h
    simp only [Finset.mem_erase, mem] at h
    obtain ⟨z', hc, hs⟩ := hz z h.2.2 h.2.1 h.1
    have back : C.1.2 (.inr z') = .inr z := by rw [← hc, (C.2 _).1]
    refine ⟨z', ?_, hc⟩
    simp only [Finset.mem_erase, mem]
    refine ⟨?_, ?_, hs⟩
    · rintro rfl
      exact hyo z back h.2.2
    · rintro rfl
      exact hxo z back h.2.2
  have a := Finset.card_erase_add_one hx
  have b := Finset.card_erase_add_one hy'
  obtain ⟨m, hm⟩ := hpair
  omega

theorem not_same_of_open {s t : Fin N} (hs : ¬ OnOpenLine C s) (ht : OnOpenLine C t) :
    ¬ SameElement C s t := fun h => hs (ht.same h.symm)

theorem onOpenLine_fermion {v : Wick.FermionVertex κ} (h : OnOpenLine C v.1) :
    ¬ Mixed.closed C v := by
  obtain ⟨w, hw, h⟩ := h
  rw [Subtype.ext hw] at h
  exact not_not_intro h

/-- An element whose two outer photon fields are contracted with fields outside it. -/
theorem even_of_ends {k : ℕ} {x y s t : Wick.PhotonSlot κ} (h : IsVPElement C g k x y)
    (hx : C.1.2 (.inr x) = .inr s) (hs : ¬ SameElement C x.1 s.1)
    (hy : C.1.2 (.inr y) = .inr t) (ht : ¬ SameElement C x.1 t.1)
    (v : Wick.FermionVertex κ) (hv : SameElement C x.1 v.1) : Mixed.count C v % 2 = 0 := by
  refine h.even (fun z hz => ?_) (fun z hz => ?_) v hv
  · rwa [← Sum.inr_injective (hx.symm.trans hz)]
  · rwa [← Sum.inr_injective (hy.symm.trans hz)]

theorem photon_symm {x y : Wick.PhotonSlot κ} (h : C.1.2 (.inr x) = .inr y) :
    C.1.2 (.inr y) = .inr x := by rw [← h, (C.2 _).1]

theorem IsSetIIa.not_odd (h : IsSetIIa C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩ := h
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  refine even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy
    (not_same_of_open he.1 ht) v ?_
  exact (hv v.1).resolve_left fun h => onOpenLine_fermion h hc

/-- The two chain groups in one statement. -/
theorem chain_not_odd {k k' : ℕ} {s x y x' y' t : Wick.PhotonSlot κ}
    (hs : OnOpenLine C s.1) (hx : C.1.2 (.inr s) = .inr x) (he : IsVPElement C g k x y)
    (hy : C.1.2 (.inr y) = .inr x') (hn : ¬ SameElement C x.1 x'.1)
    (he' : IsVPElement C g k' x' y') (hy' : C.1.2 (.inr y') = .inr t) (ht : OnOpenLine C t.1)
    (hv : ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v) :
    ¬ CyclePilot.HasOddCycle C := by
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  rcases (hv v.1).resolve_left fun h => onOpenLine_fermion h hc with h | h
  · exact even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy hn v h
  · exact even_of_ends he' (photon_symm hy) (fun h => hn (he.2.2.1.trans h.symm)) hy'
      (not_same_of_open he'.1 ht) v h

theorem IsSetIIc.not_odd (h : IsSetIIc C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩ := h
  exact chain_not_odd hs hx he hy hn he' hy' ht hv

theorem IsSetIb.not_odd (h : IsSetIb C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩ := h
  exact chain_not_odd hs hx he hy hn he' hy' ht hv

/-! ### The groups exclude each other -/

theorem IsVPElement.not_openLineOnly {k : ℕ} {x y : Wick.PhotonSlot κ}
    (h : IsVPElement C g k x y) : ¬ ThreeLoop.IsOpenLineOnly C := fun ho => h.1 (ho x.1)

theorem IsSetIIa.not_openLineOnly (h : IsSetIIa C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, hs, hx, he, -⟩ := h
  exact he.not_openLineOnly

theorem IsSetIIc.not_openLineOnly (h : IsSetIIc C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, x', y', t, hs, hx, he, -⟩ := h
  exact he.not_openLineOnly

theorem IsSetIb.not_openLineOnly (h : IsSetIb C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, x', y', t, hs, hx, he, -⟩ := h
  exact he.not_openLineOnly

/-- **II(a) and II(c) are disjoint**: one element is not two. -/
theorem not_isSetIIa_and_isSetIIc : ¬ (IsSetIIa C g ∧ IsSetIIc C g) := by
  rintro ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩, ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **II(a) and I(b) are disjoint**: one element is not two. -/
theorem not_isSetIIa_and_isSetIb : ¬ (IsSetIIa C g ∧ IsSetIb C g) := by
  rintro ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩, ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **II(c) and I(b) are disjoint**: the fourth-order element of I(b) would be a second-order
element of II(c). -/
theorem not_isSetIIc_and_isSetIb : ¬ (IsSetIIc C g ∧ IsSetIb C g) := by
  rintro ⟨⟨_, u, _, u', _, _, -, -, hu, -, -, hu', -, -, h⟩,
    ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  rcases (h x'.1).resolve_left he'.1 with h | h
  · exact absurd (hu.order_unique he' h) (by decide)
  · exact absurd (hu'.order_unique he' h) (by decide)

end QED.FourLoop

end
