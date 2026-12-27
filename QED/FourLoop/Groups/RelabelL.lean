/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShapesL
public import QED.FourLoop.Groups.DecideB

/-!
# The light-by-light shapes: renumbering, orders, parity, and disjointness

The shapes of the groups IV(a) to IV(d) do not depend on the numbering of the vertices. At total
graded order nine the orders of their parts are fixed, so no loop has an odd number of photons. The
shapes exclude each other and the shapes of the groups I(a), I(b), II(a), II(b), II(c) and V.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainPilot
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### Renumbering -/

theorem elementOrder_eq (C : Contraction 1 1 κ) (g : Graded.Grading κ) (s : Fin N) :
    elementOrder C g s = ∑ t ∈ Finset.univ.filter (SameElement C s), vertexOrder g t := by
  unfold elementOrder
  congr!

section Relabel

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem probe_relabel (C : Contraction 1 1 κ) (r : Wick.PhotonSlot κ) :
    (relabelK π hκ C).1.2 (.inl 0) = .inr (psMap π hκ r) ↔ C.1.2 (.inl 0) = .inr r := by
  have h := relabelK_snd_apply π hκ C (.inl 0)
  rw [extPK_inl] at h
  rw [h, ← extPK_inr]
  exact (extPK π hκ).injective.eq_iff

theorem elementOrder_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) (s : Fin N) :
    elementOrder (relabelK π hκ C) (gradMap π hκ g) (π s) = elementOrder C g s := by
  rw [elementOrder_eq, elementOrder_eq, Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact if_congr (sameElement_relabel π hκ C s t) (vertexOrder_relabel π hκ g t) rfl

theorem isSetIVa_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIVa (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIVa C g := by
  unfold IsSetIVa
  iterate 9
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel, probe_relabel,
    isVPElement_relabel, ne_eq, (psMap π hκ).injective.eq_iff]

theorem isLightByLightVertex_relabel (k : ℕ) (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsLightByLightVertex k (relabelK π hκ C) (gradMap π hκ g) ↔ IsLightByLightVertex k C g := by
  unfold IsLightByLightVertex
  iterate 7
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel, probe_relabel,
    elementOrder_relabel, ne_eq, (psMap π hκ).injective.eq_iff]

theorem isSetIVb_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIVb (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIVb C g :=
  isLightByLightVertex_relabel π hκ 6 C g

theorem isSetIVc_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIVc (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIVc C g :=
  isLightByLightVertex_relabel π hκ 4 C g

theorem isSetIVd_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIVd (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIVd C g := by
  unfold IsSetIVd
  iterate 9
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel, probe_relabel,
    elementOrder_relabel, ne_eq, (psMap π hκ).injective.eq_iff]

end Relabel

/-! ### Orders -/

/-- A set of vertices without `photonCt`, with at least as many photon fields as its order in `e`:
it has only `gauge` vertices, and the given fields are all its photon fields. -/
theorem tight {S : Finset (Fin N)} {T : Finset (Wick.PhotonSlot κ)}
    (hS : ∀ v ∈ S, κ v ≠ .photonCt) (hT : ∀ z ∈ T, z.1 ∈ S) :
    T.card ≤ ∑ v ∈ S, vertexOrder g v ∧
      (∑ v ∈ S, vertexOrder g v ≤ T.card →
        (∀ v ∈ S, κ v = .gauge) ∧ ∀ z : Wick.PhotonSlot κ, z.1 ∈ S → z ∈ T) := by
  classical
  have hk : ∀ k : Wick.VertexKind, k ≠ .photonCt → k.photonSlots ≤ k.order ∧
      (k.order ≤ k.photonSlots → k = .gauge) := by decide
  have ho : ∀ v, (κ v).order ≤ vertexOrder g v := fun v => Nat.le_add_right _ _
  have hle : ∀ v ∈ S, (κ v).photonSlots ≤ vertexOrder g v := fun v hv =>
    (hk _ (hS v hv)).1.trans (ho v)
  have hsub : T ⊆ S.sigma fun _ => Finset.univ := fun z hz =>
    Finset.mem_sigma.mpr ⟨hT z hz, Finset.mem_univ _⟩
  have hc : (S.sigma fun v => (Finset.univ : Finset (Fin (κ v).photonSlots))).card =
      ∑ v ∈ S, (κ v).photonSlots := by simp [Finset.card_sigma]
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.sum_le_sum hle
  refine ⟨by omega, fun h => ⟨fun v hv => ?_, fun z hz => ?_⟩⟩
  · have e := (Finset.sum_eq_sum_iff_of_le hle).mp (by omega) v hv
    exact (hk _ (hS v hv)).2 ((ho v).trans e.ge)
  · rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
    exact Finset.mem_sigma.mpr ⟨hz, Finset.mem_univ _⟩

theorem sum_vertexOrder (g : Graded.Grading κ) :
    ∑ v, vertexOrder g v = Graded.gradedOrder κ g := OpenCatalogue.sum_cost g

theorem OnOpenLine.fermion {v : Fin N} (h : OnOpenLine C v) : κ v ≠ .photonCt := by
  obtain ⟨w, rfl, -⟩ := h
  exact w.2

/-- An element with two different vertices has no `photonCt`. -/
theorem SameElement.fermion {s t v : Fin N} (hst : SameElement C s t) (hn : t ≠ s)
    (h : SameElement C s v) : κ v ≠ .photonCt := by
  obtain ⟨a, _, ha, -, -⟩ := hst.resolve_left hn
  rcases h with rfl | ⟨_, w, -, hw, -⟩
  · exact ha ▸ a.2
  · exact hw ▸ w.2

/-- The number of photon fields of a closed loop. -/
theorem count_eq_card {r : Fin N} (v : Wick.FermionVertex κ) (hv : SameElement C r v.1) :
    Mixed.count C v =
      (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C r z.1).card := by
  classical
  have hs : (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C r z.1) =
      (Finset.univ.filter fun t : Fin N => SameElement C r t).sigma fun _ => Finset.univ := by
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

theorem partner_ne {a b x y : Wick.PhotonSlot κ} (h : C.1.2 (.inr a) = .inr x)
    (h' : C.1.2 (.inr b) = .inr y) (n : a ≠ b) : x ≠ y := fun e =>
  n (Sum.inr_injective (C.1.2.injective (h.trans ((congrArg Sum.inr e).trans h'.symm))))

theorem partner_ne_probe {a r x : Wick.PhotonSlot κ} (h : C.1.2 (.inr a) = .inr x)
    (h' : C.1.2 (.inl 0) = .inr r) : r ≠ x := fun e =>
  nomatch C.1.2.injective (h'.trans ((congrArg Sum.inr e).trans h.symm))

theorem card_three {α : Type*} [DecidableEq α] {a b c : α} (h₁ : b ≠ a) (h₂ : c ≠ a)
    (h₃ : c ≠ b) : ({a, b, c} : Finset α).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, h₁.symm, h₂.symm, h₃.symm, rfl⟩

theorem card_four {α : Type*} [DecidableEq α] {a b c d : α} (h₁ : b ≠ a) (h₂ : c ≠ a)
    (h₃ : c ≠ b) (h₄ : a ≠ d) (h₅ : b ≠ d) (h₆ : c ≠ d) :
    ({d, a, b, c} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h₄.symm, h₅.symm, h₆.symm]), card_three h₁ h₂ h₃]

/-- The open line of a graph with three different fields on it has at least order `e³`. If it has
order `e³`, its vertices are `gauge` and it has no other photon field. -/
theorem open_three {s₁ s₂ s₃ : Wick.PhotonSlot κ} (o₁ : OnOpenLine C s₁.1)
    (o₂ : OnOpenLine C s₂.1) (o₃ : OnOpenLine C s₃.1) (h₁ : s₂ ≠ s₁) (h₂ : s₃ ≠ s₁)
    (h₃ : s₃ ≠ s₂) :
    3 ≤ ∑ v ∈ Finset.univ.filter (OnOpenLine C), vertexOrder g v ∧
      (∑ v ∈ Finset.univ.filter (OnOpenLine C), vertexOrder g v ≤ 3 →
        (∀ v, OnOpenLine C v → κ v = .gauge) ∧
          ∀ z : Wick.PhotonSlot κ, OnOpenLine C z.1 → z = s₁ ∨ z = s₂ ∨ z = s₃) := by
  classical
  have h := tight (g := g) (S := Finset.univ.filter (OnOpenLine C)) (T := {s₁, s₂, s₃})
    (fun v hv => (Finset.mem_filter.mp hv).2.fermion) (by simp [o₁, o₂, o₃])
  rw [card_three h₁ h₂ h₃] at h
  simpa using h

/-- A loop with four different photon fields has at least order `e⁴`. If it has order `e⁴`, its
vertices are `gauge` and it has no other photon field. -/
theorem loop_four {r t₁ t₂ t₃ : Wick.PhotonSlot κ} (o₁ : SameElement C r.1 t₁.1)
    (o₂ : SameElement C r.1 t₂.1) (o₃ : SameElement C r.1 t₃.1) (h₁ : t₂ ≠ t₁) (h₂ : t₃ ≠ t₁)
    (h₃ : t₃ ≠ t₂) (h₄ : t₁ ≠ r) (h₅ : t₂ ≠ r) (h₆ : t₃ ≠ r) :
    (∀ v, SameElement C r.1 v → κ v ≠ .photonCt) ∧ 4 ≤ elementOrder C g r.1 ∧
      (elementOrder C g r.1 ≤ 4 → (∀ v, SameElement C r.1 v → κ v = .gauge) ∧
        ∀ z : Wick.PhotonSlot κ, SameElement C r.1 z.1 → z = r ∨ z = t₁ ∨ z = t₂ ∨ z = t₃) := by
  classical
  have hk : ∀ v, SameElement C r.1 v → κ v ≠ .photonCt := by
    by_cases e₁ : t₁.1 = r.1
    · by_cases e₂ : t₂.1 = r.1
      · -- three fields of one vertex
        have a : (κ r.1).photonSlots ≤ 2 := by cases κ r.1 <;> decide
        have hc := Finset.card_le_card (s := ({t₁, t₂, r} : Finset (Wick.PhotonSlot κ)))
          (t := ({r.1} : Finset (Fin N)).sigma fun _ => Finset.univ) (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [e₁, e₂])
        rw [card_three h₁ h₄.symm h₅.symm, Finset.card_sigma] at hc
        simp at hc
        omega
      · exact fun v hv => o₂.fermion e₂ hv
    · exact fun v hv => o₁.fermion e₁ hv
  have h := tight (g := g) (S := Finset.univ.filter (SameElement C r.1)) (T := {r, t₁, t₂, t₃})
    (fun v hv => hk v (Finset.mem_filter.mp hv).2)
    (by simp [o₁, o₂, o₃, SameElement.refl])
  rw [card_four h₁ h₂ h₃ h₄ h₅ h₆, ← elementOrder_eq] at h
  exact ⟨hk, by simpa using h⟩

/-- The orders of a graph that consists of the open line and the loop of `r`. -/
theorem order_two {r : Fin N} (hr : ¬ OnOpenLine C r)
    (h : ∀ v, OnOpenLine C v ∨ SameElement C r v) :
    ∑ v ∈ Finset.univ.filter (OnOpenLine C), vertexOrder g v + elementOrder C g r =
      Graded.gradedOrder κ g := by
  classical
  rw [elementOrder_eq, ← sum_vertexOrder, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simpa using h v
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact not_same_of_open hr hv hv'

/-- The orders of a graph that consists of the open line, the loop of `r` and the element of `x`. -/
theorem order_three {r x : Fin N} (hr : ¬ OnOpenLine C r) (hx : ¬ OnOpenLine C x)
    (hrx : ¬ SameElement C r x) (h : ∀ v, OnOpenLine C v ∨ SameElement C r v ∨ SameElement C x v) :
    ∑ v ∈ Finset.univ.filter (OnOpenLine C), vertexOrder g v + elementOrder C g r +
      elementOrder C g x = Graded.gradedOrder κ g := by
  classical
  rw [elementOrder_eq, elementOrder_eq, ← sum_vertexOrder, ← Finset.sum_union, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simpa [or_assoc] using h v
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv hv'
    rcases hv with hv | hv
    · exact not_same_of_open hx hv hv'
    · exact hrx (hv.trans hv'.symm)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact not_same_of_open hr hv hv'

/-- The order of a vacuum-polarization element. -/
theorem IsVPElement.elementOrder {k : ℕ} {x y : Wick.PhotonSlot κ} (h : IsVPElement C g k x y) :
    elementOrder C g x.1 = 2 * k := h.2.2.2.2

/-! ### Parity -/

/-- A loop whose photon fields, except four, are contracted with each other has an even number of
photon fields. -/
theorem even_of_four {r t₁ t₂ t₃ : Wick.PhotonSlot κ} (o₁ : SameElement C r.1 t₁.1)
    (o₂ : SameElement C r.1 t₂.1) (o₃ : SameElement C r.1 t₃.1) (h₁ : t₂ ≠ t₁) (h₂ : t₃ ≠ t₁)
    (h₃ : t₃ ≠ t₂) (h₄ : t₁ ≠ r) (h₅ : t₂ ≠ r) (h₆ : t₃ ≠ r)
    (hr : C.1.2 (.inl 0) = .inr r)
    (p₁ : ∀ z, C.1.2 (.inr t₁) = .inr z → ¬ SameElement C r.1 z.1)
    (p₂ : ∀ z, C.1.2 (.inr t₂) = .inr z → ¬ SameElement C r.1 z.1)
    (p₃ : ∀ z, C.1.2 (.inr t₃) = .inr z → ¬ SameElement C r.1 z.1)
    (h : ∀ z : Wick.PhotonSlot κ, SameElement C r.1 z.1 → z ≠ r → z ≠ t₁ → z ≠ t₂ → z ≠ t₃ →
      ∃ z' : Wick.PhotonSlot κ, C.1.2 (.inr z) = .inr z' ∧ SameElement C r.1 z'.1)
    (v : Wick.FermionVertex κ) (hv : SameElement C r.1 v.1) : Mixed.count C v % 2 = 0 := by
  classical
  rw [count_eq_card v hv]
  set S := Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C r.1 z.1 with hS
  have mem (z) : z ∈ S ↔ SameElement C r.1 z.1 := by simp [hS]
  have hsub : ({r, t₁, t₂, t₃} : Finset (Wick.PhotonSlot κ)) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [(mem _).mpr (.refl _), (mem _).mpr o₁, (mem _).mpr o₂, (mem _).mpr o₃]
  have hpair : Even (S \ {r, t₁, t₂, t₃}).card := by
    apply even_of_paired (C := C)
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem, not_or] at hz
    obtain ⟨hz, n₀, n₁, n₂, n₃⟩ := hz
    obtain ⟨z', hc, hs⟩ := h z hz n₀ n₁ n₂ n₃
    have back := photon_symm hc
    refine ⟨z', ?_, hc⟩
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem, not_or]
    refine ⟨hs, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      rw [← hr, (C.2 _).1] at back
      exact nomatch back
    · rintro rfl
      exact p₁ z back hz
    · rintro rfl
      exact p₂ z back hz
    · rintro rfl
      exact p₃ z back hz
  have a := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_four h₁ h₂ h₃ h₄ h₅ h₆] at a
  obtain ⟨m, hm⟩ := hpair
  omega

/-- **The parts of a graph of IV(a) at order nine**: the open line and the loop have only `gauge`
vertices, and the only photon fields on them are those of the definition. -/
theorem IsSetIVa.orders (h : IsSetIVa C g) (hg : Graded.gradedOrder κ g = 9) :
    ∃ r s x y t s₁ t₁ s₂ t₂ : Wick.PhotonSlot κ,
      C.1.2 (.inl 0) = .inr r ∧ C.1.2 (.inr s) = .inr x ∧ IsVPElement C g 1 x y ∧
      C.1.2 (.inr y) = .inr t ∧ C.1.2 (.inr s₁) = .inr t₁ ∧ C.1.2 (.inr s₂) = .inr t₂ ∧
      (s₁ ≠ s ∧ s₂ ≠ s ∧ s₂ ≠ s₁) ∧ (t₁ ≠ t ∧ t₂ ≠ t ∧ t₂ ≠ t₁ ∧ t ≠ r ∧ t₁ ≠ r ∧ t₂ ≠ r) ∧
      ¬ OnOpenLine C r.1 ∧ ¬ SameElement C r.1 x.1 ∧
      (∀ v, OnOpenLine C v → κ v = .gauge) ∧ (∀ v, SameElement C r.1 v → κ v = .gauge) ∧
      (∀ z : Wick.PhotonSlot κ, OnOpenLine C z.1 ↔ z = s ∨ z = s₁ ∨ z = s₂) ∧
      (∀ z : Wick.PhotonSlot κ, SameElement C r.1 z.1 ↔ z = r ∨ z = t ∨ z = t₁ ∨ z = t₂) ∧
      ∀ v : Fin N, OnOpenLine C v ∨ SameElement C r.1 v ∨ SameElement C x.1 v := by
  obtain ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, or, hs, hx, hn, he, hy, ht, n₁, hs₁, hx₁, ht₁, n₂,
    n₃, hs₂, hx₂, ht₂, hv⟩ := h
  have hyo : ¬ OnOpenLine C y.1 := fun h => he.1 (h.same he.2.2.1.symm)
  have y₁ : s₁ ≠ y := by rintro rfl; exact hyo hs₁
  have y₂ : s₂ ≠ y := by rintro rfl; exact hyo hs₂
  have m₁ := partner_ne hx₁ hy y₁
  have m₂ := partner_ne hx₂ hy y₂
  have m₃ := partner_ne hx₂ hx₁ n₃
  have m₄ := (partner_ne_probe hy hr).symm
  have m₅ := (partner_ne_probe hx₁ hr).symm
  have m₆ := (partner_ne_probe hx₂ hr).symm
  have ho := open_three (g := g) hs hs₁ hs₂ n₁ n₂ n₃
  have hl := loop_four (g := g) ht ht₁ ht₂ m₁ m₂ m₃ m₄ m₅ m₆
  have hsum := order_three (g := g) or he.1 hn hv
  rw [he.elementOrder, hg] at hsum
  obtain ⟨o₁, o₂⟩ := ho.2 (by have := hl.2.1; omega)
  obtain ⟨l₁, l₂⟩ := hl.2.2 (by have := ho.1; omega)
  refine ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, hx, he, hy, hx₁, hx₂, ⟨n₁, n₂, n₃⟩,
    ⟨m₁, m₂, m₃, m₄, m₅, m₆⟩, or, hn, o₁, l₁, fun z => ⟨o₂ z, ?_⟩, fun z => ⟨l₂ z, ?_⟩, hv⟩
  · rintro (rfl | rfl | rfl) <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl _
    all_goals assumption

/-- A partner on the open line is not on the loop of `r`. -/
theorem outside_of_open {r s t : Wick.PhotonSlot κ} (hr : ¬ OnOpenLine C r.1)
    (hs : OnOpenLine C s.1) (h : C.1.2 (.inr s) = .inr t) :
    ∀ z, C.1.2 (.inr t) = .inr z → ¬ SameElement C r.1 z.1 := by
  intro z hz
  rw [← Sum.inr_injective ((photon_symm h).symm.trans hz)]
  exact not_same_of_open hr hs

theorem IsSetIVa.not_odd (h : IsSetIVa C g) (hg : Graded.gradedOrder κ g = 9) :
    ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, hx, he, hy, hx₁, hx₂, -, ⟨m₁, m₂, m₃, m₄, m₅, m₆⟩,
    or, hn, -, -, o, l, hv⟩ := h.orders hg
  have ht : SameElement C r.1 t.1 := (l t).mpr (by simp)
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  rcases (hv v.1).resolve_left fun h => onOpenLine_fermion h hc with h | h
  · refine even_of_four ht ((l t₁).mpr (by simp)) ((l t₂).mpr (by simp)) m₁ m₂ m₃ m₄ m₅ m₆ hr ?_
      (outside_of_open or ((o s₁).mpr (by simp)) hx₁)
      (outside_of_open or ((o s₂).mpr (by simp)) hx₂) ?_ v h
    · intro z hz
      rw [← Sum.inr_injective ((photon_symm hy).symm.trans hz)]
      exact fun h => hn (h.trans he.2.2.1.symm)
    · intro z hz n₀ n₁ n₂ n₃
      rcases (l z).mp hz with h | h | h | h
      exacts [(n₀ h).elim, (n₁ h).elim, (n₂ h).elim, (n₃ h).elim]
  · exact even_of_ends he (photon_symm hx) (not_same_of_open he.1 ((o s).mpr (by simp))) hy
      (fun h => hn (ht.trans h.symm)) v h

/-- A light-by-light vertex with a loop of order `e⁴`, or with an open line of order `e³`, has no
loop with an odd number of photon fields. -/
theorem IsLightByLightVertex.not_odd {k : ℕ} (h : IsLightByLightVertex k C g)
    (hk : k = 4 ∨ Graded.gradedOrder κ g = 3 + k) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, hr, or, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃, l₃, hl,
    hv⟩ := h
  have m₁ := partner_ne h₂ h₁ n₁
  have m₂ := partner_ne h₃ h₁ n₂
  have m₃ := partner_ne h₃ h₂ n₃
  have m₄ := (partner_ne_probe h₁ hr).symm
  have m₅ := (partner_ne_probe h₂ hr).symm
  have m₆ := (partner_ne_probe h₃ hr).symm
  have hsum := order_two (g := g) or hv
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  refine even_of_four l₁ l₂ l₃ m₁ m₂ m₃ m₄ m₅ m₆ hr (outside_of_open or o₁ h₁)
    (outside_of_open or o₂ h₂) (outside_of_open or o₃ h₃) ?_ v
    ((hv v.1).resolve_left fun h => onOpenLine_fermion h hc)
  intro z hz e₀ e₁ e₂ e₃
  rcases hk with rfl | hk
  · rcases ((loop_four (g := g) l₁ l₂ l₃ m₁ m₂ m₃ m₄ m₅ m₆).2.2 hl.le).2 z hz with h | h | h | h
    exacts [(e₀ h).elim, (e₁ h).elim, (e₂ h).elim, (e₃ h).elim]
  · have hop := ((open_three (g := g) o₁ o₂ o₃ n₁ n₂ n₃).2 (by omega)).2
    cases hz' : C.1.2 (.inr z) with
    | inl i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have := congrArg C.1.2 hz'
      rw [(C.2 _).1, hr] at this
      exact (e₀ (Sum.inr_injective this)).elim
    | inr z' =>
      refine ⟨z', rfl, (hv z'.1).resolve_left fun ho => ?_⟩
      have back := photon_symm hz'
      rcases hop z' ho with rfl | rfl | rfl
      · exact e₁ (Sum.inr_injective (back.symm.trans h₁))
      · exact e₂ (Sum.inr_injective (back.symm.trans h₂))
      · exact e₃ (Sum.inr_injective (back.symm.trans h₃))

theorem IsSetIVb.not_odd (h : IsSetIVb C g) (hg : Graded.gradedOrder κ g = 9) :
    ¬ CyclePilot.HasOddCycle C := IsLightByLightVertex.not_odd h (.inr hg)

theorem IsSetIVc.not_odd (h : IsSetIVc C g) : ¬ CyclePilot.HasOddCycle C :=
  IsLightByLightVertex.not_odd h (.inl rfl)

theorem IsSetIVd.not_odd (h : IsSetIVd C g) : ¬ CyclePilot.HasOddCycle C := by
  classical
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, s₄, t₄, -, -, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃, l₃,
    n₄, n₅, n₆, o₄, h₄, l₄, hl, hv⟩ := h
  have m₂ := partner_ne h₂ h₁ n₁
  have m₃ := partner_ne h₃ h₁ n₂
  have m₄ := partner_ne h₄ h₁ n₄
  have m₅ := partner_ne h₃ h₂ n₃
  have m₆ := partner_ne h₄ h₂ n₅
  have m₇ := partner_ne h₄ h₃ n₆
  have hz := ((loop_four (g := g) l₂ l₃ l₄ m₅ m₆ m₇ m₂ m₃ m₄).2.2 hl.le).2
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  rw [count_eq_card v ((hv v.1).resolve_left fun h => onOpenLine_fermion h hc)]
  have e : (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C t₁.1 z.1) =
      {t₁, t₂, t₃, t₄} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hz z, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact .refl _
    all_goals assumption
  rw [e, card_four m₅ m₆ m₇ m₂ m₃ m₄]

/-! ### Disjointness -/

/-- The external photon ends on the open line. -/
def ProbeOnOpenLine (C : Contraction 1 1 κ) : Prop :=
  ∀ r : Wick.PhotonSlot κ, C.1.2 (.inl 0) = .inr r → OnOpenLine C r.1

/-- The external photon does not end on a vacuum-polarization element whose two outer fields are
contracted with internal photon fields. -/
theorem IsVPElement.not_probe {k : ℕ} {x y s t r : Wick.PhotonSlot κ} (h : IsVPElement C g k x y)
    (hx : C.1.2 (.inr s) = .inr x) (hy : C.1.2 (.inr y) = .inr t)
    (hr : C.1.2 (.inl 0) = .inr r) : ¬ SameElement C x.1 r.1 := by
  intro hs
  have hr' : C.1.2 (.inr r) = .inl 0 := by rw [← hr, (C.2 _).1]
  have no {z : Wick.PhotonSlot κ} (hz : C.1.2 (.inr r) = .inr z) : False :=
    Sum.inl_ne_inr (hr'.symm.trans hz)
  by_cases e : r = x
  · exact no (e ▸ photon_symm hx)
  by_cases e' : r = y
  · exact no (e' ▸ hy)
  obtain ⟨z, hz, -⟩ := h.2.2.2.1 r hs e e'
  exact no hz

theorem IsSetIIa.probe (h : IsSetIIa C g) : ProbeOnOpenLine C := by
  obtain ⟨s, x, y, t, -, hx, he, hy, -, hv⟩ := h
  exact fun r hr => (hv r.1).resolve_right (he.not_probe hx hy hr)

theorem IsLevelOneVPInsertion.probe (h : IsLevelOneVPInsertion C g) : ProbeOnOpenLine C := by
  obtain ⟨⟨s, x, y, t, -, hx, he, hy, -, hv⟩, -⟩ := h
  exact fun r hr => (hv r.1).resolve_right (he.not_probe hx hy hr)

theorem IsSetIIb.probe (h : IsSetIIb C g) : ProbeOnOpenLine C := by
  obtain ⟨s, x, y, t, s', x', y', t', -, hx, he, hy, -, -, hx', -, he', hy', -, hv⟩ := h
  exact fun r hr => (hv r.1).resolve_right
    (not_or.mpr ⟨he.not_probe hx hy hr, he'.not_probe hx' hy' hr⟩)

theorem IsSetIIc.probe (h : IsSetIIc C g) : ProbeOnOpenLine C := by
  obtain ⟨s, x, y, x', y', t, -, hx, he, hy, -, he', hy', -, hv⟩ := h
  exact fun r hr => (hv r.1).resolve_right
    (not_or.mpr ⟨he.not_probe hx hy hr, he'.not_probe hy hy' hr⟩)

theorem IsSetIb.probe (h : IsSetIb C g) : ProbeOnOpenLine C := by
  obtain ⟨s, x, y, x', y', t, -, hx, he, hy, -, he', hy', -, hv⟩ := h
  exact fun r hr => (hv r.1).resolve_right
    (not_or.mpr ⟨he.not_probe hx hy hr, he'.not_probe hy hy' hr⟩)

theorem probe_of_isVPChain {n : ℕ} (h : VPChain.IsVPChain n C) : ProbeOnOpenLine C := by
  obtain ⟨a, b, c, sb, src, dst, -, -, -, h₀, h₁, -, -, hb, hs, -⟩ := h
  intro r hr
  obtain rfl := Sum.inr_injective (hs.symm.trans hr)
  refine ⟨b, hb.symm, ?_⟩
  rw [← h₁, ← h₀]
  exact (Equiv.Perm.SameCycle.refl _ _).apply_right.apply_right

theorem probe_of_openLineOnly (h : ThreeLoop.IsOpenLineOnly C) : ProbeOnOpenLine C :=
  fun r _ => h r.1

theorem IsSetIVd.probe (h : IsSetIVd C g) : ProbeOnOpenLine C := by
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, s₄, t₄, hr, ho, -⟩ := h
  exact fun r' hr' => Sum.inr_injective (hr.symm.trans hr') ▸ ho

theorem IsSetIVa.not_probe (h : IsSetIVa C g) : ¬ ProbeOnOpenLine C := by
  obtain ⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, or, -⟩ := h
  exact fun h => or (h r hr)

theorem IsLightByLightVertex.not_probe {k : ℕ} (h : IsLightByLightVertex k C g) :
    ¬ ProbeOnOpenLine C := by
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, hr, or, -⟩ := h
  exact fun h => or (h r hr)

/-- The order of the loop of the external photon is determined by the graph. -/
theorem IsLightByLightVertex.order_unique {k k' : ℕ} (h : IsLightByLightVertex k C g)
    (h' : IsLightByLightVertex k' C g) : k = k' := by
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h
  obtain ⟨r', s₁', t₁', s₂', t₂', s₃', t₃', hr', -, -, -, -, -, -, -, -, -, -, -, -, -, hl', -⟩ :=
    h'
  obtain rfl := Sum.inr_injective (hr.symm.trans hr')
  exact hl.symm.trans hl'

/-- **IV(b) and IV(c) are disjoint**: the loops have different orders. -/
theorem not_isSetIVb_and_isSetIVc : ¬ (IsSetIVb C g ∧ IsSetIVc C g) := fun h =>
  absurd (IsLightByLightVertex.order_unique h.1 h.2) (by decide)

/-- **IV(a) is disjoint from IV(b) and IV(c)**: the vacuum-polarization element is not on the open
line or on the loop of the external photon. -/
theorem not_isSetIVa_and_isLightByLightVertex {k : ℕ} :
    ¬ (IsSetIVa C g ∧ IsLightByLightVertex k C g) := by
  rintro ⟨⟨r, s, x, y, t, s₁, t₁, s₂, t₂, hr, or, hs, hx, hn, he, -⟩,
    ⟨r', s₁', t₁', s₂', t₂', s₃', t₃', hr', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩⟩
  obtain rfl := Sum.inr_injective (hr.symm.trans hr')
  exact (hv x.1).elim he.1 hn

/-- **IV(d) is disjoint from IV(a), IV(b) and IV(c)**: the external photon is on the open line. -/
theorem IsSetIVd.not_other (h : IsSetIVd C g) :
    ¬ IsSetIVa C g ∧ ¬ IsSetIVb C g ∧ ¬ IsSetIVc C g :=
  ⟨fun h' => h'.not_probe h.probe, fun h' => IsLightByLightVertex.not_probe h' h.probe,
    fun h' => IsLightByLightVertex.not_probe h' h.probe⟩

/-- A graph whose external photon ends on a closed loop is in none of the groups I(a), I(b), II(a),
II(b), II(c), V, and is no level-`1` insertion of the group III. -/
theorem not_other_of_not_probe (h : ¬ ProbeOnOpenLine C) :
    ¬ VPChain.IsVPChain 3 C ∧ ¬ IsSetIb C g ∧ ¬ IsSetIIa C g ∧ ¬ IsSetIIb C g ∧ ¬ IsSetIIc C g ∧
      ¬ IsLevelOneVPInsertion C g ∧ ¬ ThreeLoop.IsOpenLineOnly C :=
  ⟨fun h' => h (probe_of_isVPChain h'), fun h' => h h'.probe, fun h' => h h'.probe,
    fun h' => h h'.probe, fun h' => h h'.probe, fun h' => h h'.probe,
    fun h' => h (probe_of_openLineOnly h')⟩

/-- **The groups IV(a), IV(b), IV(c) are disjoint from I(a), I(b), II(a), II(b), II(c) and V.** -/
theorem IsSetIVa.not_other (h : IsSetIVa C g) :
    ¬ VPChain.IsVPChain 3 C ∧ ¬ IsSetIb C g ∧ ¬ IsSetIIa C g ∧ ¬ IsSetIIb C g ∧ ¬ IsSetIIc C g ∧
      ¬ IsLevelOneVPInsertion C g ∧ ¬ ThreeLoop.IsOpenLineOnly C :=
  not_other_of_not_probe h.not_probe

/-- A vacuum-polarization element has at most two photon fields contracted with the open line. -/
theorem IsVPElement.two_ends {k : ℕ} {x y s₁ t₁ s₂ t₂ s₃ t₃ : Wick.PhotonSlot κ}
    (h : IsVPElement C g k x y) (o₁ : OnOpenLine C s₁.1) (h₁ : C.1.2 (.inr s₁) = .inr t₁)
    (o₂ : OnOpenLine C s₂.1) (h₂ : C.1.2 (.inr s₂) = .inr t₂)
    (o₃ : OnOpenLine C s₃.1) (h₃ : C.1.2 (.inr s₃) = .inr t₃)
    (n₁ : s₂ ≠ s₁) (n₂ : s₃ ≠ s₁) (n₃ : s₃ ≠ s₂) (l₂ : SameElement C t₁.1 t₂.1)
    (l₃ : SameElement C t₁.1 t₃.1) : ¬ SameElement C x.1 t₁.1 := by
  intro l
  have key {s t : Wick.PhotonSlot κ} (o : OnOpenLine C s.1) (h' : C.1.2 (.inr s) = .inr t)
      (l : SameElement C x.1 t.1) : t = x ∨ t = y := by
    by_contra! e
    obtain ⟨z, hz, hz'⟩ := h.2.2.2.1 t l e.1 e.2
    rw [← Sum.inr_injective ((photon_symm h').symm.trans hz)] at hz'
    exact not_same_of_open h.1 o hz'
  have m₁ := partner_ne h₂ h₁ n₁
  have m₂ := partner_ne h₃ h₁ n₂
  have m₃ := partner_ne h₃ h₂ n₃
  rcases key o₁ h₁ l with rfl | rfl <;> rcases key o₂ h₂ (l.trans l₂) with rfl | rfl <;>
    rcases key o₃ h₃ (l.trans l₃) with rfl | rfl <;> simp_all

/-- **IV(d) is disjoint from I(b), II(a), II(b), II(c), V and the level-`1` insertions of III**: its
loop has four photons to the open line. -/
theorem IsSetIVd.not_element (h : IsSetIVd C g) :
    ¬ IsSetIb C g ∧ ¬ IsSetIIa C g ∧ ¬ IsSetIIb C g ∧ ¬ IsSetIIc C g ∧
      ¬ IsLevelOneVPInsertion C g ∧ ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨r, s₁, t₁, s₂, t₂, s₃, t₃, s₄, t₄, -, -, o₁, h₁, l₁, n₁, o₂, h₂, l₂, n₂, n₃, o₃, h₃, l₃,
    -⟩ := h
  have key {k : ℕ} {x y : Wick.PhotonSlot κ} (he : IsVPElement C g k x y) :
      ¬ SameElement C x.1 t₁.1 := he.two_ends o₁ h₁ o₂ h₂ o₃ h₃ n₁ n₂ n₃ l₂ l₃
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => l₁ (h t₁.1)⟩
  · rintro ⟨_, x, _, x', _, _, -, -, he, -, -, he', -, -, hv⟩
    exact (hv t₁.1).elim l₁ fun h => h.elim (key he) (key he')
  · rintro ⟨_, x, _, _, -, -, he, -, -, hv⟩
    exact (hv t₁.1).elim l₁ (key he)
  · rintro ⟨_, x, _, _, _, x', _, _, -, -, he, -, -, -, -, -, he', -, -, hv⟩
    exact (hv t₁.1).elim l₁ fun h => h.elim (key he) (key he')
  · rintro ⟨_, x, _, x', _, _, -, -, he, -, -, he', -, -, hv⟩
    exact (hv t₁.1).elim l₁ fun h => h.elim (key he) (key he')
  · rintro ⟨⟨_, x, _, _, -, -, he, -, -, hv⟩, -⟩
    exact (hv t₁.1).elim l₁ (key he)

end QED.FourLoop

end
