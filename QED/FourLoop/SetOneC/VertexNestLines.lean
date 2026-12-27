/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestAttach

/-!
# The lines of the attached graph and their momenta

The attached graph has two electron lines on the open line, two photon lines that connect the open
line to the inner graph, and the lines of the inner graph. `spread` gives these lines the momenta
`p' + k`, `p + k`, `k`, `-k` and the inner momenta. The momenta that flow into the inner vertices
are those of the inner graph with external photon momenta `k` and `-k`.
-/

@[expose] public section

open QED.WickModel QED.Graded

namespace QED.FourLoop.DressedLoop.Nest

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ}
  {a₀ a₁ : Wick.PhotonSlot κ}

/-- The two external photons of the inner graph are contracted with the fields `a₀` and `a₁`. -/
structure Legs (B : Contraction 0 2 κ) (a₀ a₁ : Wick.PhotonSlot κ) : Prop where
  zero : B.1.2 (.inl 0) = .inr a₀
  one : B.1.2 (.inl 1) = .inr a₁

theorem exists_legs (h : ExternalsAttached B) : ∃ a₀ a₁, Legs B a₀ a₁ := by
  have key (i : Fin 2) : ∃ a, B.1.2 (.inl i) = .inr a := by
    rcases he : B.1.2 (.inl i) with j | a
    · exact (h.2 i j he).elim
    · exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  exact ⟨a, b, ha, hb⟩

theorem photonIn_injective : Function.Injective (photonIn (κ := κ)) :=
  fun _ _ h => Sum.inr_injective ((photons κ).injective (a₁ := .inr _) (a₂ := .inr _) h)

theorem fermionIn_injective : Function.Injective (fermionIn (κ := κ)) :=
  fun _ _ h => Sum.inr_injective ((fermions κ).injective (a₁ := .inr _) (a₂ := .inr _) h)

theorem photonIn_ne (a : Wick.PhotonSlot κ) (i : Fin 3) : photonIn a ≠ photonAt κ i := fun h =>
  Sum.inr_ne_inl ((photons κ).injective (a₁ := .inr a) (a₂ := .inl i) h)

theorem photonAt_ne {i j : Fin 3} (h : i ≠ j) : photonAt κ i ≠ photonAt κ j := fun e =>
  h (Sum.inl_injective ((photons κ).injective (a₁ := .inl i) (a₂ := .inl j) e))

theorem fermionIn_ne (a : Wick.FermionVertex κ) (i : Fin 3) :
    fermionIn a ≠ fermionAt κ i := fun h =>
  Sum.inr_ne_inl ((fermions κ).injective (a₁ := .inr a) (a₂ := .inl i) h)

theorem key_in (a : Wick.PhotonSlot κ) :
    Wick.photonKey (photonIn a) = Wick.photonKey a + 6 := by
  simp only [Wick.photonKey, photonIn, Fin.val_succ]
  ring

/-! ### The electron lines -/

/-- Every fermion field of the inner graph starts an internal line. -/
theorem closed_right (B : Contraction 0 2 κ) (t : Wick.FermionVertex κ) :
    (B.1.1 (.inr t)).isRight := by
  rcases B.1.1 (.inr t) with i | s
  · exact i.elim0
  · rfl

/-- The electron lines: two on the open line, and those of the inner graph. -/
noncomputable def electrons (B : Contraction 0 2 κ) :
    Fin 2 ⊕ FermionLine B ≃ FermionLine (attach B) :=
  Equiv.ofBijective (Sum.elim ![⟨fermionAt κ 0, rfl⟩, ⟨fermionAt κ 1, rfl⟩]
    fun f => ⟨fermionIn f.1, by rw [fermion_in]; rfl⟩) (by
    constructor
    · rintro (i | f) (j | f') h
      · fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd (congrArg (fun x => (fermions κ).symm x.1) h) (by
              change (Sum.inl _ : Fin 3 ⊕ _) ≠ Sum.inl _; simp)
      · fin_cases i <;> exact (fermionIn_ne _ _ (congrArg Subtype.val h).symm).elim
      · fin_cases j <;> exact (fermionIn_ne _ _ (congrArg Subtype.val h)).elim
      · exact congrArg Sum.inr (Subtype.ext (fermionIn_injective (congrArg Subtype.val h)))
    · rintro ⟨t, ht⟩
      obtain ⟨t, rfl⟩ := (fermions κ).surjective t
      rcases t with i | t
      · fin_cases i
        · exact ⟨.inl 0, rfl⟩
        · exact ⟨.inl 1, rfl⟩
        · exact absurd ht (by
            change ¬ ((attach B).1.1 (.inr (fermionAt κ 2))).isRight
            rw [fermion_two]; simp)
      · exact ⟨.inr ⟨t, closed_right B t⟩, rfl⟩)

theorem tail_zero : (electrons B (.inl 0)).tail = fermionAt κ 1 := rfl

theorem tail_one : (electrons B (.inl 1)).tail = fermionAt κ 2 := rfl

theorem tail_in (f : FermionLine B) : (electrons B (.inr f)).tail = fermionIn f.tail := by
  refine Sum.inr_injective (α := Fin 1) ?_
  have h : (attach B).1.1 (.inr (electrons B (.inr f)).1) =
      .inr (electrons B (.inr f)).tail := (Sum.inr_getRight _ _).symm
  rw [← h]
  refine (fermion_in B f.1).trans ?_
  rw [show B.1.1 (.inr f.1) = .inr f.tail from (Sum.inr_getRight _ _).symm]
  rfl

/-! ### The photon lines -/

theorem splitPhoton_in (a : Wick.PhotonSlot κ) :
    splitPhoton κ (.inr (.inr a)) = .inr (photonIn a) :=
  rfl

theorem leg_zero (h : Legs B a₀ a₁) :
    (attach B).1.2 (.inr (photonAt κ 0)) = .inr (photonIn a₀) := by
  rw [photon_zero, h.zero, splitPhoton_in]

theorem leg_two (h : Legs B a₀ a₁) : (attach B).1.2 (.inr (photonAt κ 2)) = .inr (photonIn a₁) := by
  rw [photon_two, h.one, splitPhoton_in]

theorem pair_in {a b : Wick.PhotonSlot κ} (h : B.1.2 (.inr a) = .inr b) :
    (attach B).1.2 (.inr (photonIn a)) = .inr (photonIn b) := by
  rw [photon_in, h, splitPhoton_in]

/-- The photon lines: two from the open line to the inner graph, and those of the inner graph. -/
noncomputable def lights (h : Legs B a₀ a₁) : Fin 2 ⊕ PhotonLine B ≃ PhotonLine (attach B) :=
  Equiv.ofBijective (Sum.elim
    ![⟨photonAt κ 0, photonIn a₀, leg_zero h, by rw [key_in]; exact Nat.succ_pos _⟩,
      ⟨photonAt κ 2, photonIn a₁, leg_two h, by
        rw [key_in]; change 4 < _; omega⟩]
    fun u => ⟨photonIn u.1, by
      obtain ⟨b, hb, hk⟩ := u.2
      exact ⟨photonIn b, pair_in hb, by rw [key_in, key_in]; omega⟩⟩) (by
    constructor
    · rintro (i | f) (j | f') h
      · fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd (congrArg (fun x => (photons κ).symm x.1) h) (by
              change (Sum.inl _ : Fin 3 ⊕ _) ≠ Sum.inl _; simp)
      · fin_cases i
        · exact (photonIn_ne f'.1 0 (congrArg Subtype.val h).symm).elim
        · exact (photonIn_ne f'.1 2 (congrArg Subtype.val h).symm).elim
      · fin_cases j
        · exact (photonIn_ne f.1 0 (congrArg Subtype.val h)).elim
        · exact (photonIn_ne f.1 2 (congrArg Subtype.val h)).elim
      · exact congrArg Sum.inr (Subtype.ext (photonIn_injective (congrArg Subtype.val h)))
    · rintro ⟨a, b, hb, hk⟩
      obtain ⟨a, rfl⟩ := (photons κ).surjective a
      rcases a with i | a
      · fin_cases i
        · exact ⟨.inl 0, rfl⟩
        · exact absurd (hb.symm.trans (photon_one B)) (by simp)
        · exact ⟨.inl 1, rfl⟩
      · have hb' := (photon_in B a).symm.trans hb
        rcases he : B.1.2 (.inr a) with i | c
        · rw [he] at hb'
          have hs : b = photonAt κ 0 ∨ b = photonAt κ 2 := by
            fin_cases i
            · exact .inl (Sum.inr_injective hb').symm
            · exact .inr (Sum.inr_injective hb').symm
          exfalso
          change Wick.photonKey (photonIn a) < _ at hk
          rw [key_in] at hk
          rcases hs with rfl | rfl
          · exact absurd hk (by change ¬ _ < 0; omega)
          · exact absurd hk (by change ¬ _ < 4; omega)
        · rw [he] at hb'
          obtain rfl : photonIn c = b := Sum.inr_injective hb'
          change Wick.photonKey (photonIn a) < _ at hk
          rw [key_in, key_in] at hk
          exact ⟨.inr ⟨a, c, he, by omega⟩, rfl⟩)

theorem head_eq {nf nA M : ℕ} {κ' : Fin M → Wick.VertexKind} {C : Contraction nf nA κ'}
    (u : PhotonLine C) {b : Wick.PhotonSlot κ'} (h : C.1.2 (.inr u.1) = .inr b) : u.head = b := by
  refine Sum.inr_injective (α := Fin nA) ?_
  rw [← h]
  exact Sum.inr_getRight _ _

theorem head_zero (h : Legs B a₀ a₁) : (lights h (.inl 0)).head = photonIn a₀ :=
  head_eq _ (leg_zero h)

theorem head_one (h : Legs B a₀ a₁) : (lights h (.inl 1)).head = photonIn a₁ :=
  head_eq _ (leg_two h)

theorem head_in (h : Legs B a₀ a₁) (u : PhotonLine B) :
    (lights h (.inr u)).head = photonIn u.head :=
  head_eq _ (pair_in (Sum.inr_getRight _ _).symm)

/-! ### The momenta -/

abbrev Vec := Fin 4 → ℝ

/-- The momenta of the attached graph, for electron momenta `x`, `y` on the open line, photon
momentum `k` into the inner graph, and inner momenta `q`. -/
noncomputable def spread (h : Legs B a₀ a₁) {E : Type} [Neg E] (x y k : E) (q : Line B → E) :
    Line (attach B) → E
  | .inl f => ((electrons B).symm f).elim ![x, y] fun f => q (.inl f)
  | .inr u => ((lights h).symm u).elim ![k, -k] fun u => q (.inr u)

section Spread
variable (h : Legs B a₀ a₁) {E : Type} [Neg E] (x y k : E) (q : Line B → E)

theorem spread_electron (f : Fin 2 ⊕ FermionLine B) :
    spread h x y k q (.inl (electrons B f)) = f.elim ![x, y] fun f => q (.inl f) := by
  rw [spread, Equiv.symm_apply_apply]

theorem spread_light (u : Fin 2 ⊕ PhotonLine B) :
    spread h x y k q (.inr (lights h u)) = u.elim ![k, -k] fun u => q (.inr u) := by
  rw [spread, Equiv.symm_apply_apply]

end Spread

variable (h : Legs B a₀ a₁) (x y k : Vec) (q : Line B → Vec) (pIn : Fin 1 → Vec) (kIn : Fin 1 → Vec)

theorem psi_line {nf nA M : ℕ} {κ' : Fin M → Wick.VertexKind} {C : Contraction nf nA κ'}
    (p : Fin nf → Vec) (k : Line C → Vec) (f : FermionLine C) :
    psiMomentum₂ C p k f.1 = k (.inl f) := by
  unfold psiMomentum₂
  split
  · next i h => exact absurd f.2 (by rw [h]; simp)
  · rfl

/-- The electron momentum into an inner vertex is that of the inner graph. -/
theorem psi_spread (t : Wick.FermionVertex κ) :
    psiMomentum₂ (attach B) pIn (spread h x y k q) (fermionIn t) = psiMomentum₂ B ![] q t := by
  refine (psi_line pIn _ (electrons B (.inr ⟨t, closed_right B t⟩))).trans ?_
  rw [spread_electron]
  exact (psi_line (C := B) ![] q ⟨t, closed_right B t⟩).symm

theorem sum_lights {E : Type} [AddCommMonoid E] {i₁ : Fintype (PhotonLine (attach B))}
    {i₂ : Fintype (PhotonLine B)} (F : PhotonLine (attach B) → E) :
    ∑ u, F u = F (lights h (.inl 0)) + F (lights h (.inl 1)) +
      ∑ u : PhotonLine B, F (lights h (.inr u)) := by
  rw [← Equiv.sum_comp (lights h) F, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The photon momentum into a field of an inner vertex is that of the inner graph with external
photon momenta `k` and `-k`. -/
theorem photon_spread (a : Wick.PhotonSlot κ) :
    photonMomentum₂ (attach B) kIn (spread h x y k q) (photonIn a) =
      photonMomentum₂ B ![k, -k] q a := by
  classical
  unfold photonMomentum₂
  rw [show ∀ a b : Vec, a + b = b + a from add_comm]
  refine (congrArg (· + _) (sum_lights h (i₂ := inferInstance) _)).trans ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_two, photon_ext, h.zero, h.one]
  have e0 : (lights h (.inl 0)).1 = photonAt κ 0 := rfl
  have e1 : (lights h (.inl 1)).1 = photonAt κ 2 := rfl
  have ei (u : PhotonLine B) : (lights h (.inr u)).1 = photonIn u.1 := rfl
  simp only [spread_light, head_zero, head_one, head_in, e0, e1, ei, Sum.inr.injEq,
    photonIn_injective.eq_iff, (photonIn_ne a _).symm, ite_false, sub_zero, add_zero]
  refine congrArg₂ _ rfl (Finset.sum_congr (Finset.ext fun _ => ?_) fun _ _ => rfl)
  simp

end QED.FourLoop.DressedLoop.Nest

end
