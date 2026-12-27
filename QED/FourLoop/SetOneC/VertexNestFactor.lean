/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestAmplitude

/-!
# The regulated amplitude of the attached graph is a product

The sum over the indices of the open line and over the flavours. The open line has the flavour of
the external electron, and the closed loops of `attach B` are those of `B`.
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OneLoop

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ}
  {a₀ a₁ : Wick.PhotonSlot κ}
variable (P : Params) {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (h : Legs B a₀ a₁) (φ : Flavoring F κ) (x y k : Vec) (q : Line B → Vec)
  (pIn kIn : Fin 1 → Vec)

open scoped Classical in
theorem amplitude_sum {nf nA M : ℕ} {κ' : Fin M → Wick.VertexKind} (C : Contraction nf nA κ')
    (φ : Flavoring F κ') (g : Grading κ') (pIn : Fin nf → Vec) (kIn : Fin nA → Vec)
    (k : Line C → Vec) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Graded.contractionAmplitude P Φ D C φ g pIn kIn k αOut βIn μ =
      ∑ α, ∑ β, ∑ l, (if (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ∧
          (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ∧
          (∀ j a, C.1.2 (.inl j) = .inr a → l a = μ j) then 1 else 0) *
        body P Φ D C φ g pIn kIn k α β l := by
  unfold Graded.contractionAmplitude body vertexAt
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun l _ => ?_
  exact congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.prod_congr (Finset.ext fun _ => by simp)
    fun _ _ => rfl))

theorem amplitude_inner (k' : Fin 2 → Vec) (u v : Fin 4) (h : Legs B a₀ a₁) :
    Graded.contractionAmplitude P Φ D B φ g ![] k' q ![] ![] ![u, v] =
      ∑ α, ∑ β, ∑ l : Wick.PhotonSlot κ → Fin 4, (if l a₀ = u ∧ l a₁ = v then 1 else 0) *
        body P Φ D B φ g ![] k' q α β l := by
  classical
  rw [amplitude_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· * body P Φ D B φ g ![] k' q α β l) ?_
  refine if_congr ?_ rfl rfl
  constructor
  · exact fun hh => ⟨hh.2.2 0 a₀ h.zero, hh.2.2 1 a₁ h.one⟩
  · rintro ⟨e0, e1⟩
    refine ⟨fun i => i.elim0, fun _ i => i.elim0, fun j a hj => ?_⟩
    fin_cases j
    · rw [← Sum.inr_injective (h.zero.symm.trans hj)]; exact e0
    · rw [← Sum.inr_injective (h.one.symm.trans hj)]; exact e1

theorem sum_pairs {A A' L L' R R' : Type} [Fintype A] [Fintype A'] [Fintype L] [Fintype L']
    [Fintype R] [Fintype R'] (f : A → A' → L → L' → R → R' → ℂ) :
    ∑ a, ∑ a', ∑ l, ∑ l', ∑ r, ∑ r', f a a' l l' r r' =
      ∑ a', ∑ l', ∑ r', ∑ a, ∑ l, ∑ r, f a a' l l' r r' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun t => (t.2.1, t.2.2.2.1, t.2.2.2.2.2, t.1, t.2.2.1, t.2.2.2.2.1),
      fun t => (t.2.2.2.1, t.1, t.2.2.2.2.1, t.2.1, t.2.2.2.2.2, t.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

theorem amplitude_outer (μ i j : Fin 4) :
    Graded.contractionAmplitude P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ)
        (attachGrade g) pIn kIn (spread h x y k q) (fun _ => i) (fun _ => j) (fun _ => μ) =
      ∑ α, ∑ β, ∑ l : Wick.PhotonSlot κ → Fin 4,
        (((2 * Real.pi) ^ 4 : ℝ) * (1 / I) *
          outer P (Φ.mass Φ.openLine) μ i j x y k (l a₀) (l a₁)) *
          body P Φ D B φ g ![] ![k, -k] q α β l := by
  classical
  have hm (a b c : Fin 3 → Fin 4) (α β : Wick.FermionVertex κ → Fin 4)
      (l : Wick.PhotonSlot κ → Fin 4) :
      ((∀ i' t, (attach B).1.1 (.inl i') = .inr t → onFermions a α t = i) ∧
        (∀ t i', (attach B).1.1 (.inr t) = .inl i' → onFermions b β t = j) ∧
        (∀ j' s, (attach B).1.2 (.inl j') = .inr s → onPhotons c l s = μ)) ↔
      (a 0 = i ∧ b 2 = j ∧ c 1 = μ) := by
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← onFermions_at a α 0]; exact h0 0 _ rfl
      · rw [← onFermions_at b β 2]; exact h1 _ 0 rfl
      · rw [← onPhotons_at c l 1]; exact h2 0 _ rfl
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun i' t ht => ?_, fun t i' ht => ?_, fun j' s hs => ?_⟩
      · rw [← Sum.inr_injective ((fermion_out B i').symm.trans ht), onFermions_at, h0]
      · obtain ⟨t, rfl⟩ := (fermions κ).surjective t
        rcases t with t | t
        · fin_cases t
          · exact absurd ((fermion_zero B).symm.trans ht) (by simp)
          · exact absurd ((fermion_one B).symm.trans ht) (by simp)
          · exact (onFermions_at b β 2).trans h1
        · exact absurd ((fermion_in B t).symm.trans ht) (by simp)
      · rw [← Sum.inr_injective ((photon_ext B j').symm.trans hs), onPhotons_at, h2]
  have e1 : Graded.contractionAmplitude P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ)
        (attachGrade g) pIn kIn (spread h x y k q) (fun _ => i) (fun _ => j) (fun _ => μ) =
      ∑ a, ∑ α, ∑ b, ∑ β, ∑ c, ∑ l,
        (if a 0 = i ∧ b 2 = j ∧ c 1 = μ then 1 else 0) *
          (outerTerm P (Φ.mass Φ.openLine) x y k a b c (l a₀) (l a₁) *
            body P Φ D B φ g ![] ![k, -k] q α β l) := by
    rw [amplitude_sum, sum_fermions]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    rw [sum_fermions]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => ?_
    rw [sum_photons]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← body_attach P Φ D g h φ x y k q pIn kIn a b c α β l]
    exact congrArg (· * body P Φ D (attach B) _ _ pIn kIn _ _ _ _)
      (if_congr (hm a b c α β l) rfl rfl)
  rw [e1, sum_pairs]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_outerTerm]
  simp only [Finset.sum_mul, mul_assoc]

/-- **The factorization for one flavouring.** -/
theorem amplitude_attach (μ i j : Fin 4) :
    Graded.contractionAmplitude P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ)
        (attachGrade g) pIn kIn (spread h x y k q) (fun _ => i) (fun _ => j) (fun _ => μ) =
      ((2 * Real.pi) ^ 4 : ℝ) * (1 / I) * ∑ u, ∑ v,
        outer P (Φ.mass Φ.openLine) μ i j x y k u v *
          Graded.contractionAmplitude P Φ D B φ g ![] ![k, -k] q ![] ![] ![u, v] := by
  classical
  rw [amplitude_outer]
  simp only [amplitude_inner P Φ D g φ q ![k, -k] _ _ h, Finset.mul_sum]
  have e2 (f : Fin 4 → Fin 4 → (Wick.FermionVertex κ → Fin 4) → (Wick.FermionVertex κ → Fin 4) →
      (Wick.PhotonSlot κ → Fin 4) → ℂ) :
      ∑ u, ∑ v, ∑ α, ∑ β, ∑ l, f u v α β l = ∑ α, ∑ β, ∑ l, ∑ u, ∑ v, f u v α β l := by
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1, t.2.1),
        fun t => (t.2.2.2.1, t.2.2.2.2, t.1, t.2.1, t.2.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun _ => rfl
  rw [e2]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (l a₀) (fun u _ hu => Finset.sum_eq_zero fun v _ => by
      simp [Ne.symm hu]) (by simp),
    Finset.sum_eq_single (l a₁) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp only [and_self, ite_true]
  ring

/-! ### The flavours -/

theorem flavor_split (φ' : Flavoring F (kinds κ)) (hp : Graded.Preserves Φ (attach B) φ') :
    ∃ φ : Flavoring F κ, φ' = onFermions (fun _ => Φ.openLine) φ := by
  obtain ⟨⟨a, φ⟩, rfl⟩ := (fermionFunctions F κ).surjective φ'
  rw [fermionFunctions_apply] at hp ⊢
  refine ⟨φ, ?_⟩
  have h0 := hp (.inl 0)
  have h1 := hp (.inr (fermionAt κ 0))
  have h2 := hp (.inr (fermionAt κ 1))
  rw [fermion_out] at h0
  rw [fermion_zero] at h1
  rw [fermion_one] at h2
  simp only [Graded.fermionFlavor, onFermions_at] at h0 h1 h2
  congr 1
  funext i
  fin_cases i
  · exact h0
  · exact h1.trans h0
  · exact h2.trans (h1.trans h0)

theorem fermionFlavor_in (s : Fin 0 ⊕ Wick.FermionVertex κ) :
    Graded.fermionFlavor Φ (nf := 1) (onFermions (fun _ => Φ.openLine) φ)
        (splitFermion κ (.inr s)) =
      Graded.fermionFlavor Φ φ s := by
  rcases s with i | t
  · exact i.elim0
  · exact onFermions_in _ φ t

theorem fermionFlavor_out (s : Fin 1 ⊕ Fin 3) :
    Graded.fermionFlavor Φ (onFermions (fun _ => Φ.openLine) φ) (splitFermion κ (.inl s)) =
      Φ.openLine := by
  rcases s with i | t
  · rfl
  · exact onFermions_at _ φ t

theorem split_apply (s : (Fin 1 ⊕ Fin 3) ⊕ (Fin 0 ⊕ Wick.FermionVertex κ)) :
    (attach B).1.1 (splitFermion κ s) =
      splitFermion κ (Equiv.sumCongr openPart B.1.1 s) := by
  change splitFermion κ (Equiv.sumCongr openPart B.1.1 ((splitFermion κ).symm _)) = _
  rw [Equiv.symm_apply_apply]

theorem preserves_attach :
    Graded.Preserves Φ (attach B) (onFermions (fun _ => Φ.openLine) φ) ↔
      Graded.Preserves Φ B φ := by
  constructor
  · intro hp s
    have := hp (splitFermion κ (.inr s))
    rw [split_apply] at this
    rwa [fermionFlavor_in, show Equiv.sumCongr openPart B.1.1 (.inr s) = .inr (B.1.1 s) from rfl,
      fermionFlavor_in] at this
  · intro hp s
    obtain ⟨s, rfl⟩ := (splitFermion κ).surjective s
    rw [split_apply]
    rcases s with s | s
    · rw [show Equiv.sumCongr openPart B.1.1 (.inl s) = .inl (openPart s) from rfl,
        fermionFlavor_out, fermionFlavor_out]
    · rw [show Equiv.sumCongr openPart B.1.1 (.inr s) = .inr (B.1.1 s) from rfl,
        fermionFlavor_in, fermionFlavor_in]
      exact hp s

/-! ### The closed loops -/

theorem sum_zpow {A A' : Type} (c : Equiv.Perm A) (σ : Equiv.Perm A') (n : ℤ) :
    (Equiv.sumCongr c σ : Equiv.Perm (A ⊕ A')) ^ n = Equiv.sumCongr (c ^ n) (σ ^ n) :=
  (map_zpow (Equiv.Perm.sumCongrHom A A') (c, σ) n).symm

theorem sameCycle_split (s t : (Fin 1 ⊕ Fin 3) ⊕ (Fin 0 ⊕ Wick.FermionVertex κ)) :
    Equiv.Perm.SameCycle (attach B).1.1 (splitFermion κ s) (splitFermion κ t) ↔
      Equiv.Perm.SameCycle (Equiv.sumCongr openPart B.1.1) s t :=
  QED.TwoLoop.Relabel.sameCycle_permCongr_iff _ _ _ _

theorem sameCycle_in (s t : Fin 0 ⊕ Wick.FermionVertex κ) :
    Equiv.Perm.SameCycle (attach B).1.1 (splitFermion κ (.inr s)) (splitFermion κ (.inr t)) ↔
      Equiv.Perm.SameCycle B.1.1 s t := by
  rw [sameCycle_split]
  refine exists_congr fun n => ?_
  rw [sum_zpow]
  exact Sum.inr_injective.eq_iff

theorem not_sameCycle (s : Fin 1 ⊕ Fin 3) (t : Fin 0 ⊕ Wick.FermionVertex κ) :
    ¬ Equiv.Perm.SameCycle (attach B).1.1 (splitFermion κ (.inl s)) (splitFermion κ (.inr t)) := by
  rw [sameCycle_split]
  rintro ⟨n, hn⟩
  rw [sum_zpow] at hn
  exact absurd hn (by simp)

theorem sameCycle_open (i : Fin 1) (s : Fin 1 ⊕ Fin 3) :
    Equiv.Perm.SameCycle (attach B).1.1 (.inl i) (splitFermion κ (.inl s)) := by
  rw [show (.inl i : Fin 1 ⊕ Wick.FermionVertex (kinds κ)) =
      splitFermion κ (.inl (.inl i)) from rfl,
    sameCycle_split]
  have h : ∃ n : ℕ, (openPart ^ n) (.inl i) = s := by
    revert i s
    intro i s
    fin_cases i
    rcases s with s | s
    · exact ⟨0, congrArg Sum.inl (Subsingleton.elim _ _)⟩
    · fin_cases s
      exacts [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [sum_zpow, zpow_natCast]
  exact congrArg Sum.inl hn

/-- A closed loop of the inner graph, as a closed loop of the attached graph. -/
def loopIn (B : Contraction 0 2 κ) (l : ClosedLoop B) : ClosedLoop (attach B) :=
  ⟨Quotient.map' (s₂ := Equiv.Perm.SameCycle.setoid (attach B).1.1)
    (fun s => splitFermion κ (.inr s)) (fun _ _ h => (sameCycle_in _ _).mpr h) l.1, by
    obtain ⟨l, hl⟩ := l
    induction l using Quotient.inductionOn with
    | h s => exact fun i h => not_sameCycle (.inl i) s (Quotient.exact h)⟩

theorem loopIn_bijective (B : Contraction 0 2 κ) : Function.Bijective (loopIn B) := by
  constructor
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ h
    refine Subtype.ext ?_
    have h' := congrArg Subtype.val h
    clear h
    induction l using Quotient.inductionOn with
    | h s =>
      induction m using Quotient.inductionOn with
      | h t => exact Quotient.sound ((sameCycle_in _ _).mp (Quotient.exact h'))
  · rintro ⟨l, hl⟩
    induction l using Quotient.inductionOn with
    | h s =>
      obtain ⟨s, rfl⟩ := (splitFermion κ).surjective s
      rcases s with s | s
      · exact (hl 0 (Quotient.sound (sameCycle_open 0 s))).elim
      · exact ⟨⟨Quotient.mk _ s, fun i => i.elim0⟩, rfl⟩

theorem loopWeight_attach (hp : Graded.Preserves Φ B φ) :
    Graded.loopWeight Φ (attach B) (onFermions (fun _ => Φ.openLine) φ) =
      Graded.loopWeight Φ B φ := by
  classical
  unfold Graded.loopWeight
  symm
  refine Fintype.prod_bijective (loopIn B) (loopIn_bijective B) _ _ fun l => ?_
  have hsc : Equiv.Perm.SameCycle (attach B).1.1 (loopIn B l).1.out
      (splitFermion κ (.inr l.1.out)) := by
    refine Quotient.exact (s := Equiv.Perm.SameCycle.setoid (attach B).1.1) ?_
    rw [Quotient.out_eq]
    obtain ⟨l, hl⟩ := l
    change Quotient.map' _ (fun _ _ h => (sameCycle_in _ _).mpr h) l = _
    conv_lhs => rw [← Quotient.out_eq l]
    rfl
  rw [QED.GradedProof.VP2.fermionFlavor_eq_of_sameCycle Φ ((preserves_attach Φ φ).mpr hp) hsc,
    fermionFlavor_in]

/-! ### The regulated amplitude -/

/-- **The regulated amplitude of the attached graph** is the one-loop vertex chain whose photon
carries the regulated amplitude of the inner graph. -/
theorem regulated_attach [Fintype F] [DecidableEq F] (μ i j : Fin 4) :
    Graded.regulatedAmplitude P Φ D (attach B) (attachGrade g) pIn kIn (spread h x y k q)
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      ((2 * Real.pi) ^ 4 : ℝ) * (1 / I) * ∑ u, ∑ v,
        outer P (Φ.mass Φ.openLine) μ i j x y k u v *
          Graded.regulatedAmplitude P Φ D B g ![] ![k, -k] q ![] ![] ![u, v] := by
  classical
  have e : Graded.regulatedAmplitude P Φ D (attach B) (attachGrade g) pIn kIn (spread h x y k q)
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      ∑ φ ∈ (Finset.univ : Finset (Graded.Flavoring F κ)).filter (Graded.Preserves Φ B),
        (Graded.loopWeight Φ B φ : ℂ) * Graded.contractionAmplitude P Φ D (attach B)
          (onFermions (fun _ => Φ.openLine) φ) (attachGrade g) pIn kIn (spread h x y k q)
          (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold Graded.regulatedAmplitude
    symm
    refine Finset.sum_bij (fun φ _ => onFermions (fun _ => Φ.openLine) φ) ?_ ?_ ?_ ?_
    · intro φ hφ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (preserves_attach Φ φ).mpr (Finset.mem_filter.mp hφ).2⟩
    · intro φ _ ψ _ he
      funext t
      rw [← onFermions_in (fun _ => Φ.openLine) φ t, he, onFermions_in]
    · intro φ' hφ'
      have hp := (Finset.mem_filter.mp hφ').2
      obtain ⟨φ, rfl⟩ := flavor_split Φ φ' hp
      exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (preserves_attach Φ φ).mp hp⟩, rfl⟩
    · intro φ hφ
      rw [loopWeight_attach Φ φ (Finset.mem_filter.mp hφ).2]
  rw [e]
  simp only [amplitude_attach P Φ D g h, Graded.regulatedAmplitude, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun φ _ => by ring

end

end QED.FourLoop.DressedLoop.Nest

end
