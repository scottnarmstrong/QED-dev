/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.OpenLine.OpenClassify
public import QED.ChainProof.SetCLinkVertex

/-!
# The open graded family at any positive order

The orbit summation follows SetEEnumSum.lean and SetEEnumVertex.lean.
The unique canonical representative is now determined by the whole grading.
-/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel TwoLoop.Relabel ChainProof.Enum GradedProof.VP2 ChainProof
open ChainProof.SetEEnum ChainProof.SetCLink

variable {N K : ℕ}

/-- The factor from fermion reordering cancels the sign of the one cycle. -/
theorem open_sign {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (h1 : IsOnePI C) (ho : ThreeLoop.IsOpenLineOnly C) : fermionSign C = 1 := by
  have hx : C.1.1 (.inl 0) ≠ .inl 0 := h1.1.1 _ _
  have hc : ∀ y, C.1.1.SameCycle (.inl 0) y := by
    rintro (u | v)
    · rw [Subsingleton.elim u 0]
    obtain ⟨w,he,hw⟩ := ho v.1
    rwa [show w = v from Subtype.ext he] at hw
  have hcyc : C.1.1.IsCycle := ⟨.inl 0,hx,fun y _ => hc y⟩
  have hs : C.1.1.support = Finset.univ := Finset.eq_univ_of_forall fun y =>
    Equiv.Perm.mem_support.mpr (fun hy => hx ((hc y).apply_eq_self_iff.mpr hy))
  rw [fermionSign,hcyc.sign,hs,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,
    pow_add]
  simp [← mul_pow]

theorem entry_sign (hK : 0 < K) (R : RepC N) (h : R ∈ entries K N) :
    fermionSign R.rep = 1 := by
  have hh := entry_props hK _ h
  exact open_sign hh.1 (isOpenLineOnly_of_seLine hh.2.1)

theorem signed_sum (hK : 0 < K) {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction 1 1 κ)}
    {instCF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Graded.CtVertex κ)}
    {instCE : ∀ κ : Fin N → Wick.VertexKind, DecidableEq (Graded.CtVertex κ)}
    {instG : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun g : Graded.Grading κ => Graded.gradedOrder κ g = K}
    {instC : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun C : Contraction 1 1 κ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ) (g : Graded.Grading κ), IsOnePI C →
        G (relabelK π hκ C) (gradMap π hκ g) = G C g) :
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (K + 1)).filter
          (fun g => Graded.gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
      (N.factorial : ℂ) * ∑ i : Fin (entries K N).length,
        ((fermionSign ((entries K N).get i).rep : ℤ) : ℂ) *
          G ((entries K N).get i).rep ((entries K N).get i).grad := by
  set R : Fin (entries K N).length → RepC N := fun i => (entries K N).get i with hRdef
  have hR : ∀ i, R i ∈ entries K N := fun i => List.get_mem _ _
  set gk : Fin (entries K N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hgk
  set F : Fin (entries K N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep (R p.1).grad with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, gk p = κ →
      ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hgk]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (K + 1)).filter
          (fun g => Graded.gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
        ∑ p ∈ (Finset.univ : Finset (Fin (entries K N).length × Equiv.Perm (Fin N))).filter
          (fun p => gk p = κ), F p := by
    intro κ
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p hp => (⟨gradMap p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).grad,
        relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep⟩ :
          (_ : Graded.Grading κ) × Contraction 1 1 κ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4, -⟩ := entry_props hK _ (hR p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun s => ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have := h4 ((ctMap p.2 (hκ_of (Finset.mem_filter.mp hp).2)).symm s)
        exact Finset.mem_range.mpr (by simp only [gradMap]; omega)
      · rw [SetALink.gradedOrder_gradMap, h3]
      · exact (isOnePI_relabelK_iff _ _ _).mpr h1
      · exact isOpenLineOnly_relabelK _ _ (isOpenLineOnly_of_seLine h2)
    · intro p hp q hq hpq
      obtain ⟨h1, h2⟩ := unique hK (hκ_of (Finset.mem_filter.mp hp).2) (hκ_of (Finset.mem_filter.mp hq).2) (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2) (Sigma.mk.inj_iff.mp hpq).1
      exact Prod.ext h1 h2
    · rintro ⟨g, C⟩ hgC
      obtain ⟨hg, hC⟩ := Finset.mem_sigma.mp hgC
      have hgK := (Finset.mem_filter.mp hg).2
      obtain ⟨h1, hCC⟩ := (Finset.mem_filter.mp hC).2
      obtain ⟨R', hR', π, hκ, rfl, rfl⟩ := complete hK g hgK h1 hCC
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR'
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hgk, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      obtain ⟨h1, -⟩ := entry_props hK _ (hR p.1)
      simp only [hF, fermionSign_relabelK, hG _ _ _ _ h1]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise Finset.univ gk F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl

open Complex in
theorem signed_vertex (hK : 0 < K) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C) K p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (K + 1),
        ((entries K N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  ext α β
  simp only [Graded.familyVertex, Graded.selectedPart, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have hmom : ∑ i : Fin 1, (fun _ => p') i =
      ∑ i : Fin 1, (fun _ => p) i + ∑ j : Fin 1, (fun _ => p' - p) j := by
    simp
  have key := signed_sum hK (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => Classical.decEq _)
    (instG := fun _ => Classical.decPred _) (instC := fun _ => Classical.decPred _)
    (fun C g => Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ))
    (fun π hκ C g hC => QED.GradedProof.VP2.contractionValue_relabelK P Φ D π hκ hC g hmom _ _ _)
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [show (N.factorial : ℂ)⁻¹ * _ = (N.factorial : ℂ)⁻¹ * ((N.factorial : ℂ) *
      ∑ i : Fin (entries K N).length, ((fermionSign ((entries K N).get i).rep : ℤ) : ℂ) *
        Graded.contractionValue P Φ D ((entries K N).get i).rep ((entries K N).get i).grad
          (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β)
          (fun _ => μ)) from congrArg _ (by convert key), ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (entries K N) fun R => ((fermionSign R.rep : ℤ) : ℂ) *
    Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ)


open Complex in
theorem vertex (hK : 0 < K) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) K p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (K + 1),
        ((entries K N).map fun R =>
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  rw [signed_vertex hK]
  ext α β
  simp only [Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => congrArg List.sum ?_
  apply List.map_congr_left
  intro R hR
  rw [entry_sign hK R hR,Int.cast_one,one_mul]

end QED.OpenCatalogue
end
