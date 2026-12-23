/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumMain

/-!
# The set (e) family summed with coefficient one per class

`QED.ChainProof.SetEEnum.sum_setE`: for every `G` invariant under relabelling 1PI graded
contractions, the sum of `fermionSign C * G C g` over the kind sequences of `N` vertices, their
gradings of graded order `7` and their 1PI contractions satisfying (Se₁) is `N!` times the sum of
`fermionSign * G` over `repsE N`. No symmetry factor is left: the `N!` relabellings of a
representative are distinct (`relabelK_repE_inj`).
-/

@[expose] public section

namespace QED.ChainProof.SetEEnum

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.Enum QED.GradedProof.VP2
open QED.ChainProof.SetCLink (RepC)

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- **Each orbit has `N!` members.** For every function `G` of the graded contractions with `N`
vertices invariant under relabelling 1PI contractions across kind sequences (at the transported
grading), the sum over the kind sequences, their gradings of graded order `7` with levels in
`0, …, 7`, and their 1PI open-line contractions of `fermionSign C * G C g` is `N!` times the signed
sum of `G` over the representatives with `N` vertices, at their gradings. The instances are
arbitrary (in particular the classical ones of (G₆)). -/
theorem sum_setE {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction 1 1 κ)}
    {instCF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Graded.CtVertex κ)}
    {instCE : ∀ κ : Fin N → Wick.VertexKind, DecidableEq (Graded.CtVertex κ)}
    {instG : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun g : Graded.Grading κ => Graded.gradedOrder κ g = 7}
    {instC : ∀ (κ : Fin N → Wick.VertexKind) (_ : Graded.Grading κ),
      DecidablePred fun C : Contraction 1 1 κ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ) (g : Graded.Grading κ), IsOnePI C →
        G (relabelK π hκ C) (gradMap π hκ g) = G C g) :
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (7 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 7),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
      (N.factorial : ℂ) * ∑ i : Fin (repsE N).length,
        ((fermionSign ((repsE N).get i).rep : ℤ) : ℂ) *
          G ((repsE N).get i).rep ((repsE N).get i).grad := by
  set R : Fin (repsE N).length → RepC N := fun i => (repsE N).get i with hRdef
  have hR : ∀ i, R i ∈ repsE N := fun i => List.get_mem _ _
  set gk : Fin (repsE N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hgk
  set F : Fin (repsE N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep (R p.1).grad with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, gk p = κ →
      ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hgk]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (7 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 7),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
        ∑ p ∈ (Finset.univ : Finset (Fin (repsE N).length × Equiv.Perm (Fin N))).filter
          (fun p => gk p = κ), F p := by
    intro κ
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p hp => (⟨gradMap p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).grad,
        relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep⟩ :
          (_ : Graded.Grading κ) × Contraction 1 1 κ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4, -⟩ := repsE_check _ (hR p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun s => ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have := h4 ((ctMap p.2 (hκ_of (Finset.mem_filter.mp hp).2)).symm s)
        exact Finset.mem_range.mpr (by simp only [gradMap]; omega)
      · rw [SetALink.gradedOrder_gradMap, h3]
      · exact (isOnePI_relabelK_iff _ _ _).mpr h1
      · exact isOpenLineOnly_relabelK _ _ (isOpenLineOnly_of_seLine h2)
    · intro p _ q _ hpq
      obtain ⟨h1, h2⟩ := relabelK_repE_inj _ _ (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)
      exact Prod.ext h1 h2
    · rintro ⟨g, C⟩ hgC
      obtain ⟨hg, hC⟩ := Finset.mem_sigma.mp hgC
      have hg7 := (Finset.mem_filter.mp hg).2
      obtain ⟨h1, hCC⟩ := (Finset.mem_filter.mp hC).2
      obtain ⟨R', hR', π, hκ, rfl, rfl⟩ := exists_rep_setE g hg7 h1 hCC
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR'
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hgk, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      obtain ⟨h1, -⟩ := repsE_props _ (hR p.1)
      simp only [hF, fermionSign_relabelK, hG _ _ _ _ h1]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise Finset.univ gk F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl

end QED.ChainProof.SetEEnum

end
