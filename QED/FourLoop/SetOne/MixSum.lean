/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetOne.MixOrbit
public import QED.ChainProof.SetCLinkVertex

/-!
# The signed orbit sum in the presence of higher counterterm grades
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable (T : Table)

def repList (N : ℕ) := (T.rows N).map Entry.row

theorem entry_props (R : RepC N) (hr : R ∈ repList T N) :
    IsOnePI R.rep ∧ Graded.gradedOrder R.kinds R.grad = 9 ∧ (∀ t, R.grad t ≤ 9) := by
  obtain ⟨E,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨E.irreducible,E.degree,E.grades⟩

theorem selected_relabel {R : RepC N} (hr : R ∈ repList T N) (π : Equiv.Perm (Fin N))
    (h : ∀ t, κ (π t) = R.kinds t) :
    selects T (relabelK π h R.rep) (gradMap π h R.grad) := by
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hr
  exact ⟨E,hE,π,h,rfl,rfl⟩

theorem unique_list {i j : Fin (repList T N).length} {π π' : Equiv.Perm (Fin N)}
    (h : ∀ t, κ (π t) = ((repList T N).get i).kinds t)
    (h' : ∀ t, κ (π' t) = ((repList T N).get j).kinds t)
    (hc : relabelK π h ((repList T N).get i).rep = relabelK π' h' ((repList T N).get j).rep)
    (hg : gradMap π h ((repList T N).get i).grad = gradMap π' h' ((repList T N).get j).grad) :
    i = j ∧ π = π' := by
  have hr (k : Fin (repList T N).length) : order ((repList T N).get k).rep = List.finRange N := by
    have hh := List.get_mem (repList T N) k
    obtain ⟨E,_,hE⟩ := List.mem_map.mp hh
    rw [← hE]
    exact E.numbered
  obtain ⟨he,hp⟩ := equal_orbit (hr i) (hr j) h h' hc hg
  have ht : ((repList T N).map key).Nodup := by
    rw [repList,List.map_map]
    exact T.distinct N
  have hi (k : Fin (repList T N).length) :
      ((repList T N).map key).get (k.cast (List.length_map _).symm) =
      key ((repList T N).get k) := by simp
  have hk := (List.Nodup.get_inj_iff ht).mp
    ((hi i).trans ((congrArg key he).trans (hi j).symm))
  exact ⟨Fin.ext (by simpa using congrArg Fin.val hk),hp⟩

theorem signed_sum {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction 1 1 κ)}
    {instCF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Graded.CtVertex κ)}
    {instCE : ∀ κ : Fin N → Wick.VertexKind, DecidableEq (Graded.CtVertex κ)}
    {instG : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun g : Graded.Grading κ => Graded.gradedOrder κ g = 9}
    {instC : ∀ (κ : Fin N → Wick.VertexKind) (g : Graded.Grading κ),
      DecidablePred fun C : Contraction 1 1 κ => selects T C g}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ) (g : Graded.Grading κ), IsOnePI C →
        G (relabelK π hκ C) (gradMap π hκ g) = G C g) :
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (9 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 9),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => selects T C g),
          ((fermionSign C : ℤ) : ℂ) * G C g =
      (N.factorial : ℂ) * ∑ i : Fin (repList T N).length,
        ((fermionSign ((repList T N).get i).rep : ℤ) : ℂ) *
          G ((repList T N).get i).rep ((repList T N).get i).grad := by
  set R : Fin (repList T N).length → RepC N := fun i => (repList T N).get i with hRdef
  have hR : ∀ i, R i ∈ repList T N := fun i => List.get_mem _ _
  set gk : Fin (repList T N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hgk
  set F : Fin (repList T N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep (R p.1).grad with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, gk p = κ →
      ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hgk]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (9 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 9),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => selects T C g),
          ((fermionSign C : ℤ) : ℂ) * G C g =
        ∑ p ∈ (Finset.univ : Finset (Fin (repList T N).length × Equiv.Perm (Fin N))).filter
          (fun p => gk p = κ), F p := by
    intro κ
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p hp => (⟨gradMap p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).grad,
        relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep⟩ :
          (_ : Graded.Grading κ) × Contraction 1 1 κ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := entry_props T _ (hR p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun s => ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have := h3 ((ctMap p.2 (hκ_of (Finset.mem_filter.mp hp).2)).symm s)
        exact Finset.mem_range.mpr (by simp only [gradMap]; omega)
      · rw [SetALink.gradedOrder_gradMap,h2]
      · exact selected_relabel T (hR p.1) p.2 (hκ_of (Finset.mem_filter.mp hp).2)
    · intro p hp q hq hpq
      obtain ⟨h1, h2⟩ := unique_list T (hκ_of (Finset.mem_filter.mp hp).2) (hκ_of (Finset.mem_filter.mp hq).2) (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2) (Sigma.mk.inj_iff.mp hpq).1
      exact Prod.ext h1 h2
    · rintro ⟨g, C⟩ hgC
      obtain ⟨hg, hC⟩ := Finset.mem_sigma.mp hgC
      have hex : ∃ R' ∈ repList T N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = R'.kinds t,
          C = relabelK π hκ R'.rep ∧ g = gradMap π hκ R'.grad := by
        obtain ⟨E,hE,hw⟩ := (Finset.mem_filter.mp hC).2
        exact ⟨E.row,List.mem_map.mpr ⟨E,hE,rfl⟩,hw⟩
      obtain ⟨R',hr,π,hκ,rfl,rfl⟩ := hex
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hgk, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      obtain ⟨h1, -⟩ := entry_props T _ (hR p.1)
      simp only [hF, fermionSign_relabelK, hG _ _ _ _ h1]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise Finset.univ gk F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl

open Complex in
theorem signed_vertex (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (selects T) 9 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (9 + 1),
        ((repList T N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  ext α β
  simp only [Graded.familyVertex, Graded.selectedPart, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have hmom : ∑ i : Fin 1, (fun _ => p') i =
      ∑ i : Fin 1, (fun _ => p) i + ∑ j : Fin 1, (fun _ => p' - p) j := by
    simp
  have key := signed_sum T (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => Classical.decEq _)
    (instG := fun _ => Classical.decPred _) (instC := fun _ _ => Classical.decPred _)
    (fun C g => Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ))
    (fun π hκ C g hC => QED.GradedProof.VP2.contractionValue_relabelK P Φ D π hκ hC g hmom _ _ _)
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [show (N.factorial : ℂ)⁻¹ * _ = (N.factorial : ℂ)⁻¹ * ((N.factorial : ℂ) *
      ∑ i : Fin (repList T N).length, ((fermionSign ((repList T N).get i).rep : ℤ) : ℂ) *
        Graded.contractionValue P Φ D ((repList T N).get i).rep ((repList T N).get i).grad
          (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β)
          (fun _ => μ)) from congrArg _ (by convert key), ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (repList T N) fun R => ((fermionSign R.rep : ℤ) : ℂ) *
    Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ)

end QED.ChainPilot.Mixed
end
