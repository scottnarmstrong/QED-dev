/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.Roster.CampaignDecode
public import QED.GradedProof.VP2WeightsRelabel
public import QED.Frozen.Graded.SelectedPart

/-!
# The exact signed sum attached to a table with a rooted external field

The finite sum proof follows MixSum.lean. The uniqueness argument uses the
complete rooted invariant and works on any selected subset of the table.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Orbit

structure Sample (nf na N : ℕ) where
  kinds : Fin N → Wick.VertexKind
  rep : Contraction nf na kinds
  grad : Graded.Grading kinds

variable {nf na K N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

def code (r : Sample nf na N) := signature r.rep r.grad

structure ListAt (nf na K : ℕ) where
  rows : ∀ N, List (Sample nf na N)
  valid : ∀ {N} (r : Sample nf na N), r ∈ rows N →
    IsOnePI r.rep ∧ Graded.gradedOrder r.kinds r.grad = K ∧ (∀ t, r.grad t ≤ K)
  distinct : ∀ N, ((rows N).map code).Nodup

namespace ListAt
variable (T : ListAt nf na K)

def selected {N} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ)
    (g : Graded.Grading κ) :=
  ∃ E ∈ T.rows N, ∃ π : Equiv.Perm (Fin N), ∃ h : ∀ t, κ (π t) = E.kinds t,
    C = relabelK π h E.rep ∧ g = gradMap π h E.grad

theorem selected_relabel {R : Sample nf na N} (hr : R ∈ T.rows N) (π : Equiv.Perm (Fin N))
    (h : ∀ t, κ (π t) = R.kinds t) :
    T.selected (relabelK π h R.rep) (gradMap π h R.grad) :=
  ⟨R,hr,π,h,rfl,rfl⟩

variable [Rooted nf na]

theorem unique_list {i j : Fin (T.rows N).length} {π π' : Equiv.Perm (Fin N)}
    (h : ∀ t, κ (π t) = ((T.rows N).get i).kinds t)
    (h' : ∀ t, κ (π' t) = ((T.rows N).get j).kinds t)
    (hc : relabelK π h ((T.rows N).get i).rep = relabelK π' h' ((T.rows N).get j).rep)
    (hg : gradMap π h ((T.rows N).get i).grad = gradMap π' h' ((T.rows N).get j).grad) :
    i = j ∧ π = π' := by
  have ht := T.distinct N
  have hi (k : Fin (T.rows N).length) :
      ((T.rows N).map code).get (k.cast (List.length_map _).symm) =
      code ((T.rows N).get k) := by simp
  have he : code ((T.rows N).get i) = code ((T.rows N).get j) := by
    rw [code,code,← signature_relabel π h,← signature_relabel π' h',hc,hg]
  have hk := (List.Nodup.get_inj_iff ht).mp ((hi i).trans (he.trans (hi j).symm))
  have hij : i = j := Fin.ext (by simpa using congrArg Fin.val hk)
  subst j
  exact ⟨rfl,free (T.valid _ (List.get_mem _ i)).1 h h' hc⟩

theorem signed_sum {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction nf na κ)}
    {instCF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Graded.CtVertex κ)}
    {instCE : ∀ κ : Fin N → Wick.VertexKind, DecidableEq (Graded.CtVertex κ)}
    {instG : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun g : Graded.Grading κ => Graded.gradedOrder κ g = K}
    {instC : ∀ (κ : Fin N → Wick.VertexKind) (g : Graded.Grading κ),
      DecidablePred fun C : Contraction nf na κ => T.selected C g}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Graded.Grading κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction nf na κ) (g : Graded.Grading κ), IsOnePI C →
        G (relabelK π hκ C) (gradMap π hκ g) = G C g) :
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (K + 1)).filter
          (fun g => Graded.gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter
            (fun C => T.selected C g),
          ((fermionSign C : ℤ) : ℂ) * G C g =
      (N.factorial : ℂ) * ∑ i : Fin (T.rows N).length,
        ((fermionSign ((T.rows N).get i).rep : ℤ) : ℂ) *
          G ((T.rows N).get i).rep ((T.rows N).get i).grad := by
  set R : Fin (T.rows N).length → Sample nf na N := fun i => (T.rows N).get i with hRdef
  have hR : ∀ i, R i ∈ T.rows N := fun i => List.get_mem _ _
  set gk : Fin (T.rows N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hgk
  set F : Fin (T.rows N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep (R p.1).grad with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, gk p = κ →
      ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hgk]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (K + 1)).filter
          (fun g => Graded.gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter
            (fun C => T.selected C g),
          ((fermionSign C : ℤ) : ℂ) * G C g =
        ∑ p ∈ (Finset.univ : Finset (Fin (T.rows N).length × Equiv.Perm (Fin N))).filter
          (fun p => gk p = κ), F p := by
    intro κ
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p hp => (⟨gradMap p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).grad,
        relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep⟩ :
          (_ : Graded.Grading κ) × Contraction nf na κ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := T.valid _ (hR p.1)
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
      have hex : ∃ R' ∈ T.rows N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = R'.kinds t,
          C = relabelK π hκ R'.rep ∧ g = gradMap π hκ R'.grad := by
        exact (Finset.mem_filter.mp hC).2
      obtain ⟨R',hr,π,hκ,rfl,rfl⟩ := hex
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hgk, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      obtain ⟨h1, -⟩ := T.valid _ (hR p.1)
      simp only [hF, fermionSign_relabelK, hG _ _ _ _ h1]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise Finset.univ gk F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl


theorem formula (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.selectedPart P Φ D nf na T.selected K pOut pIn kIn αOut βIn μ =
      ∑ N ∈ Finset.range (K + 1),
        ((T.rows N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad pOut pIn kIn αOut βIn μ).sum := by
  unfold Graded.selectedPart
  refine Finset.sum_congr rfl fun N _ => ?_
  have key := signed_sum T (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => Classical.decEq _)
    (instG := fun _ => Classical.decPred _) (instC := fun _ _ => Classical.decPred _)
    (fun C g => Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ)
    (fun π hκ C g hC => QED.GradedProof.VP2.contractionValue_relabelK P Φ D π hκ hC g hmom _ _ _)
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [show (N.factorial : ℂ)⁻¹ * _ = (N.factorial : ℂ)⁻¹ * ((N.factorial : ℂ) *
      ∑ i : Fin (T.rows N).length, ((fermionSign ((T.rows N).get i).rep : ℤ) : ℂ) *
        Graded.contractionValue P Φ D ((T.rows N).get i).rep ((T.rows N).get i).grad
          pOut pIn kIn αOut βIn μ) from congrArg _ (by convert key), ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (T.rows N) fun R => ((fermionSign R.rep : ℤ) : ℂ) *
    Graded.contractionValue P Φ D R.rep R.grad pOut pIn kIn αOut βIn μ

end ListAt
end QED.OrderNine.Campaign.Orbit
end
