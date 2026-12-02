/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkClassMain
public import QED.ChainProof.SetCLinkSum

/-!
# Counting the set (d) relabellings

The intrinsic vertex list records the three open vertices and the four vertices
of the cycle starting at the external photon. It recovers the relabelling.
The ordered list of photon partners of the open vertices identifies the representative.
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.Enum
open QED.ChainProof.SetALink (RepA fvt fstep pstep)
open QED.ChainProof.SetCLink (extC)

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- Relabelling preserves the set (d) predicate. -/
theorem isSetD_relabelK (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    {C : Contraction 1 1 κ} (hC : QED.ThreeLoop.IsSetD C) :
    QED.ThreeLoop.IsSetD (relabelK π hκ C) := by
  obtain ⟨hk, a, b, c, u, sa, sb, sc, su, xa, xb, xc, s0a, sab, sbc, sc0, hsep, hcov,
    hsu, t0u, hsa, hsb, hsc, ta, tb, tc, va, vb, vc, hva, hvb, hvc, hca, hcb, hcc⟩ := hC
  have cycle := SetALink.sameCycle_relabelK π hκ C
  refine ⟨fun t => (kind_symm_apply π hκ t).symm.trans (hk _),
    fvMap π hκ a, fvMap π hκ b, fvMap π hκ c, fvMap π hκ u,
    psMap π hκ sa, psMap π hκ sb, psMap π hκ sc, psMap π hκ su,
    psMap π hκ xa, psMap π hκ xb, psMap π hκ xc,
    by simpa [s0a] using relabelK_fst_apply π hκ C (.inl 0),
    by rw [relabelK_fst_inr', sab, extFK_inr], by rw [relabelK_fst_inr', sbc, extFK_inr],
    by rw [relabelK_fst_inr', sc0, extFK_inl],
    fun i h => hsep i ((cycle (.inl i) (.inr u)).1 h), ?_, by simp [hsu],
    by simpa [t0u] using relabelK_snd_apply π hκ C (.inl 0),
    by simp [hsa], by simp [hsb], by simp [hsc], by rw [relabelK_snd_inr', ta, extPK_inr],
    by rw [relabelK_snd_inr', tb, extPK_inr], by rw [relabelK_snd_inr', tc, extPK_inr],
    fvMap π hκ va, fvMap π hκ vb, fvMap π hκ vc, by simp [hva], by simp [hvb], by simp [hvc],
    (cycle (.inr u) (.inr va)).2 hca, (cycle (.inr u) (.inr vb)).2 hcb,
    (cycle (.inr u) (.inr vc)).2 hcc⟩
  intro t
  obtain ⟨t, rfl⟩ := π.surjective t
  simp only [fvMap_val, π.injective.eq_iff]
  rcases hcov t with h | h | h | ⟨v, rfl, hv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨fvMap π hκ v, rfl, (cycle (.inr u) (.inr v)).2 hv⟩))

/-- The three vertices encountered starting at the external fermion. -/
@[expose] def openSD (C : Contraction 1 1 κ) : List (Fin N) :=
  let a := fvt (C.1.1 (.inl 0))
  let b := a.flatMap (fstep C)
  a ++ b ++ b.flatMap (fstep C)

/-- Read the open line and then the closed cycle starting at the external photon vertex. -/
@[expose] def vlistSD (C : Contraction 1 1 κ) : List (Fin N) :=
  let u := extC C
  let v := u.flatMap (fstep C)
  let w := v.flatMap (fstep C)
  openSD C ++ u ++ v ++ w ++ w.flatMap (fstep C)

private theorem openSD_relabelK (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) : openSD (relabelK π hκ C) = (openSD C).map π := by
  have hf := SetALink.flatMap_map_map π (SetALink.fstep_relabelK π hκ C)
  simp only [openSD, SetALink.fvt_relabelK_inl, hf, List.map_append]

private theorem vlistSD_relabelK (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) : vlistSD (relabelK π hκ C) = (vlistSD C).map π := by
  have hf := SetALink.flatMap_map_map π (SetALink.fstep_relabelK π hκ C)
  simp only [vlistSD, openSD_relabelK, SetCLink.extC_relabelK, hf, List.map_append]

private def sigSD (R : RepA N) : List (Fin N) := (openSD R.rep).flatMap (pstep R.rep)

private theorem repsSD_props (R : RepA N) (hR : R ∈ repsSD N) :
    IsOnePI R.rep ∧ QED.ThreeLoop.IsSetD R.rep ∧ Graded.gradedOrder R.kinds R.grad = 7 ∧
      (∀ s, R.grad s ≤ 7) ∧ vlistSD R.rep = List.finRange N := by
  unfold repsSD at hR
  split at hR
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hR
    refine ⟨repSD_isOnePI i, repSD_isSetD i, ?_, fun _ => Nat.zero_le _, ?_⟩
    · exact SetALink.gradedOrder_of_gauge (Equiv.refl (Fin 7)).bijective (fun _ => rfl) 0
    · clear hR
      revert i
      decide +kernel
  · exact (List.not_mem_nil hR).elim

private theorem nodup_sigSD : ((repsSD N).map sigSD).Nodup := by
  unfold repsSD
  split
  · decide +kernel
  · exact List.nodup_nil

/-- Two equal relabelled representatives have the same ordering and relabelling. -/
theorem relabelK_repSD_inj {i j : Fin (repsSD N).length} {π π' : Equiv.Perm (Fin N)}
    (hκ : ∀ t, κ (π t) = ((repsSD N).get i).kinds t)
    (hκ' : ∀ t, κ (π' t) = ((repsSD N).get j).kinds t)
    (h : relabelK π hκ ((repsSD N).get i).rep = relabelK π' hκ' ((repsSD N).get j).rep) :
    i = j ∧ π = π' := by
  have hv := (repsSD_props _ (List.get_mem (repsSD N) i)).2.2.2.2
  have hw := (repsSD_props _ (List.get_mem (repsSD N) j)).2.2.2.2
  have hπ : π = π' := by
    have e := congrArg vlistSD h
    rw [vlistSD_relabelK, vlistSD_relabelK, hv, hw] at e
    apply Equiv.ext
    intro t
    exact List.map_inj_left.mp e t (List.mem_finRange t)
  subst π'
  refine ⟨?_, rfl⟩
  have e := congrArg (fun C : Contraction 1 1 κ => (openSD C).flatMap (pstep C)) h
  simp only [openSD_relabelK, SetALink.flatMap_map_map π (SetALink.pstep_relabelK π hκ _),
    SetALink.flatMap_map_map π (SetALink.pstep_relabelK π hκ' _)] at e
  have hs : sigSD ((repsSD N).get i) = sigSD ((repsSD N).get j) :=
    List.map_injective_iff.mpr π.injective e
  have hi : ((repsSD N).map sigSD).get (i.cast (List.length_map _).symm) =
      sigSD ((repsSD N).get i) := by simp
  have hj : ((repsSD N).map sigSD).get (j.cast (List.length_map _).symm) =
      sigSD ((repsSD N).get j) := by simp
  have he := (List.Nodup.get_inj_iff (nodup_sigSD (N := N))).mp (hi.trans (hs.trans hj.symm))
  exact Fin.ext (by simpa using congrArg Fin.val he)

/-! ### The count -/

/-- **Each orbit has `N!` members.** For every function `G` of the graded contractions with `N`
vertices invariant under relabelling 1PI contractions across kind sequences (at the transported
grading), the sum over the kind sequences, their gradings of graded order `7` with levels in
`0, …, 7`, and their 1PI set (d) contractions of `fermionSign C * G C g` is `N!` times the signed
sum of `G` over the representatives with `N` vertices, at their gradings. The instances are
arbitrary (in particular the classical ones of (G₆)). -/
theorem sum_setD {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction 1 1 κ)}
    {instCF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Graded.CtVertex κ)}
    {instCE : ∀ κ : Fin N → Wick.VertexKind, DecidableEq (Graded.CtVertex κ)}
    {instG : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun g : Graded.Grading κ => Graded.gradedOrder κ g = 7}
    {instC : ∀ (κ : Fin N → Wick.VertexKind),
      DecidablePred fun C : Contraction 1 1 κ => IsOnePI C ∧ QED.ThreeLoop.IsSetD C}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ) (g : Graded.Grading κ), IsOnePI C →
        G (relabelK π hκ C) (gradMap π hκ g) = G C g) :
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (7 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 7),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsSetD C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
      (N.factorial : ℂ) * ∑ i : Fin (repsSD N).length,
        ((fermionSign ((repsSD N).get i).rep : ℤ) : ℂ) *
          G ((repsSD N).get i).rep ((repsSD N).get i).grad := by
  set R : Fin (repsSD N).length → RepA N := fun i => (repsSD N).get i with hRdef
  have hR : ∀ i, R i ∈ repsSD N := fun i => List.get_mem _ _
  set gk : Fin (repsSD N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hgk
  set F : Fin (repsSD N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep (R p.1).grad with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, gk p = κ →
      ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hgk]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (7 + 1)).filter
          (fun g => Graded.gradedOrder κ g = 7),
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
            (fun C => IsOnePI C ∧ QED.ThreeLoop.IsSetD C),
          ((fermionSign C : ℤ) : ℂ) * G C g =
        ∑ p ∈ (Finset.univ : Finset (Fin (repsSD N).length × Equiv.Perm (Fin N))).filter
          (fun p => gk p = κ), F p := by
    intro κ
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun p hp => (⟨gradMap p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).grad,
        relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep⟩ :
          (_ : Graded.Grading κ) × Contraction 1 1 κ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4, -⟩ := repsSD_props _ (hR p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun s => ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have := h4 ((ctMap p.2 (hκ_of (Finset.mem_filter.mp hp).2)).symm s)
        exact Finset.mem_range.mpr (by simp only [gradMap]; omega)
      · rw [SetALink.gradedOrder_gradMap, h3]
      · exact (isOnePI_relabelK_iff _ _ _).mpr h1
      · exact isSetD_relabelK _ _ h2
    · intro p _ q _ hpq
      obtain ⟨h1, h2⟩ := relabelK_repSD_inj _ _ (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)
      exact Prod.ext h1 h2
    · rintro ⟨g, C⟩ hgC
      obtain ⟨hg, hC⟩ := Finset.mem_sigma.mp hgC
      have hg7 := (Finset.mem_filter.mp hg).2
      obtain ⟨h1, hCC⟩ := (Finset.mem_filter.mp hC).2
      obtain ⟨R', hR', π, hκ, rfl, rfl⟩ := exists_rep_setD g hg7 C h1 hCC
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR'
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hgk, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      obtain ⟨h1, -⟩ := repsSD_props _ (hR p.1)
      simp only [hF, fermionSign_relabelK, hG _ _ _ _ h1]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise Finset.univ gk F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl

end QED.ChainProof.SetDLink

end
