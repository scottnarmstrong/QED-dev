/-
Portions adapted from QED/ChainProof/SetEEnumMain.lean
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.OpenLine.OpenIrreducible

/-! # Canonical representatives for the open selection at any positive graded order -/

@[expose] public section
namespace QED.OpenCatalogue

open WickModel TwoLoop.Relabel ChainProof GradedProof.VP2
open ChainProof.Enum ChainProof.SetCLink ChainProof.SetEEnum

variable {N K : ℕ} {κ : Fin N → Wick.VertexKind}

theorem pos_N {g : Graded.Grading κ} (hg : Graded.gradedOrder κ g = K) (hK : 0 < K) :
    0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl|h
  · rw [← sum_cost] at hg
    exact False.elim ((Nat.ne_of_gt hK) (by simpa using hg.symm))
  exact h

theorem entry_props (hK : 0 < K) (R : RepC N) (hr : R ∈ entries K N) :
    IsOnePI R.rep ∧ (∀ t, t ∈ seLine R.rep) ∧ Graded.gradedOrder R.kinds R.grad = K ∧
    (∀ i, R.grad i ≤ K) ∧ (seLine R.rep).map Fin.val = List.range' 0 N := by
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨C,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨hp,hs⟩ := (mem_codes _).mp hw
  have hg := valid_grade hp hs
  have hN := pos_N hg hK
  obtain ⟨hstd,hcover⟩ := std_of_mem (kind_ne w) hN hc
  refine ⟨(irreducible (kind_ne w) hN hstd).mpr hcover,
    all_on_line (kind_ne w) hstd,hg,?_,line (kind_ne w) hstd⟩
  intro i
  have he : w i.1 ≤ K := (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i.1)).trans_eq hs
  change w i.1 / 2 - 1 ≤ K
  omega

theorem encode (w : Fin N → ℕ) (g : Graded.Grading κ)
    (he : w = cost g) (hk : kinds w = κ) (hg : Graded.gradedOrder κ g = K)
    {C : Contraction 1 1 κ} (hc : C ∈ standard κ) : (⟨κ,C,g⟩ : RepC N) ∈ entries K N := by
  subst κ
  have hp : ∀ t, 0 < w t := fun t => he.symm ▸ positive g t
  have hs : ∑ i, w i = K := by rw [he,sum_cost,hg]
  have hev : grad w = g := determined ((cost_grad hp).trans he)
  exact List.mem_flatMap.mpr ⟨w,(mem_codes _).mpr ⟨hp,hs⟩,
    List.mem_map.mpr ⟨C,hc,by rw [← hev]; rfl⟩⟩

theorem back {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
    (h : ∀ t, κ' (π t) = κ t) (hi : ∀ t, κ (π.symm t) = κ' t) (C : Contraction 1 1 κ) :
    relabelK π.symm hi (relabelK π h C) = C := by
  have he : ∀ t, κ ((π.symm * π) t) = κ t := fun t => by simp
  rw [relabelK_trans _ _ _ _ he,relabelK_self _ (fun t => by simp)]

theorem complete (hK : 0 < K) (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = K)
    {C : Contraction 1 1 κ} (h1 : IsOnePI C) (hC : ThreeLoop.IsOpenLineOnly C) :
    ∃ R ∈ entries K N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = R.kinds t,
      C = relabelK π hκ R.rep ∧ g = gradMap π hκ R.grad := by
  have hN := pos_N hg hK
  obtain ⟨L, ov, hol⟩ := exists_openLine hN C
  have hb := bijective_ext (k := 0) ov (fun _ => ⟨0, hN⟩) hol.inj
    (fun i j hi hj _ => by omega) (fun i j hi hj => by omega)
    (fun t => by
      obtain ⟨v, rfl, hv⟩ := hC t
      obtain ⟨i, hi, e⟩ := hol.cover v hv
      exact Or.inl ⟨i, hi, e⟩)
  have hLN : L = N := by simpa using Fintype.card_of_bijective hb
  subst hLN
  let π : Equiv.Perm (Fin L) := Equiv.ofBijective _ hb
  have hπ : ∀ a : Fin L, a.val < L → π a = ov a.val := fun a ha => by
    show (if a.val < L then ov a.val else _) = ov a.val
    rw [ite_eq_left ha]
  let ℓ : Fin L → Wick.VertexKind := fun i => κ (π i)
  have hℓ : ∀ i, ℓ i ≠ .photonCt := fun i => by
    obtain ⟨v, hv, -⟩ := hC (π i)
    show κ (π i) ≠ _
    rw [← hv]
    exact v.2
  have h' : ∀ t, ℓ (π.symm t) = κ t := fun t => by simp [ℓ]
  have hstd : Std (relabelK π.symm h' C) := by
    refine std_of_agree π h' C L false fun z => ?_
    rcases z with i | ⟨j, hj⟩
    · rw [Subsingleton.elim i 0]
      exact agree_inl π h' hol hπ false
    · exact agree_open π h' hol hπ le_rfl false j hj j.isLt
  have hs : relabelK π.symm h' C ∈ standard ℓ := List.mem_filter.mpr
    ⟨mem_stdContractions _ _ _ hstd,decide_eq_true
      (seCovered_of_isOnePI hstd ((isOnePI_relabelK_iff _ _ _).mpr h1))⟩
  let g' := gradMap π.symm h' g
  have hg' : Graded.gradedOrder ℓ g' = K :=
    (SetALink.gradedOrder_gradMap _ _ _).trans hg
  have hπ' : ∀ i, κ (π i) = ℓ i := fun _ => rfl
  refine ⟨⟨ℓ,_,g'⟩,encode _ g' rfl (kind_cost hℓ g') hg' hs,π,hπ',?_,?_⟩
  · exact (back π.symm h' hπ' C).symm
  apply determined
  funext t
  obtain ⟨j,rfl⟩ := π.surjective t
  exact (cost_map π hπ' g' j |>.trans (by
    simpa using cost_map π.symm h' g (π j))).symm

theorem same {R T : RepC N} (π : Equiv.Perm (Fin N))
    (h : ∀ t, κ (π t) = R.kinds t) (h' : ∀ t, κ (π t) = T.kinds t)
    (hc : relabelK π h R.rep = relabelK π h' T.rep)
    (hg : gradMap π h R.grad = gradMap π h' T.grad) : R = T := by
  rcases R with ⟨k,c,g⟩
  rcases T with ⟨k',c',g'⟩
  have he : k=k' := funext fun t => (h t).symm.trans (h' t)
  subst k'
  have hi : ∀ t, k (π.symm t) = κ t := fun t =>
    (h (π.symm t)).symm.trans (by simp)
  have hcc : c=c' := (back π h hi c).symm.trans
    ((congrArg (relabelK π.symm hi) hc).trans (back π h hi c'))
  have hgg : g=g' := determined (funext fun t => (cost_map π h g t).symm.trans
    ((congrArg (fun q => cost q (π t)) hg).trans (cost_map π h g' t)))
  rw [hcc,hgg]

theorem unique (hK : 0 < K) {i j : Fin (entries K N).length} {π π' : Equiv.Perm (Fin N)}
    (h : ∀ t, κ (π t) = ((entries K N).get i).kinds t)
    (h' : ∀ t, κ (π' t) = ((entries K N).get j).kinds t)
    (hc : relabelK π h ((entries K N).get i).rep = relabelK π' h' ((entries K N).get j).rep)
    (hg : gradMap π h ((entries K N).get i).grad = gradMap π' h' ((entries K N).get j).grad) :
    i = j ∧ π = π' := by
  have hu := entry_props hK _ (List.get_mem (entries K N) i)
  have hv := entry_props hK _ (List.get_mem (entries K N) j)
  have he := congrArg seLine hc
  rw [seLine_relabelK,seLine_relabelK] at he
  have hl := List.map_injective_iff.mpr (Fin.val_injective (n := N))
    (hu.2.2.2.2.trans hv.2.2.2.2.symm)
  rw [← hl] at he
  have e : π = π' := Equiv.ext fun t => List.map_inj_left.mp he t (hu.2.1 t)
  subst π'
  exact ⟨List.nodup_iff_injective_get.mp (nodup_entries _ _) (same π h h' hc hg),rfl⟩

end QED.OpenCatalogue
end
