/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8BasisConv
public import QED.DimReg.ThreeLoopVal8MellinActive
import Mathlib.Logic.Equiv.Fintype

/-!
# Active coordinate data for the symmetry certificate

Active coordinates are identified by their positive exponents. A relabelling
determines a permutation of all nine coordinates, and each set of active
coordinates can be placed first in an ordering of the first eight variables.
-/

@[expose] public section

open Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD.SetDCertFull

private theorem eq_of_getD {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- A permutation entry is a permutation of the nine coordinates. -/
theorem sdSyms_exists_perm8 {e : List ℕ × List ℤ × List ℤ} (he : e ∈ sdSyms) :
    ∃ σ : Equiv.Perm (Fin 9), ∀ i : Fin 9, (σ i).val = e.1.getD i 0 := by
  have H := List.all_eq_true.mp sdSyms_face8_check e he
  simp only [sdSymFace8Ok, Bool.and_eq_true, decide_eq_true_eq] at H
  have hσ := H.1.1.1
  have hl : e.1.length = 9 := by simpa only [List.length_range] using hσ.length_eq
  have hn := hσ.nodup_iff.mpr (List.nodup_range)
  let a (i : Fin 9) : Fin 9 :=
    ⟨e.1.getD i 0, by
      have hi : i.val < e.1.length := by rw [hl]; exact i.isLt
      rw [eq_of_getD _ _ _ hi]
      exact List.mem_range.mp (hσ.mem_iff.mp (List.getElem_mem hi))⟩
  have ha : Function.Injective a := by
    intro i j h
    have hi : i.val < e.1.length := by rw [hl]; exact i.isLt
    have hj : j.val < e.1.length := by rw [hl]; exact j.isLt
    have h' := congrArg Fin.val h
    change e.1.getD i 0 = e.1.getD j 0 at h'
    rw [eq_of_getD _ _ _ hi, eq_of_getD _ _ _ hj] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h')
  classical
  exact ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha), fun _ => rfl⟩

theorem toVec_permLabel8 (σ : Equiv.Perm (Fin 9)) (s : List ℕ) (n : List ℤ)
    (hs : s.length = 9) (he : ∀ i : Fin 9, (σ i).val = s.getD i 0) :
    toVec 9 (permLabel s n) = toVec 9 n ∘ σ := by
  funext i
  have hi : i.val < s.length := by rw [hs]; exact i.isLt
  have hm : i.val < (permLabel s n).length := by simpa [permLabel] using hi
  simp only [toVec, Function.comp_apply, he, eq_of_getD _ _ _ hi, eq_of_getD _ _ _ hm]
  simp only [permLabel, List.getElem_map]

theorem sdSyms_permLength8 {e : List ℕ × List ℤ × List ℤ} (he : e ∈ sdSyms) :
    e.1.length = 9 := by
  have H := List.all_eq_true.mp sdSyms_face8_check e he
  simp only [sdSymFace8Ok, Bool.and_eq_true, decide_eq_true_eq] at H
  simpa only [List.length_range] using H.1.1.1.length_eq

/-- The labels have no negative power below minus one and at most one negative slot. -/
theorem sdSyms_negOrder8 :
    ∀ e ∈ sdSyms, (∀ i : Fin 9, -1 ≤ e.2.1.getD i 0) ∧
      ∃ b : Option (Fin 9), ∀ i : Fin 9, e.2.1.getD i 0 = -1 ↔ b = some i := by
  decide +kernel

/-- Extend an ordered list of active coordinates to an ordering of all the coordinates. -/
theorem exists_equiv_mellinActiveEmb {M N : ℕ} (g : Fin M ↪ Fin N) :
    ∃ (K : ℕ) (σ : Fin (M + K) ≃ Fin N), g = mellinActiveEmb K σ.toEmbedding := by
  classical
  have hM : M ≤ N := by simpa using Fintype.card_le_of_injective g g.injective
  let K := N - M
  have hK : M + K = N := by unfold K; omega
  let a := Fin.castLEEmb hM
  let e : Set.range a ≃ Set.range g :=
    (Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective g g.injective)
  let σ := (finCongr hK).trans e.extendSubtype
  refine ⟨K, σ, ?_⟩
  apply Function.Embedding.ext
  intro i
  change g i = e.extendSubtype (a i)
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change g i = ((Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective g g.injective)
    (Equiv.ofInjective a a.injective i)).val
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Order the positive-label coordinates first among the first eight coordinates. -/
theorem exists_equiv_mellinActiveEmb8 {M : ℕ} (g : Fin M ↪ Fin 9)
    (hg : ∀ i, g i ≠ 8) :
    ∃ (K : ℕ) (σ : Fin (M + K) ≃ Fin 8),
      g = mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb) := by
  let g' (i : Fin M) : Fin 8 :=
    ⟨(g i).val, by
      have h := (g i).isLt
      have hi : (g i).val ≠ 8 := fun he => hg i (Fin.ext he)
      omega⟩
  have hg' (i : Fin M) : (g' i).castSucc = g i := Fin.ext rfl
  have hgi : Function.Injective g' := by
    intro i j h
    exact g.injective ((hg' i).symm.trans ((congrArg Fin.castSucc h).trans (hg' j)))
  obtain ⟨K, σ, hσ⟩ := exists_equiv_mellinActiveEmb (⟨g', hgi⟩ : Fin M ↪ Fin 8)
  refine ⟨K, σ, ?_⟩
  apply Function.Embedding.ext
  intro i
  exact (hg' i).symm.trans (congrArg Fin.castSucc (congrArg (fun f => f i) hσ))

/-- The linear-monomial data give the analytic lower bounds in the inactive variables. -/
theorem face8_linear_witness (n : List ℤ) (hn : face8HasLinearTerms n = true)
    {M : ℕ} (g : Fin M ↪ Fin 9) (hg : ∀ j, j ∈ Set.range g ↔ 0 < n.getD j 0) :
    ∀ j ∉ Set.range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0 := by
  have hpos : ∀ t ∈ lpPolyLit, 0 < t.2 := by decide +kernel
  intro j hj
  have h := List.all_eq_true.mp hn j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨t, ht, h1, h0⟩ := h.resolve_left (mt (hg j).2 hj)
  refine ⟨t, lpPoly_eq_lit ▸ ht, hpos t ht, h1, fun i hi hij => ?_⟩
  have H := h0 i.val (List.mem_range.mpr i.isLt)
  exact (H.resolve_left (fun h => hij (Fin.ext h))).resolve_left (mt (hg i).2 hi)

end QED.ThreeLoopD.SetDCertFull
