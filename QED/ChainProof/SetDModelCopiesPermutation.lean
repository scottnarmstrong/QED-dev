/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelCopiesMeasure
public import QED.Integration.SymanzikPositivityClasses
import QED.Integration.SimplexMerge
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Reordering the duplicate parameters

The collapse map equals summation along its representative map.
Barycentric permutation invariance transports joint integrability between
any two row orderings of the same list of duplicated lines.
-/

public section

open MeasureTheory Set
open QED.Integration.Feynman (simplexPoint simplexSet measurableSet_simplexSet)
open QED.Integration.TwoLoop (mergeWeights sum_mul_comp_eq)
open QED.Integration.SimplexMerge

namespace QED.ChainProof.SetDModel

/-- The representative line of every parameter in the ordered copy list. -/
@[expose] def sdModelCopyMap {m : ℕ} (copies : List (Fin (m + 1))) :
    Fin (m + copies.length + 1) → Fin (m + 1) := sdModelAppendCopies id id copies

private theorem copyMap_rep {m : ℕ} (copies : List (Fin (m + 1))) (i : Fin (m + 1)) :
    sdModelCopyMap copies (sdModelRepresentative copies.length i) = i := by
  induction copies with
  | nil => rfl
  | cons j copies ih =>
    change Fin.snoc (α := fun _ => Fin (m + 1)) (sdModelCopyMap copies) j
      (sdModelRepresentative copies.length i).castSucc = i
    rw [Fin.snoc_castSucc, ih]

private theorem collapse_sum_mul {m : ℕ} (copies : List (Fin (m + 1)))
    (z : Fin (m + copies.length + 1) → ℝ) (f : Fin (m + 1) → ℝ) :
    (∑ j, sdModelCollapseCopies copies z j * f j) =
      ∑ k, z k * f (sdModelCopyMap copies k) := by
  induction copies with
  | nil => rfl
  | cons i copies ih =>
    let j := sdModelRepresentative copies.length i
    simp only [sdModelCollapseCopies, ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [sdModelCopyMap, sdModelAppendCopies, Fin.snoc_castSucc, Fin.snoc_last, id_eq]
    change (∑ k, sdModelMerge j z k * f (sdModelCopyMap copies k)) =
      (∑ k, z k.castSucc * f (sdModelCopyMap copies k)) +
        z (Fin.last (m + copies.length + 1)) * f i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (f := fun k => z k.castSucc * f (sdModelCopyMap copies k))
        _ (Finset.mem_univ j)]
    have he : (∑ k ∈ Finset.univ.erase j, sdModelMerge j z k * f (sdModelCopyMap copies k)) =
        ∑ k ∈ Finset.univ.erase j, z k.castSucc * f (sdModelCopyMap copies k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [sdModelMerge, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rfl
    rw [he, sdModelMerge, Function.update_self, show sdModelCopyMap copies j = i from
      copyMap_rep copies i]
    ring

/-- Collapsing the repeated coordinates is exactly the grouped weight sum. -/
theorem sdModel_mergeWeights_copyMap {m : ℕ} (copies : List (Fin (m + 1)))
    (z : Fin (m + copies.length + 1) → ℝ) :
    mergeWeights (sdModelCopyMap copies) z = sdModelCollapseCopies copies z := by
  funext j
  have hh := (sum_mul_comp_eq (sdModelCopyMap copies) z (fun k => if k = j then 1 else 0)).symm
  rw [← collapse_sum_mul copies z (fun k => if k = j then 1 else 0)] at hh
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh

private theorem exists_perm_of_ofFn_perm {n : ℕ} {ι : Type*} [LinearOrder ι]
    {c d : Fin n → ι} (h : (List.ofFn c).Perm (List.ofFn d)) :
    ∃ σ : Equiv.Perm (Fin n), c = d ∘ σ := by
  have hsort : c ∘ Tuple.sort c = d ∘ Tuple.sort d := by
    apply List.ofFn_injective
    exact List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      (Tuple.monotone_sort c).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort d).sortedLE_ofFn.pairwise
      (((Tuple.sort c).ofFn_comp_perm c).trans (h.trans
        (((Tuple.sort d).ofFn_comp_perm d).symm)))
  refine ⟨(Tuple.sort c).symm.trans (Tuple.sort d), ?_⟩
  funext k
  have hh := congrFun hsort ((Tuple.sort c).symm k)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using hh

/-- Joint integrability on a repeated simplex depends only on the line multiplicities. -/
theorem sdModel_integrable_mergeWeights_perm_iff {n m : ℕ} {Y : Type*}
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (c d : Fin (n + 1) → Fin (m + 1))
    (hcd : (List.ofFn c).Perm (List.ofFn d)) (f : (Fin (m + 1) → ℝ) × Y → ℂ) :
    Integrable (fun q : (Fin n → ℝ) × Y => f (mergeWeights c (simplexPoint q.1), q.2))
      ((volume.restrict (simplexSet n)).prod ν) ↔
    Integrable (fun q : (Fin n → ℝ) × Y => f (mergeWeights d (simplexPoint q.1), q.2))
      ((volume.restrict (simplexSet n)).prod ν) := by
  obtain ⟨σ, hc⟩ := exists_perm_of_ofFn_perm hcd
  obtain ⟨ψ, hm, hpre, hψ⟩ := exists_isSimplexPerm σ.symm
  have hmp : MeasurePreserving ψ (volume.restrict (simplexSet n))
      (volume.restrict (simplexSet n)) := by
    simpa only [hpre] using hm.restrict_preimage (measurableSet_simplexSet n)
  let e : (Fin n → ℝ) × Y ≃ᵐ (Fin n → ℝ) × Y := ψ.prodCongr (MeasurableEquiv.refl Y)
  have he : MeasurePreserving e ((volume.restrict (simplexSet n)).prod ν)
      ((volume.restrict (simplexSet n)).prod ν) :=
    hmp.prod (MeasurePreserving.id ν)
  have hmerge (x : Fin n → ℝ) :
      mergeWeights d (simplexPoint (ψ x)) = mergeWeights c (simplexPoint x) := by
    rw [hψ, hc]
    funext j
    rw [mergeWeights, mergeWeights, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv σ.symm _ _ fun k => ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hi := he.integrable_comp_emb e.measurableEmbedding
    (g := fun q : (Fin n → ℝ) × Y => f (mergeWeights d (simplexPoint q.1), q.2))
  have hfun : (fun q : (Fin n → ℝ) × Y => f (mergeWeights d (simplexPoint q.1), q.2)) ∘ e =
      fun q => f (mergeWeights c (simplexPoint q.1), q.2) := by
    funext q
    change f (mergeWeights d (simplexPoint (ψ q.1)), q.2) = _
    rw [hmerge]
  rwa [hfun] at hi

/-- Reordered duplicate parameters merge into the factorial-weighted
simplex, preserving joint absolute integrability. -/
theorem sdModel_integrable_collapsePerm_iff {m : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (copies : List (Fin (m + 1)))
    (c : Fin (m + copies.length + 1) → Fin (m + 1))
    (hcd : (List.ofFn c).Perm (List.ofFn (sdModelCopyMap copies)))
    (f : (Fin (m + 1) → ℝ) × Y → ℂ) (hf : Measurable f) :
    Integrable (fun q : (Fin (m + copies.length) → ℝ) × Y =>
      f (mergeWeights c (simplexPoint q.1), q.2))
      ((volume.restrict (simplexSet (m + copies.length))).prod ν) ↔
    Integrable (fun q : (Fin m → ℝ) × Y =>
      sdModelWeight (fun i => copies.count i + 1) (simplexPoint q.1) *
        f (simplexPoint q.1, q.2)) ((volume.restrict (simplexSet m)).prod ν) := by
  let d := sdModelCopyMap copies
  have hh := sdModel_integrable_mergeWeights_perm_iff (ν := ν) c d hcd f
  simp only [d, sdModel_mergeWeights_copyMap] at hh
  exact hh.trans (sdModel_integrable_collapseCopies_iff copies f hf)

private theorem appendCopies_zero {m : ℕ} (copies : List (Fin (m + 1)))
    (j : Fin (m + copies.length + 1)) : sdModelAppendCopies 0 0 copies j = (0 : ℕ) := by
  induction copies with
  | nil => rfl
  | cons i l ih =>
    induction j using Fin.lastCases with
    | last => simp only [sdModelAppendCopies, Fin.snoc_last, Pi.zero_apply]
    | cast j => simp only [sdModelAppendCopies, Fin.snoc_castSucc, ih j]

/-- Reordered duplicate parameters merge into the same weighted simplex
integral. -/
theorem sdModel_integral_simplex_collapsePerm {m : ℕ} (copies : List (Fin (m + 1)))
    (c : Fin (m + copies.length + 1) → Fin (m + 1))
    (hcd : (List.ofFn c).Perm (List.ofFn (sdModelCopyMap copies)))
    (f : (Fin (m + 1) → ℝ) → ℂ) (hf : Measurable f) :
    (∫ x in simplexSet (m + copies.length), f (mergeWeights c (simplexPoint x))) =
      ∫ x in simplexSet m, sdModelWeight (fun i => copies.count i + 1) (simplexPoint x) *
        f (simplexPoint x) := by
  let d := sdModelCopyMap copies
  obtain ⟨σ, hc⟩ := exists_perm_of_ofFn_perm hcd
  have hh (z : Fin (m + copies.length + 1) → ℝ) :
      mergeWeights d (z ∘ σ.symm) = mergeWeights c z := by
    funext j
    rw [show c = d ∘ σ from hc, mergeWeights, mergeWeights,
      Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv σ.symm _ _ fun k => ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hI := integral_simplex_comp_perm σ.symm (fun z => f (mergeWeights d z))
  simp only [hh] at hI
  rw [hI]
  simp only [d, sdModel_mergeWeights_copyMap]
  have h := sdModel_integral_simplex_collapseCopies copies 0 f hf
  have hW (x : Fin (m + copies.length) → ℝ) :
      sdModelWeight (fun j => sdModelAppendCopies 0 0 copies j + 1) (simplexPoint x) = 1 := by
    simp [sdModelWeight, appendCopies_zero]
  simpa only [hW, one_mul, Pi.zero_apply, zero_add] using h

end QED.ChainProof.SetDModel
