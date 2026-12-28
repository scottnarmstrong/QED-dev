/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Sums over tuples as sums over lists without repetition

* `sum_tuple_le`: a sum over all tuples of `M` numbers below `m`, of a function that does not depend
  on the order and vanishes if a number occurs twice, is at most `M!` times the sum over the
  sublists of length `M` of `0, ..., m - 1`.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

/-- The tuple of a list. -/
def tupOf (M : ℕ) (s : List ℕ) (k : Fin M) : ℕ := s.getD k 0

theorem tupOf_injective {M : ℕ} {s : List ℕ} (hs : s.Nodup) (hl : s.length = M) :
    Function.Injective (tupOf M s) := fun a b h => by
  subst hl
  simp only [tupOf, List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at h
  exact Fin.ext ((hs.getElem_inj_iff).1 h)

theorem range_tupOf {M : ℕ} {s : List ℕ} (hl : s.length = M) :
    Set.range (tupOf M s) = {i | i ∈ s} := by
  subst hl
  ext i
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, k.2, by simp [tupOf]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, by simp [tupOf, hk]⟩

/-- Two injective tuples with the same numbers differ by a permutation. -/
theorem exists_perm_of_range_eq {M : ℕ} {p q : Fin M → ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : Set.range q = Set.range p) :
    ∃ σ : Equiv.Perm (Fin M), q = p ∘ σ := by
  let e : Set.range q ≃ Set.range p := Equiv.subtypeEquivRight fun i => by rw [h]
  refine ⟨((Equiv.ofInjective q hq).trans e).trans (Equiv.ofInjective p hp).symm,
    funext fun k => ?_⟩
  exact (congrArg Subtype.val ((Equiv.ofInjective p hp).apply_symm_apply
    (e (Equiv.ofInjective q hq k)))).symm

/-- An injective tuple is a permutation of a sublist of `0, ..., m - 1`. -/
theorem exists_mem_sublistsLen {m M : ℕ} (q : Fin M → Fin m)
    (hq : Function.Injective fun k => (q k : ℕ)) :
    ((List.range m).filter fun i => decide (∃ k, (q k : ℕ) = i)) ∈ (List.range m).sublistsLen M ∧
      ∃ σ : Equiv.Perm (Fin M), (fun k => (q k : ℕ)) =
        tupOf M ((List.range m).filter fun i => decide (∃ k, (q k : ℕ) = i)) ∘ σ := by
  classical
  have hn := (List.nodup_range (n := m)).filter fun i => decide (∃ k, (q k : ℕ) = i)
  have hl : ((List.range m).filter fun i => decide (∃ k, (q k : ℕ) = i)).length = M := by
    rw [← List.toFinset_card_of_nodup hn]
    have h : ((List.range m).filter fun i => decide (∃ k, (q k : ℕ) = i)).toFinset =
        Finset.univ.image fun k => (q k : ℕ) := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun ⟨k, hk⟩ => ⟨hk ▸ (q k).2, k, hk⟩⟩
    rw [h, Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  refine ⟨List.mem_sublistsLen.2 ⟨List.filter_sublist, hl⟩,
    exists_perm_of_range_eq (tupOf_injective hn hl) hq ?_⟩
  rw [range_tupOf hl]
  ext i
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact ⟨fun ⟨k, hk⟩ => ⟨hk ▸ (q k).2, k, hk⟩, fun h => h.2⟩

theorem sum_tuple_le (m M : ℕ) {F : (Fin M → ℕ) → ℝ} (h0 : ∀ q, 0 ≤ F q)
    (hF : ∀ q, ¬ Function.Injective q → F q = 0)
    (hσ : ∀ q (σ : Equiv.Perm (Fin M)), F (q ∘ σ) = F q) :
    ∑ q : Fin M → Fin m, F (fun k => q k) ≤
      M.factorial * (((List.range m).sublistsLen M).map fun s => F (tupOf M s)).sum := by
  classical
  let S := (List.range m).sublistsLen M
  have hS : S.Nodup := List.nodup_sublistsLen M List.nodup_range
  let g (q : Fin M → Fin m) : List ℕ :=
    (List.range m).filter fun i => decide (∃ k, (q k : ℕ) = i)
  have h1 : ∑ q : Fin M → Fin m, F (fun k => q k) =
      ∑ q with Function.Injective fun k => ((q : Fin M → Fin m) k : ℕ), F (fun k => q k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rfl
    · exact hF _ h
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := S.toFinset) (g := g) fun q hq =>
    List.mem_toFinset.2 (exists_mem_sublistsLen q (Finset.mem_filter.1 hq).2).1,
    ← List.sum_toFinset _ hS,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h2 (q : Fin M → Fin m) (hq : Function.Injective fun k => (q k : ℕ)) (h : g q = s) :
      ∃ σ : Equiv.Perm (Fin M), (fun k => (q k : ℕ)) = tupOf M s ∘ σ := by
    rw [← h]
    exact (exists_mem_sublistsLen q hq).2
  have h3 : ∀ q ∈ (Finset.univ.filter fun q : Fin M → Fin m =>
      Function.Injective fun k => (q k : ℕ)).filter fun q => g q = s,
        F (fun k => q k) = F (tupOf M s) := fun q hq => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨σ, h⟩ := h2 q hq.1 hq.2
    rw [h, hσ]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 _)
  have h4 : ((Finset.univ.filter fun q : Fin M → Fin m =>
      Function.Injective fun k => (q k : ℕ)).filter fun q => g q = s).card ≤
        (Finset.univ : Finset (Equiv.Perm (Fin M))).card := by
    have hi : Function.Injective fun (q : Fin M → Fin m) (k : Fin M) => (q k : ℕ) :=
      fun a b h => funext fun k => Fin.ext (congrFun h k)
    rw [← Finset.card_image_of_injective _ hi]
    refine (Finset.card_le_card (t := Finset.univ.image fun σ : Equiv.Perm (Fin M) =>
      tupOf M s ∘ σ) fun q' hq' => ?_).trans Finset.card_image_le
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨σ, h⟩ := h2 q hq.1 hq.2
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, h.symm⟩
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h4
  exact_mod_cast h4

end QED.DimReg.GaussCert
