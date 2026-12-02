/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Sector coverage in logarithmic Feynman-parameter coordinates -/

public section

namespace QED.ChainProof.SetDWard

/-- At each node subtract a minimal coordinate from the other marked coordinates. -/
inductive SdPhotonSector (N : ℕ) (D : Type)
  | leaf (data : D)
  | split (indices : List (Fin N)) (branches : Fin N → SdPhotonSector N D)

/-- The columns of the original weight vectors after a sector substitution. -/
abbrev SdSectorRays (N : ℕ) := Fin N → Fin N → ℕ

/-- Replace the chosen column by the sum of those in the split. -/
@[expose] def sdSectorSubstitute {N : ℕ} (indices : List (Fin N)) (j : Fin N)
    (A : SdSectorRays N) : SdSectorRays N :=
  fun k i => if k = j then ∑ l ∈ indices.toFinset, A l i else A k i

/-- Compute the result of the same leaf test on every branch. -/
@[expose] def SdPhotonSector.check {N : ℕ} {D : Type} (test : SdSectorRays N → D → Bool) :
    SdPhotonSector N D → SdSectorRays N → Bool
  | .leaf d, A => test A d
  | .split indices branches, A =>
    !indices.isEmpty && indices.all (fun j =>
      (branches j).check test (sdSectorSubstitute indices j A))

/-- The nonnegative weight coordinates before a sector substitution. -/
@[expose] def sdSectorWeight {N : ℕ} (A : SdSectorRays N)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k, x k * (A k i : ℝ)

private theorem sd_sectorSubstitute_eq {N : ℕ} (indices : List (Fin N)) (j : Fin N)
    (hj : j ∈ indices.toFinset) (A : SdSectorRays N) (x : Fin N → ℝ) :
    let x' (k : Fin N) :=
      if k ∈ indices.toFinset.erase j then x k - x j else x k
    sdSectorWeight (sdSectorSubstitute indices j A) x' = sdSectorWeight A x := by
  intro x'
  funext i
  let S := indices.toFinset
  have hjS : j ∈ S := hj
  let B (k : Fin N) := (A k i : ℝ)
  have he (k : Fin N) (hk : k ∈ Finset.univ.erase j) :
      x' k * (sdSectorSubstitute indices j A k i : ℝ) =
        x k * B k - if k ∈ S.erase j then x j * B k else 0 := by
    have hne := (Finset.mem_erase.mp hk).1
    by_cases h : k ∈ S.erase j <;>
      simp only [sdSectorSubstitute, x', S, ite_eq_right hne, h, ↓reduceIte, B] <;> ring
  have hj' : x' j = x j := by simp [x']
  have hf : (↑(sdSectorSubstitute indices j A j i) : ℝ) = ∑ k ∈ S, B k := by
    simp [sdSectorSubstitute, B, S]
  simp only [sdSectorWeight]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun k => x k * (A k i : ℝ)) (Finset.mem_univ j),
    hj', hf, Finset.sum_congr rfl he, Finset.sum_sub_distrib]
  have hsubset : S.erase j ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
  have hfilt : (Finset.univ.erase j).filter (· ∈ S.erase j) = S.erase j := by
    ext k
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => hsubset h
  rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum,
    ← Finset.sum_erase_add _ _ hjS]
  change _ - x j * (∑ k ∈ S.erase j, B k) +
      x j * ((∑ k ∈ S.erase j, B k) + B j) = _ + x j * B j
  ring

/-- A passed check supplies a leaf whose cone contains every input with
nonnegative weight coordinates. -/
theorem sd_photonSector_cover {N : ℕ} {D : Type} (test : SdSectorRays N → D → Bool)
    (tree : SdPhotonSector N D) (A : SdSectorRays N) (x : Fin N → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : tree.check test A = true) :
    ∃ B y d, test B d = true ∧ (∀ j, 0 ≤ y j) ∧ sdSectorWeight B y = sdSectorWeight A x := by
  induction tree generalizing A x with
  | leaf d => exact ⟨A, x, d, h, hx, rfl⟩
  | split indices branches ih =>
    simp only [SdPhotonSector.check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    have hS : indices.toFinset.Nonempty := by
      cases indices with
      | nil => cases h.1
      | cons j js => exact ⟨j, by simp⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ x hS
    let x' (k : Fin N) :=
      if k ∈ indices.toFinset.erase j then x k - x j else x k
    have hpos (k : Fin N) : 0 ≤ x' k := by
      by_cases hk : k ∈ indices.toFinset.erase j
      · exact le_trans (sub_nonneg.mpr (hjmin k (Finset.mem_of_mem_erase hk)))
          (le_of_eq (ite_eq_left hk).symm)
      · simpa only [x', ite_eq_right hk] using hx k
    obtain ⟨B, y, d, hb, hy, he⟩ := ih j (sdSectorSubstitute indices j A) x' hpos
      (h.2 j (List.mem_toFinset.mp hj))
    exact ⟨B, y, d, hb, hy, he.trans (sd_sectorSubstitute_eq indices j hj A x)⟩

end QED.ChainProof.SetDWard

end
