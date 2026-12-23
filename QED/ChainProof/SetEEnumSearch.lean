/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumReps

/-!
# Set (e) enumeration: the finite search

A contraction all of whose vertices are on the open line becomes, after renumbering along the line,
the standard fermion pairing with a perfect matching of the photon fields
(`SetCLink.stdContractions κ N false`). Its kinds form a word without `photonCt` whose orders sum to
at most `7`; these words are listed by `seWords`. For each vertex number `N ≤ 7` the kernel
checks that every 1PI member of the list is a representative in `repsE N`, up to reversing the
numbering (`seSearch_of_le`).
-/

@[expose] public section

namespace QED.ChainProof.SetEEnum

open QED.WickModel QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.ChainProof.SetCLink

/-- The words of `N` kinds other than `photonCt` whose orders sum to at most `b`. -/
def seWords : (N : ℕ) → ℕ → List (Fin N → Wick.VertexKind)
  | 0, _ => [Fin.elim0]
  | N + 1, b => [Wick.VertexKind.gauge, .gaugeCt, .fermionCt].flatMap fun k =>
      if k.order ≤ b then (seWords N (b - k.order)).map fun w => Fin.cons k w else []

theorem mem_seWords : ∀ {N : ℕ} {b : ℕ} (ℓ : Fin N → Wick.VertexKind),
    (∀ t, ℓ t ≠ .photonCt) → ∑ t, (ℓ t).order ≤ b → ℓ ∈ seWords N b
  | 0, _, ℓ, _, _ => by
    rw [seWords, List.mem_singleton]
    exact funext fun t => t.elim0
  | N + 1, b, ℓ, h, hb => by
    rw [Fin.sum_univ_succ] at hb
    have hk : ℓ 0 ∈ [Wick.VertexKind.gauge, .gaugeCt, .fermionCt] := by
      have := h 0
      revert this
      cases ℓ 0 <;> simp
    refine List.mem_flatMap.mpr ⟨ℓ 0, hk, ?_⟩
    rw [ite_eq_left (by omega)]
    refine List.mem_map.mpr ⟨fun t => ℓ t.succ, mem_seWords _ (fun t => h _) (by omega), ?_⟩
    exact Fin.cons_self_tail ℓ

/-- The search with `N` vertices. A word of orders summing to less than `7` has a counterterm
vertex, which carries the missing level. -/
def SeSearch (N : ℕ) : Prop :=
  ∀ ℓ ∈ seWords N 7, (∑ t, (ℓ t).order = 7 ∨ ∃ t, ℓ t ≠ .gauge) →
    ∀ C ∈ stdContractions ℓ N false, IsOnePI C →
      ∃ R ∈ repsE N, ∃ ρ ∈ [Fin.revPerm, (1 : Equiv.Perm (Fin N))],
        ∃ h : (∀ t, ℓ (ρ t) = R.kinds t), C = relabelK ρ h R.rep

theorem seSearch0 : SeSearch 0 := by unfold SeSearch; decide +kernel

theorem seSearch1 : SeSearch 1 := by unfold SeSearch; decide +kernel

theorem seSearch2 : SeSearch 2 := by unfold SeSearch; decide +kernel

theorem seSearch3 : SeSearch 3 := by unfold SeSearch; decide +kernel

theorem seSearch4 : SeSearch 4 := by unfold SeSearch; decide +kernel

theorem seSearch5 : SeSearch 5 := by unfold SeSearch; decide +kernel

theorem seSearch6 : SeSearch 6 := by unfold SeSearch; decide +kernel

theorem seSearch7 : SeSearch 7 := by unfold SeSearch; decide +kernel

/-- **The search**, for every vertex number `N ≤ 7`. -/
theorem seSearch_of_le {N : ℕ} (hN : N ≤ 7) : SeSearch N := by
  interval_cases N
  exacts [seSearch0, seSearch1, seSearch2, seSearch3, seSearch4, seSearch5, seSearch6, seSearch7]

end QED.ChainProof.SetEEnum

end
