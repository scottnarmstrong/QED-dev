/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumReps
import QED.TotalProof.CoverCuts

/-!
# Set (e) enumeration: the finite search

A contraction all of whose vertices are on the open line becomes, after renumbering along the line,
the standard fermion pairing with a perfect matching of the photon fields
(`SetCLink.stdContractions κ N false`). Its kinds form a word without `photonCt` whose orders sum to
at most `7`; for `N ≤ 5` these words are listed by `seWords`, and for `N = 6, 7` they are read
off from the orders.

If it is 1PI, every cut of the line between consecutive vertices is crossed by a photon, since only
one fermion line crosses it (`seCovered_of_isOnePI`). This condition `SeCovered` is cheap to
evaluate. For each vertex number `N ≤ 7` the kernel checks that every member of the list satisfying
it is a representative in `repsE N`, up to reversing the numbering (`seSearch_of_le`).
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

/-- Some photon runs from a vertex up to `t` to a vertex after `t`. -/
def seCross {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (t : Fin N) : Prop :=
  ∃ s : Wick.PhotonSlot κ, s.1 ≤ t ∧
    Sum.elim (fun _ => false) (fun s' => decide (t < s'.1)) (C.1.2 (.inr s)) = true

/-- Every cut of the open line is crossed by a photon. -/
def SeCovered {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) : Prop :=
  ∀ t : Fin N, t.val + 1 < N → seCross C t

instance {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (t : Fin N) :
    Decidable (seCross C t) := by unfold seCross; infer_instance

instance {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) :
    Decidable (SeCovered C) := by unfold SeCovered; infer_instance

/-- In standard form a fermion line runs between consecutive vertices. -/
theorem val_of_stdNext {N : ℕ} {κ : Fin N → Wick.VertexKind} {v w : Wick.FermionVertex κ}
    (h : SetCLink.stdNext κ N false (.inr v) = .inr w) : w.1.val = v.1.val + 1 := by
  have hv := v.1.isLt
  simp only [SetCLink.stdNext, toFN] at h
  split_ifs at h with h1 h2 h3
  all_goals first
    | omega
    | (have e := congrArg (fun u : Wick.FermionVertex κ => u.1.val) (Sum.inr_injective h)
       exact e.symm)

/-- A photon joining the two sides of the cut after `t` crosses it. -/
theorem seCross_of_pair {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {t : Fin N}
    {a b : Wick.PhotonSlot κ} (h : C.1.2 (.inr a) = .inr b) (hab : ¬ (a.1 ≤ t ↔ b.1 ≤ t)) :
    seCross C t := by
  by_cases ha : a.1 ≤ t
  · refine ⟨a, ha, ?_⟩
    have hb : ¬ b.1 ≤ t := fun hb => hab ⟨fun _ => hb, fun _ => ha⟩
    simpa [h] using hb
  · have hb : b.1 ≤ t := by
      by_contra hb
      exact hab ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    refine ⟨b, hb, ?_⟩
    have h' : C.1.2 (.inr b) = .inr a := by rw [← h, (C.2 _).1]
    simpa [h'] using ha

/-- **In a 1PI contraction in standard form every cut of the line is crossed by a photon.** -/
theorem seCovered_of_isOnePI {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (hstd : ∀ z, C.1.1 z = SetCLink.stdNext κ N false z) (hC : IsOnePI C) : SeCovered C := by
  intro t ht
  have hF : ∀ f : FermionLine C,
      ¬ ((Line.ends (.inl f : Line C)).1 ≤ t ↔ (Line.ends (.inl f : Line C)).2 ≤ t) →
        f.1.1 = t := by
    intro f hf
    have e : C.1.1 (.inr f.1) = .inr f.tail := (Sum.inr_getRight _ _).symm
    rw [hstd] at e
    have hv := val_of_stdNext e
    simp only [Line.ends, Fin.le_def] at hf
    exact Fin.ext (by omega)
  have hP : ∀ g : PhotonLine C,
      ¬ ((Line.ends (.inr g : Line C)).1 ≤ t ↔ (Line.ends (.inr g : Line C)).2 ≤ t) →
        seCross C t := fun g hg =>
    seCross_of_pair (a := g.1) (b := g.head) (Sum.inr_getRight _ _).symm hg
  obtain ⟨f, g, hfg, hf, hg⟩ := QED.TotalProof.cover_exists_two_crossing hC {v | v ≤ t}
    (u := t) (v := ⟨t.val + 1, ht⟩) (le_refl t)
    (fun h => absurd (show t.val + 1 ≤ t.val from h) (by omega))
  rcases f with f | f
  · rcases g with g | g
    · refine absurd ?_ hfg
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext ((hF f hf).trans (hF g hg).symm)))
    · exact hP g hg
  · exact hP f hf

/-- The search for one word: every listed contraction with covered cuts is a representative. -/
def SeWordSearch {N : ℕ} (ℓ : Fin N → Wick.VertexKind) : Prop :=
  ∀ C ∈ stdContractions ℓ N false, SeCovered C →
    ∃ R ∈ repsE N, ∃ ρ ∈ [Fin.revPerm, (1 : Equiv.Perm (Fin N))],
      ∃ h : (∀ t, ℓ (ρ t) = R.kinds t), C = relabelK ρ h R.rep

instance {N : ℕ} (ℓ : Fin N → Wick.VertexKind) : Decidable (SeWordSearch ℓ) := by
  unfold SeWordSearch; infer_instance

/-- The search with `N` vertices. A word of orders summing to less than `7` has a counterterm
vertex, which carries the missing level. -/
def SeSearch (N : ℕ) : Prop :=
  ∀ ℓ : Fin N → Wick.VertexKind, (∀ t, ℓ t ≠ .photonCt) → ∑ t, (ℓ t).order ≤ 7 →
    (∑ t, (ℓ t).order = 7 ∨ ∃ t, ℓ t ≠ .gauge) → SeWordSearch ℓ

/-- The search over the listed words. -/
theorem seSearch_of_words {N : ℕ}
    (h : ∀ ℓ ∈ seWords N 7, (∑ t, (ℓ t).order = 7 ∨ ∃ t, ℓ t ≠ .gauge) → SeWordSearch ℓ) :
    SeSearch N := fun ℓ h1 h2 => h ℓ (mem_seWords ℓ h1 h2)

theorem seSearch0 : SeSearch 0 := seSearch_of_words (by decide +kernel)

theorem seSearch1 : SeSearch 1 := seSearch_of_words (by decide +kernel)

theorem seSearch2 : SeSearch 2 := seSearch_of_words (by decide +kernel)

theorem seSearch3 : SeSearch 3 := seSearch_of_words (by decide +kernel)

theorem seSearch4 : SeSearch 4 := seSearch_of_words (by decide +kernel)

theorem seSearch5 : SeSearch 5 := seSearch_of_words (by decide +kernel)

/-- The kinds of order `1` and `2` other than `photonCt`. -/
theorem kind_of_order : ∀ k : Wick.VertexKind, k ≠ .photonCt →
    1 ≤ k.order ∧ (k.order ≤ 1 → k = .gauge) ∧ (k.order ≤ 2 → k ≠ .gauge → k = .fermionCt) := by
  decide

/-- Six vertices, one of them a `fermionCt`. -/
def seWord6 (l : Fin 6) : Fin 6 → Wick.VertexKind := fun t => if t = l then .fermionCt else .gauge

theorem seWordSearch6 : ∀ l, SeWordSearch (seWord6 l) := by decide +kernel

theorem seSearch6 : SeSearch 6 := fun ℓ h1 h2 h3 => by
  have hk := fun t => kind_of_order (ℓ t) (h1 t)
  have hp := fun t => (hk t).1
  obtain ⟨l, hl⟩ : ∃ l, ℓ l ≠ .gauge := by
    rcases h3 with h3 | h3
    · by_contra! hc
      simp [hc, Wick.VertexKind.order] at h3
    · exact h3
  have hl2 : 2 ≤ (ℓ l).order := by
    by_contra hc
    exact hl ((hk l).2.1 (by omega))
  have hs : (ℓ l).order + ∑ t ∈ Finset.univ.erase l, (ℓ t).order ≤ 7 := by
    rwa [Finset.add_sum_erase _ (fun t => (ℓ t).order) (Finset.mem_univ l)]
  have hc : (Finset.univ.erase l).card = 5 := by simp
  have h5 : 5 ≤ ∑ t ∈ Finset.univ.erase l, (ℓ t).order := by
    simpa [hc] using Finset.card_nsmul_le_sum (Finset.univ.erase l) _ 1 fun t _ => hp t
  have : ℓ = seWord6 l := by
    funext t
    unfold seWord6
    split_ifs with ht
    · rw [ht]
      exact (hk l).2.2 (by omega) hl
    · refine (hk t).2.1 ?_
      have ht' : t ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
      have h4 : 4 ≤ ∑ s ∈ (Finset.univ.erase l).erase t, (ℓ s).order := by
        simpa [Finset.card_erase_of_mem ht', hc] using
          Finset.card_nsmul_le_sum ((Finset.univ.erase l).erase t) _ 1 fun s _ => hp s
      have := Finset.add_sum_erase _ (fun s => (ℓ s).order) ht'
      omega
  rw [this]
  exact seWordSearch6 l

theorem seWordSearch7 : SeWordSearch (gauges 7) := by decide +kernel

theorem seSearch7 : SeSearch 7 := fun ℓ h1 h2 _ => by
  have hk := fun t => kind_of_order (ℓ t) (h1 t)
  have : ℓ = gauges 7 := by
    funext t
    refine (hk t).2.1 ?_
    have h6 : 6 ≤ ∑ s ∈ Finset.univ.erase t, (ℓ s).order := by
      simpa using Finset.card_nsmul_le_sum (Finset.univ.erase t) _ 1 fun s _ => (hk s).1
    have := Finset.add_sum_erase _ (fun s => (ℓ s).order) (Finset.mem_univ t)
    omega
  rw [this]
  exact seWordSearch7

/-- **The search**, for every vertex number `N ≤ 7`. -/
theorem seSearch_of_le {N : ℕ} (hN : N ≤ 7) : SeSearch N := by
  interval_cases N
  exacts [seSearch0, seSearch1, seSearch2, seSearch3, seSearch4, seSearch5, seSearch6, seSearch7]

end QED.ChainProof.SetEEnum

end
