/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestCount
public import QED.FourLoop.SetOneD.Interfaces

/-!
# The graphs of group I(d) are the attached graphs of the polarization

The vacuum polarization of order `e⁶` with a single closed loop has 53 rows in the table of
one-particle-irreducible graphs, and group I(d) has 53 rows at order nine. Attaching a polarization
graph to the photon of the one-loop vertex (`DressedLoop.Nest.attach`) maps the first list to the
second, up to the order and the numbering of the vertices (`codes_quenched`). So `quenchedVertex`
and `quenchedPolarization` are sums over the same 53 rows.
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open QED.OrderNine.Campaign.Ledger (roster)
open QED.FourLoop.DressedLoop.Nest
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.QuenchedLoop.Nest

/-- The rows of the vacuum polarization with a single closed loop, or a `photonCt` alone. -/
def quenchedRows (N : ℕ) : List (Source.Entry 0 2 6 N) :=
  Shares.graded Source.Pi.table (fun C _ => IsQuenchedPolarization C) N

/-- The attached rows. -/
def nestedRows : ∀ N, List (RepC N)
  | N + 3 => (quenchedRows N).map attachRow
  | _ => []

theorem codes_quenched : ∀ n : Fin 7, ((quenchedRows n.val).map fun e => code (attachRow e)).Perm
    (((only roster .Id).rows (n.val + 3)).map fun e => code e.row) := by
  decide +kernel

/-- The attached rows are one-particle irreducible. -/
theorem one_quenched : ∀ n : Fin 7, ∀ e ∈ quenchedRows n.val, IsOnePI (attachRow e).rep := by
  decide +kernel

theorem rows_nodup : ∀ n : Fin 10, ((nestedRows n.val).map code).Nodup := by
  decide +kernel

theorem rows_order : ∀ n : Fin 10, ∀ r ∈ nestedRows n.val,
    gradedOrder r.kinds r.grad = 9 ∧ ∀ t, r.grad t ≤ 9 := by
  decide +kernel

theorem rows_small : ∀ n : Fin 3, (only roster .Id).rows n.val = [] := by
  decide +kernel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Grading κ}

theorem mem_label (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    signature C g ∈ ((only roster .Id).rows N).map (fun e => code e.row) ↔ IsSetId C g := by
  rw [← lookup_eq_Id_iff_isSetId hg hi]
  constructor
  · intro h
    obtain ⟨E, hE, he⟩ := List.mem_map.mp h
    obtain ⟨π, hκ, h₁, h₂⟩ := (identifies E.irreducible hi).mp he
    exact matched roster ⟨E, hE, π, hκ, h₁, h₂⟩
  · intro h
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi (by decide) h
    refine List.mem_map.mpr ⟨E, hE, ?_⟩
    change signature E.row.rep E.row.grad = _
    rw [h₁, h₂, signature_relabel]

/-- **The correspondence**: at order nine, a one-particle-irreducible graph has the code of an
attached row exactly if it belongs to group I(d). -/
theorem mem_nested (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    signature C g ∈ (nestedRows N).map code ↔ IsSetId C g := by
  have hN := size_lt hg
  rw [← mem_label hg hi]
  rcases Nat.lt_or_ge N 3 with h | h
  · have hs := rows_small ⟨N, h⟩
    simp only at hs
    rw [hs]
    interval_cases N <;> simp [nestedRows]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [← (codes_quenched ⟨n, by omega⟩).mem_iff]
    simp only [nestedRows, List.map_map, Function.comp_def]

/-- The attached rows as a table. -/
def nestedAt : Orbit.ListAt 1 1 9 where
  rows N := if N < 10 then (nestedRows N).map fun r => ⟨r.kinds, r.rep, r.grad⟩ else []
  valid := by
    intro N r hr
    split at hr
    · rename_i hN
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      refine ⟨?_, rows_order ⟨N, hN⟩ s hs⟩
      match N, hN, s, hs with
      | n + 3, hN, s, hs =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        exact one_quenched ⟨n, by omega⟩ e he
    · exact absurd hr List.not_mem_nil
  distinct N := by
    split
    · rename_i hN
      rw [List.map_map]
      exact rows_nodup ⟨N, hN⟩
    · exact List.nodup_nil

theorem selected_nested (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    nestedAt.selected C g ↔ IsSetId C g := by
  have hr : nestedAt.rows N = (nestedRows N).map fun r => ⟨r.kinds, r.rep, r.grad⟩ :=
    ite_eq_left (size_lt hg)
  rw [← mem_nested hg hi]
  constructor
  · rintro ⟨E, hE, π, hκ, rfl, rfl⟩
    rw [hr] at hE
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hE
    rw [signature_relabel]
    exact List.mem_map_of_mem hs
  · intro h
    obtain ⟨r, hs, he⟩ := List.mem_map.mp h
    have hm : (⟨r.kinds, r.rep, r.grad⟩ : Orbit.Sample 1 1 N) ∈ nestedAt.rows N := by
      rw [hr]; exact List.mem_map_of_mem hs
    obtain ⟨π, hκ, h₁, h₂⟩ := (identifies (nestedAt.valid _ hm).1 hi).mp he
    exact ⟨_, hm, π, hκ, h₁, h₂⟩

theorem selected_one (h : nestedAt.selected C g) : IsOnePI C := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  exact (isOnePI_relabelK_iff π hκ _).mpr (nestedAt.valid _ hE).1

/-! ### The two sums over the rows -/

/-- **Group I(d) is the sum over the attached rows.** -/
theorem quenchedVertex_rows (X : Params) (D : Ct) (p' p : Fin 4 → ℝ) (ε : ℝ) (μ i j : Fin 4) :
    quenchedVertex X D p' p ε μ i j = (1 / I) * ∑ N ∈ Finset.range 7, ((quenchedRows N).map
      (attachedRow { X with ε } (withPhotonShare D (quenchedShare X D)) p' p μ i j)).sum := by
  classical
  simp only [quenchedVertex, shapeAmplitude, familyVertex, Matrix.of_apply]
  refine congrArg _ ?_
  have key := nestedAt.formula { X with ε } (flavors X) (withPhotonShare D (quenchedShare X D))
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)
  refine Eq.trans ?_ (key.trans ?_)
  · unfold selectedPart
    refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ho := (Finset.mem_filter.mp hg).2
    exact ⟨fun h => (selected_nested ho h.1).mpr h.2,
      fun h => ⟨selected_one h, (selected_nested ho (selected_one h)).mp h⟩⟩
  · rw [show (9 + 1 : ℕ) = 7 + 3 from rfl, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [nestedAt, nestedRows]
    simp only [List.map_nil, ite_self, List.sum_nil, add_zero, Nat.reduceAdd]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_left (by have := Finset.mem_range.mp hn; omega)]
    simp only [List.map_map, Function.comp_def]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp only [attachRow, attachedRow, sign_attach]
    rfl

/-- **The polarization with a single closed loop is the sum over the same rows.** -/
theorem quenchedPolarization_rows (X : Params) (D : Ct) (ε : ℝ) (k : Fin 4 → ℝ) (a b : Fin 4) :
    quenchedPolarization X D ε k a b = (1 / I) * ∑ N ∈ Finset.range 7, ((quenchedRows N).map
      (Shares.lightRow { X with ε } (withPhotonShare D (quenchedShare X D)) k a b)).sum :=
  congrArg _ (Shares.graded_formula Source.Pi.table (fun C _ => IsQuenchedPolarization C)
    Source.Pi.complete (fun π h C _ => Shares.quenched_relabel π h C) { X with ε }
    (flavors X) (withPhotonShare D (quenchedShare X D)) ![] ![] ![k, -k] (by simp) ![] ![] ![a, b])

end QED.FourLoop.QuenchedLoop.Nest

end
