/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestAttach

/-!
# The graphs of the vertex group are the attached graphs of the polarization

The dressed polarization has 9 graphs and 6 insertions, and so has the vertex group. `attach` maps
the first list to the second: the codes of the attached rows are, up to the order, the codes of the
rows with the label I(c) and of the raised rows with the label I(d) (`codes_dressed`,
`codes_insertion`). The two field pairings of a `photonCt` are two graphs on both sides. So both
`dressedVertex` and `dressedPolarization` are sums over the same 15 rows.
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open QED.OrderNine.Campaign.Ledger (roster)
open QED.FourLoop.Shares (dressedRows insertionRows)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.DressedLoop.Nest

/-- The attached graph of a row of the polarization table. -/
def attachRow {N : ℕ} (e : Source.Entry 0 2 6 N) : RepC (N + 3) :=
  ⟨kinds e.kinds, attach e.rep, attachGrade e.grad⟩

/-- The attached rows. -/
def nestedRows : ∀ N, List (RepC N)
  | N + 3 => (dressedRows N ++ insertionRows N).map attachRow
  | _ => []

theorem codes_dressed : ∀ n : Fin 7, ((dressedRows n.val).map fun e => code (attachRow e)).Perm
    (((only roster .Ic).rows (n.val + 3)).map fun e => code e.row) := by
  decide +kernel

theorem codes_insertion : ∀ n : Fin 7,
    ((insertionRows n.val).map fun e => code (attachRow e)).Perm
      ((raisedRows (n.val + 3)).map code) := by
  decide +kernel

/-- The attached rows are one-particle irreducible. -/
theorem one_dressed : ∀ n : Fin 7, ∀ e ∈ dressedRows n.val ++ insertionRows n.val,
    IsOnePI (attachRow e).rep := by
  decide +kernel

theorem rows_nodup : ∀ n : Fin 10, ((nestedRows n.val).map code).Nodup := by
  decide +kernel

theorem rows_order : ∀ n : Fin 10, ∀ r ∈ nestedRows n.val,
    gradedOrder r.kinds r.grad = 9 ∧ ∀ t, r.grad t ≤ 9 := by
  decide +kernel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Grading κ}

theorem mem_label (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    signature C g ∈ ((only roster .Ic).rows N).map (fun e => code e.row) ↔ IsSetIc C g := by
  constructor
  · intro h
    obtain ⟨E, hE, he⟩ := List.mem_map.mp h
    obtain ⟨π, hκ, h₁, h₂⟩ := (identifies E.irreducible hi).mp he
    exact (shapeC_of_selects ⟨E, hE, π, hκ, h₁, h₂⟩).1.mpr rfl
  · intro h
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi (by decide) ((lookup_eq_Ic_iff hg hi).mpr h)
    refine List.mem_map.mpr ⟨E, hE, ?_⟩
    change signature E.row.rep E.row.grad = _
    rw [h₁, h₂, signature_relabel]

theorem mem_raised (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    signature C g ∈ (raisedRows N).map code ↔ IsDressedLoopInsertion C g := by
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := List.mem_map.mp h
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
    obtain ⟨π, hκ, h₁, h₂⟩ := (identifies E.irreducible hi).mp he
    refine (shapeC_of_selects ⟨E, hE, π, hκ, h₁, h₂⟩).2.mpr ⟨rfl, ?_⟩
    rw [h₂, raised_relabel]
    exact of_decide_eq_true ht
  · intro h
    obtain ⟨hl, ht⟩ := (lookup_eq_Id_iff hg hi).mpr h
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi (by decide) hl
    refine List.mem_map.mpr ⟨E.row, List.mem_filter.mpr ⟨List.mem_map_of_mem hE, ?_⟩, ?_⟩
    · rw [h₂, raised_relabel] at ht
      exact decide_eq_true ht
    · change signature E.row.rep E.row.grad = _
      rw [h₁, h₂, signature_relabel]

theorem raised_small : ∀ n : Fin 3, (only roster .Ic).rows n.val = [] ∧ raisedRows n.val = [] := by
  decide +kernel

/-- **The correspondence**: at order nine, a one-particle-irreducible graph has the code of an
attached row exactly if it belongs to the vertex group. -/
theorem mem_nested (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    signature C g ∈ (nestedRows N).map code ↔ IsSetIc C g ∨ IsDressedLoopInsertion C g := by
  have hN := size_lt hg
  rw [← mem_label hg hi, ← mem_raised hg hi]
  rcases Nat.lt_or_ge N 3 with h | h
  · have hs := raised_small ⟨N, h⟩
    simp only at hs
    rw [hs.1, hs.2]
    interval_cases N <;> simp [nestedRows]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hn : n < 7 := by omega
    rw [← (codes_dressed ⟨n, hn⟩).mem_iff, ← (codes_insertion ⟨n, hn⟩).mem_iff]
    simp only [nestedRows, List.map_append, List.mem_append, List.map_map, Function.comp_def]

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
        exact one_dressed ⟨n, by omega⟩ e he
    · exact absurd hr List.not_mem_nil
  distinct N := by
    split
    · rename_i hN
      rw [List.map_map]
      exact rows_nodup ⟨N, hN⟩
    · exact List.nodup_nil

theorem selected_nested (hg : gradedOrder κ g = 9) (hi : IsOnePI C) :
    nestedAt.selected C g ↔ IsSetIc C g ∨ IsDressedLoopInsertion C g := by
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

/-- The 15 rows of the dressed polarization and its insertions. -/
def polRows (N : ℕ) : List (Source.Entry 0 2 6 N) := dressedRows N ++ insertionRows N

/-- The signed value of the attached graph of a row. -/
noncomputable def attachedRow (P : Params) (D : Ct) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) {N : ℕ}
    (e : Source.Entry 0 2 6 N) : ℂ :=
  ((fermionSign e.rep : ℤ) : ℂ) * contractionValue P (flavors P) D (attach e.rep)
    (attachGrade e.grad) (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j)
    (fun _ => μ)

/-- **Group I(c) with its insertions is the sum over the attached rows.** -/
theorem dressedVertex_rows (X : Params) (D : Ct) (p' p : Fin 4 → ℝ) (ε : ℝ) (μ i j : Fin 4) :
    dressedVertex X D p' p ε μ i j = (1 / I) * ∑ N ∈ Finset.range 7, ((polRows N).map
      (attachedRow { X with ε } (withPhotonShare D (dressedShare X D)) p' p μ i j)).sum := by
  classical
  have h := family_isSetIc_or_insertion X D (dressedShare X D) p' p ε
  change dressedVertex X D p' p ε μ i j = _
  rw [show dressedVertex X D p' p ε = _ from h.symm]
  simp only [shapeAmplitude, familyVertex, Matrix.of_apply]
  refine congrArg _ ?_
  have key := nestedAt.formula { X with ε } (flavors X) (withPhotonShare D (dressedShare X D))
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
    simp only [List.map_map, Function.comp_def, polRows]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    simp only [attachRow, attachedRow, sign_attach]
    rfl

/-- **The dressed polarization is the sum over the same rows.** -/
theorem dressedPolarization_rows (X : Params) (D : Ct) (ε : ℝ) (k : Fin 4 → ℝ) (a b : Fin 4) :
    dressedPolarization X D ε k a b = (1 / I) * ∑ N ∈ Finset.range 7, ((polRows N).map
      (Shares.lightRow { X with ε } (withPhotonShare D (dressedShare X D)) k a b)).sum := by
  refine (Shares.photon_split { X with ε } _ k a b).trans ?_
  unfold vacuumPolarizationSelPart
  rw [Shares.dressed_sum, Shares.insertion_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun N _ => ?_)
  rw [polRows, List.map_append, List.sum_append]

end QED.FourLoop.DressedLoop.Nest

end
