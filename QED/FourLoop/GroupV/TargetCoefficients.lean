/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TargetRows
public import QED.FourLoop.GroupV.HostTarget
public import QED.FourLoop.GroupV.Relations.LaurentExpansionCheck

/-!
# The coefficients of a stored target as a function of the label

The rows of the hosts give the function `Data.coefficientsOf` from labels to lists of coefficients,
for the traces and for the tables of relations. `Data.targetOnHost_eq` is the sum over the rows of
a host.
-/

open Finset
open QED.FourLoop.GroupV.Word
open QED.Algebra.CompactCert (dgt)

@[expose] public section

namespace QED.FourLoop.GroupV.TargetRows

variable {k : Fin 17} {l : List ℕ}

/-- All rows of a block belong to its host. -/
theorem Block.host (h : Block k l) {r : ℕ} (hr : r ∈ rowNumbers l) : label r / 16 ^ 14 = k := by
  have := List.all_eq_true.1 h.ok r hr
  simp only [isRowOfHost, Bool.and_eq_true] at this
  exact Nat.eq_of_beq_eq_true this.1

/-- The labels of a block satisfy `LabOk`. -/
theorem Block.labOk (h : Block k l) {r : ℕ} (hr : r ∈ rowNumbers l) : Relations.LabOk (label r) :=
    by
  have h1 := h.host hr
  have := List.all_eq_true.1 h.ok r hr
  simp only [isRowOfHost, Bool.and_eq_true, Nat.ble_eq] at this
  refine ⟨h1 ▸ k.isLt, fun a ha h2 => ?_⟩
  obtain rfl | rfl | rfl : a = 11 ∨ a = 12 ∨ a = 13 := by omega
  exacts [this.2.1, this.2.2.1, this.2.2.2.1]

/-- **A marked label belongs to a zero sector.** -/
theorem Block.zero (h : Block k l) {r : ℕ} (hr : r ∈ rowNumbers l) (hm : zeroMark r ≠ 0) :
    Relations.zeroLab (label r) = true := by
  have h1 := h.host hr
  have h4 := h.labOk hr
  have := List.all_eq_true.1 h.ok r hr
  simp only [isRowOfHost, Bool.and_eq_true, Bool.or_eq_true] at this
  have h2 := this.2.2.2.2.resolve_left fun h => hm (Nat.eq_of_beq_eq_true h)
  cases h3 : (zeros k)[zeroMark r - 1]? with
  | none => rw [h3] at h2; exact absurd h2 (by simp)
  | some z =>
    rw [h3] at h2
    have hk : label r / 16 ^ 14 < 17 := h4.1
    have hk' : (⟨label r / 16 ^ 14, hk⟩ : Fin 17) = k := Fin.ext h1
    rw [Relations.zeroLab, dite_eq_left hk, hk', Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun a ha => ?_, List.any_eq_true.2 ⟨z, List.mem_of_getElem? h3, ?_⟩⟩
    · by_cases h5 : a < 11
      · simp [h5]
      · simpa [h5] using h4.2 a (List.mem_range.1 ha) (not_lt.1 h5)
    · simp only [Option.elim_some, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h2
      simpa only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h2

/-! ### The coefficients as a function of the label -/

/-- The blocks of the hosts; hosts without a target have the block `[]`. -/
structure Data where
  B : Fin 17 → List ℕ
  ok : ∀ k, Block k (B k)

namespace Data

variable (D : Data)

/-- **The rows of the host `k`**. -/
def rows (k : Fin 17) : List (ℕ × List ℤ) := (rowNumbers (D.B k)).map labelledCoefficients

/-- **The coefficients of the label `y`** in powers of `d - 4`; `[]` if there is no row. -/
def coefficientsOf (y : ℕ) : List ℤ :=
  if h : y / 16 ^ 14 < 17 then ((D.rows ⟨_, h⟩).lookup y).getD [] else []

/-- A row has seven coefficients of at most 23 bits. -/
theorem bound_of_mem_rows {k : Fin 17} {u : ℕ × List ℤ} (hu : u ∈ D.rows k) :
    u.2.length = 7 ∧ ∀ c ∈ u.2, |c| ≤ 2 ^ 23 := by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hu
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [labelledCoefficients, coefficients, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact abs_coefficient_le _ _

/-- The labels of the rows of a host increase. -/
theorem pairwise_rows (k : Fin 17) : (D.rows k).Pairwise fun u v => u.1 < v.1 :=
  List.pairwise_map.2 (pairwise_of_labelsIncrease _ _ (D.ok k).sorted).2

/-- The rows of the host `k` have labels of this host. -/
theorem host_of_mem_rows {k : Fin 17} {u : ℕ × List ℤ} (hu : u ∈ D.rows k) : u.1 / 16 ^ 14 = k := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
  exact (D.ok k).host hr

/-- The labels of the rows satisfy `LabOk`. -/
theorem labOk_of_mem_rows {k : Fin 17} {u : ℕ × List ℤ} (hu : u ∈ D.rows k) :
    Relations.LabOk u.1 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
  exact (D.ok k).labOk hr

/-- In a list with increasing labels the search for a label finds its row. -/
theorem lookup_of_mem {l : List (ℕ × List ℤ)} (h : l.Pairwise fun u v => u.1 < v.1) {u : ℕ × List ℤ}
    (hu : u ∈ l) : l.lookup u.1 = some u.2 := by
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · simp [List.lookup]
    · have h1 : (u.1 == v.1) = false := by simpa using (h.1 u hu).ne'
      rw [List.lookup, h1]
      exact ih h.2 hu

/-- The search finds nothing if no row has the label. -/
theorem lookup_eq_none {l : List (ℕ × List ℤ)} {y : ℕ} (h : ∀ u ∈ l, u.1 ≠ y) : l.lookup y =
    none := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have h1 : (y == v.1) = false := by simpa using (h v List.mem_cons_self).symm
    rw [List.lookup, h1]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- The coefficients of the label of a row are those of the row. -/
theorem coefficientsOf_row {k : Fin 17} {u : ℕ × List ℤ} (hu : u ∈ D.rows k) :
    D.coefficientsOf u.1 = u.2 := by
  have h1 := D.host_of_mem_rows hu
  have h2 : u.1 / 16 ^ 14 < 17 := h1 ▸ k.isLt
  have h3 : (⟨_, h2⟩ : Fin 17) = k := Fin.ext h1
  rw [coefficientsOf, dite_eq_left h2, h3, lookup_of_mem (D.pairwise_rows k) hu]
  rfl

/-- A label without a row has no coefficients. -/
theorem coefficientsOf_eq_nil {y : ℕ} (h : ∀ k, ∀ u ∈ D.rows k, u.1 ≠ y) : D.coefficientsOf y =
    [] := by
  unfold coefficientsOf
  split
  · rw [lookup_eq_none (h _)]; rfl
  · rfl

/-- **The part of the target on a host is the sum over the rows of its block.** -/
theorem targetOnHost_eq (k : Fin 17) (d : ℝ) :
    targetOnHost hostLabels D.coefficientsOf (fun _ => [1]) k d =
      ((D.rows k).map fun u => (realPolynomial u.2 (d - 4) / 16) • labelMonomial
          (labelPowers u.1)).sum := by
  classical
  set f : ℕ → LabelSum (4 + 7 + 3) := fun y =>
      (realPolynomial (D.coefficientsOf y) (d - 4) / 16) • labelMonomial (labelPowers y)
  have h0 : targetOnHost hostLabels D.coefficientsOf (fun _ => [1]) k d =
      ∑ y ∈ hostLabels with y / 16 ^ 14 = (k : ℕ), f y :=
    sum_congr rfl fun y _ => by simp [f, realPolynomial]
  have hn : ((D.rows k).map Prod.fst).Nodup :=
    List.pairwise_map.2 ((D.pairwise_rows k).imp fun h => h.ne)
  have h1 : (D.rows k).map (fun u =>
      (realPolynomial u.2 (d - 4) / 16) • labelMonomial (labelPowers u.1)) =
      ((D.rows k).map Prod.fst).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu =>
        by simp only [f, Function.comp_apply, D.coefficientsOf_row hu]
  rw [h0, h1, ← List.sum_toFinset f hn]
  symm
  refine sum_subset (fun y hy => ?_) fun y hy h => ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact mem_filter.2 ⟨mem_hostLabels.2 (D.labOk_of_mem_rows hu), D.host_of_mem_rows hu⟩
  · have h2 : D.coefficientsOf y = [] := D.coefficientsOf_eq_nil fun k' u hu h3 =>
      h (List.mem_toFinset.2 (List.mem_map.2 ⟨u, ?_, h3⟩))
    · simp [h2, realPolynomial]
    · have : k' = k := Fin.ext (by rw [← D.host_of_mem_rows hu, h3]; exact (mem_filter.1 hy).2)
      exact this ▸ hu

/-! ### The expansion and the numbers for the comparison with the tables -/

/-- The sixteen orders `-11` to `4` of the coefficient of `y`. -/
def paddedCoefficients (P : List ℤ) : List ℤ := List.replicate 11 0 ++ (List.range 5).map fun i =>
    P.getD i 0

/-- **The expansion of a list of coefficients is the list itself.** -/
theorem expOk_paddedCoefficients (P : List ℤ) : Relations.expOk 1 P [1] 0 (paddedCoefficients P) =
    true := by
  have h (i : ℕ) : Relations.mulC [1] (paddedCoefficients P) i = (paddedCoefficients P).getD i 0 :=
      by
    rw [Relations.mulC, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) fun j _ => by simp]
    simp
  simp only [Relations.expOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, h]
  refine ⟨⟨⟨by simp [paddedCoefficients], by simp⟩, by simp⟩, fun i hi => ?_⟩
  interval_cases i <;> simp [paddedCoefficients, List.range_succ]

/-- A label outside the zero sectors has a row without a mark, or no row. -/
theorem zeroMark_eq_zero {k : Fin 17} {r : ℕ} (hr : r ∈ rowNumbers (D.B k))
    (h : Relations.zeroLab (label r) = false) :
    zeroMark r = 0 := by
  by_contra h1
  rw [(D.ok k).zero hr h1] at h
  exact absurd h (by simp)

end Data

end QED.FourLoop.GroupV.TargetRows
