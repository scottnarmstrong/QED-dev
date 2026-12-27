/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The sum over the scales, collected by cells

At each scale `k` the grid has a list of cells, a region in the shapes with its rule. Neighbouring
scales mostly have the same cells, and the work for one shape is shared by them. A `Piece` is one
cell with a run of scales. `pieces_sum` says that the sum over the scales of the sums over the cells
is the sum over the pieces, if the finite test `piecesOk` holds.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodePiece
open Finset

variable {κ : Type*}

/-- A cell with the scales `first ≤ k < first + count`. -/
structure Piece (κ : Type*) where
  cell : κ
  first : ℤ
  count : ℕ

/-- The scale `k` belongs to the piece. -/
def Piece.has (p : Piece κ) (k : ℤ) : Bool := decide (p.first ≤ k) && decide (k < p.first + p.count)

/-- The cells which the pieces have at the scale `k`. -/
def cellsAt (P : List (Piece κ)) (k : ℤ) : List κ := (P.filter (·.has k)).map (·.cell)

/-- **The test of the pieces**: at each scale from `-K` to `J` they have the given cells, up to the
order, and they have no other scales. -/
def piecesOk [DecidableEq κ] (K J : ℕ) (cells : ℤ → List κ) (P : List (Piece κ)) : Bool :=
  (P.all fun p => decide (-(K : ℤ) ≤ p.first) && decide (p.first + p.count ≤ J + 1)) &&
    (List.range (K + J + 1)).all fun n => decide ((cells (n - K)).Perm (cellsAt P (n - K)))

theorem sum_cellsAt (K J : ℕ) (g : κ → ℤ → ℝ) : ∀ P : List (Piece κ),
    (∀ p ∈ P, -(K : ℤ) ≤ p.first ∧ p.first + p.count ≤ J + 1) →
      ∑ k ∈ Icc (-(K : ℤ)) J, ((cellsAt P k).map (g · k)).sum =
        (P.map fun p => ∑ i ∈ range p.count, g p.cell (p.first + i)).sum
  | [], _ => by simp [cellsAt]
  | p :: P, h => by
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← sum_cellsAt K J g P fun q hq => h q
      (List.mem_cons_of_mem p hq)]
    have e (k : ℤ) : ((cellsAt (p :: P) k).map (g · k)).sum =
        (if k ∈ Ico p.first (p.first + p.count) then g p.cell k else 0) +
          ((cellsAt P k).map (g · k)).sum := by
      have hk : p.has k = true ↔ k ∈ Ico p.first (p.first + p.count) := by
        rw [Piece.has, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, mem_Ico]
      by_cases hp : p.has k = true
      · rw [ite_eq_left (hk.mp hp), cellsAt, List.filter_cons, ite_eq_left hp]; rfl
      · rw [ite_eq_right (hk.not.mp hp), zero_add, cellsAt, List.filter_cons, ite_eq_right hp]; rfl
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_mem]
    congr 1
    have hs : Icc (-(K : ℤ)) J ∩ Ico p.first (p.first + p.count) =
        Ico p.first (p.first + p.count) :=
      inter_eq_right.mpr fun k hk => by
        rw [mem_Ico] at hk
        rw [mem_Icc]
        omega
    rw [hs]
    symm
    refine sum_bij (fun i _ => p.first + (i : ℤ)) ?_ ?_ ?_ fun _ _ => rfl
    · intro i hi
      have := mem_range.mp hi
      rw [mem_Ico]
      omega
    · intro i _ j _ hij
      omega
    · intro k hk
      rw [mem_Ico] at hk
      exact ⟨(k - p.first).toNat, mem_range.mpr (by omega), by omega⟩

/-- **The sum over the scales is the sum over the pieces.** -/
theorem pieces_sum [DecidableEq κ] {K J : ℕ} {cells : ℤ → List κ} {P : List (Piece κ)}
    (h : piecesOk K J cells P = true) (g : κ → ℤ → ℝ) :
    ∑ k ∈ Icc (-(K : ℤ)) J, ((cells k).map (g · k)).sum =
      (P.map fun p => ∑ i ∈ range p.count, g p.cell (p.first + i)).sum := by
  rw [piecesOk, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  rw [← sum_cellsAt K J g P fun p hp => by simpa using h.1 p hp]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  have := h.2 (k + K).toNat (List.mem_range.mpr (by omega))
  rw [decide_eq_true_iff, show (((k + K).toNat : ℕ) : ℤ) - K = k by omega] at this
  exact (this.map _).sum_eq

end QED.FourLoop.SetFourA.Num.NodePiece
end
