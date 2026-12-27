/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the parts of the sum to the value of the grid

Each piece of the grid has its own sum over the shapes, and each file of the long computation gives
bounds `Between` for some parts of such sums. `Total` collects the pieces, one after the other;
`Total.nodeSum` is the statement `NodeSum` of the contract, if one comparison of integers holds.

The grid is given by runs of neighbouring scales with the same rule (`gridOf`), and the number of
shapes of a cell is computed from the pairs of the rules (`shapeCount`).
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeGrid
open Finset NodeRule NodePiece NodeChunk

/-! ### The grid from runs of scales -/

/-- The rule which belongs to the position `k` in a list of runs. -/
def lookupRun : List (ℕ × ShapeRule) → ℕ → ShapeRule
  | [], _ => ⟨0, 0, 0, []⟩
  | (c, s) :: l, k => bif Nat.blt k c then s else lookupRun l (k - c)

/-- The grid with the step `h`, `K` steps to the left and `J` steps to the right. -/
def gridOf (h : ℚ) (K J : ℕ) (runs : List (ℕ × ShapeRule)) : Grid :=
  ⟨h, K, J, fun k => lookupRun runs (k + K).toNat⟩

/-! ### The number of shapes -/

/-- The number of nodes of a rule. -/
def nodeCount (R : Rule) : ℕ := (R.pairs.map fun p => if p.node = 0 then 1 else 2).sum

theorem nodeCount_eq (R : Rule) : R.points.length = nodeCount R := by
  rw [Rule.points, nodeCount, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [Pair.points]
  split_ifs <;> rfl

/-- The number of nodes in `y`. -/
def angleCount (F : ℕ → Rule) (n : ℕ) : Panel → ℕ
  | .full => (F (2 * n)).pairs.length
  | _ => nodeCount (F n)

/-- The number of shapes of a cell. -/
def shapeCount (F : ℕ → Rule) (c : Cell) : ℕ :=
  nodeCount (F c.ratioOrder) * angleCount F c.order c.panel

theorem width_eq (F : ℕ → Rule) (c : Cell) : c.width F = angleCount F c.order c.panel := by
  rcases c with ⟨_, _, _, p, _⟩
  rcases p with _ | p | p <;> simp only [Cell.width, anglePoints, angleCount, List.length_map,
    nodeCount_eq]

theorem count_eq (F : ℕ → Rule) (c : Cell) : c.count F = shapeCount F c := by
  rw [Cell.count, width_eq, ratioPoints, List.length_map, nodeCount_eq, shapeCount]

/-! ### The collection of the pieces -/

/-- Bounds for the sum over several pieces, with `n` shapes together. -/
structure Total (F : ℕ → Rule) (h : ℝ) (Q C : ℕ) (P : List (Piece Cell)) (n lo hi : ℕ) : Prop where
  lower : (lo : ℝ) ≤
    (P.map fun p => ∑ t ∈ range (p.cell.count F), shapeTerm F h p t).sum * 2 ^ Q + n * C
  upper : (P.map fun p => ∑ t ∈ range (p.cell.count F), shapeTerm F h p t).sum * 2 ^ Q + n * C ≤ hi

theorem Total.nil (F : ℕ → Rule) (h : ℝ) (Q C : ℕ) : Total F h Q C [] 0 0 0 :=
  ⟨by simp, by simp⟩

/-- One more piece. The number of its shapes is compared by a computation. -/
theorem Total.cons {F : ℕ → Rule} {h : ℝ} {Q C : ℕ} {P : List (Piece Cell)} {n lo hi : ℕ}
    (T : Total F h Q C P n lo hi) {p : Piece Cell} {m lo' hi' : ℕ}
    (B : Between Q C (shapeTerm F h p) 0 m lo' hi') (hm : shapeCount F p.cell = m) :
    Total F h Q C (p :: P) (m + n) (lo' + lo) (hi' + hi) := by
  have hD : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨h₁, h₂⟩ := B.value
  rw [div_le_iff₀ hD] at h₁
  rw [le_div_iff₀ hD] at h₂
  have hc : p.cell.count F = m := (count_eq F p.cell).trans hm
  constructor
  · rw [List.map_cons, List.sum_cons, hc]
    push_cast
    linarith [T.lower]
  · rw [List.map_cons, List.sum_cons, hc]
    push_cast
    linarith [T.upper]

/-- **The value of the finite sum.** The step is `a / b`, the value `v / 2 ^ q`, and the error is
`e / 2 ^ q`. -/
theorem Total.nodeSum {F : ℕ → Rule} {g : Grid} {P : List (Piece Cell)} {Q C n lo hi : ℕ}
    (T : Total F g.step Q C P n lo hi)
    (hP : piecesOk g.left g.right (fun k => cells (g.shape k)) P = true) {a b q : ℕ} {v e : ℤ}
    (hb : 0 < b) (hs : g.step = (a : ℚ) / b)
    (h₁ : (v - e) * b * 2 ^ Q ≤ a * ((lo : ℤ) - n * C) * 2 ^ q)
    (h₂ : a * ((hi : ℤ) - n * C) * 2 ^ q ≤ (v + e) * b * 2 ^ Q) :
    NodeSum (family F) g ((v : ℝ) / 2 ^ q) ((e : ℝ) / 2 ^ q) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have h₁' : ((v : ℝ) - e) * b * 2 ^ Q ≤ a * ((lo : ℝ) - n * C) * 2 ^ q := by exact_mod_cast h₁
  have h₂' : a * ((hi : ℝ) - n * C) * 2 ^ q ≤ ((v : ℝ) + e) * b * 2 ^ Q := by exact_mod_cast h₂
  have hs' : (g.step : ℝ) = a / b := by rw [hs]; push_cast; rfl
  rw [NodeSum, gridSum_eq hP]
  have l := T.lower
  have u := T.upper
  generalize (P.map fun p => ∑ t ∈ range (p.cell.count F), shapeTerm F g.step p t).sum = S at *
  have ha : (0 : ℝ) ≤ a * 2 ^ q := by positivity
  have hpos : (0 : ℝ) < b * 2 ^ Q := by positivity
  have l' : ((v : ℝ) - e) * (b * 2 ^ Q) ≤ a * S * 2 ^ q * 2 ^ Q := by
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr l) ha
    linarith
  have u' : a * S * 2 ^ q * 2 ^ Q ≤ ((v : ℝ) + e) * (b * 2 ^ Q) := by
    have := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr u) ha
    linarith
  have e₁ : (g.step : ℝ) * S - v / 2 ^ q =
      (a * S * 2 ^ q * 2 ^ Q - v * (b * 2 ^ Q)) / (b * 2 ^ Q) / 2 ^ q := by
    rw [hs']; field_simp
  rw [e₁, abs_div, abs_of_pos hq]
  refine div_le_div_of_nonneg_right ?_ hq.le
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  constructor <;> linarith

end QED.FourLoop.SetFourA.Num.NodeGrid
end
