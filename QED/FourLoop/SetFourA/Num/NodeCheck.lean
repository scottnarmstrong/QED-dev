/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeRowHolds
public import QED.FourLoop.SetFourA.Num.ReductionClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The interface of the data files

The data files contain only numbers and applications of the following functions and theorems.

* `lookupRule`: the rules, given by a list; `rule_fits` is the property of one rule, `family_fits`
  that of the family of all rules of a grid;
* `total_cons` and `nodeSum_of_total`: the sum over the pieces and its value;
* `rowCheck`: the test of neighbouring shapes of one row, `rowCheck_sound` its meaning; the bounds
  of several rows are joined by `NodeChunk.Between.join` and rounded by `Between.round`.

The kernel functions of a node appear only behind `rowCheck`, so they can be replaced here without a
change of the data files.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRow
open Eval NodeSpan NodeRule NodePiece NodeGrid NodeChunk Finset

/-! ### The rules -/

/-- The rule for the order `n` in a list; the rule without nodes if there is none. -/
def lookupRule : List (ℕ × Rule) → ℕ → Rule :=
  @List.rec (ℕ × Rule) (fun _ => ℕ → Rule) (fun _ => ⟨0, []⟩) fun q _ ih n =>
    bif Nat.beq q.1 n then q.2 else ih n

/-- A tested rule has the property of the contract with the defect `10 ^ (-k)`. -/
theorem rule_fits {R : Rule} {n E k : ℕ} (h : R.test n E = true)
    (hk : Nat.ble (2 * (E + 1) * 10 ^ k) (2 ^ R.bits) = true) :
    IsRule (n + 1) R.node R.weight (1 / 10 ^ k) where
  mem := (isRule h).mem
  pos := (isRule h).pos
  near i hi := by
    refine ((isRule h).near i hi).trans ?_
    have h₁ : ((2 * (E + 1) * 10 ^ k : ℕ) : ℝ) ≤ ((2 ^ R.bits : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hk)
    push_cast at h₁
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h₁

/-- The test that all orders of a grid are in the list `O`, or zero. -/
def ordersOk (g : Grid) (O : List ℕ) : Bool :=
  (List.range (g.left + g.right + 1)).all fun i =>
    (g.shape (i - g.left)).orders.all fun n => Nat.beq n 0 || O.any (Nat.beq n)

/-- **The rules of a grid have a small defect.** -/
theorem family_fits {F : ℕ → Rule} {g : Grid} {δ : ℝ} {O : List ℕ} (h₀ : (F 0).pairs = [])
    (h : ∀ n ∈ O, IsRule n (F n).node (F n).weight δ) (ok : ordersOk g O = true) :
    (family F).Fits g δ := by
  intro k hk n hn
  rw [mem_Icc] at hk
  rw [ordersOk, List.all_eq_true] at ok
  have h₁ := ok (k + g.left).toNat (List.mem_range.mpr (by omega))
  rw [show (((k + g.left).toNat : ℕ) : ℤ) - g.left = k by omega, List.all_eq_true] at h₁
  have h₂ := h₁ n hn
  rw [Bool.or_eq_true, List.any_eq_true] at h₂
  rcases h₂ with h₂ | ⟨m, h₂, h₃⟩
  · have h₃ : n = 0 := Nat.eq_of_beq_eq_true h₂
    subst h₃
    have h₄ : (F 0).size = 0 := by rw [Rule.size, Rule.points, h₀]; rfl
    exact ⟨fun i => absurd i.2 (by change ¬ (i : ℕ) < (F 0).size; omega),
      fun i => absurd i.2 (by change ¬ (i : ℕ) < (F 0).size; omega),
      fun k hk => absurd hk (by omega)⟩
  · have h₄ : n = m := Nat.eq_of_beq_eq_true h₃
    subst h₄
    exact h n h₂

/-! ### The rows -/

/-- **The test of neighbouring shapes** `s ≤ t < u` of the piece `p`, which belong to one row. The
step of the grid is `a / b`. -/
def rowCheck (F : ℕ → Rule) (a b : ℕ) (C : Constants) (E : Format) (p : Piece Cell)
    (s u hints lo hi : ℕ) : Bool :=
  Nat.ble 1 <| guard (Nat.ble s u) <|
    force (angleCount F p.cell.order p.cell.panel) fun w =>
    force (Nat.div s w) fun i => force (Nat.mod s w) fun j => force (Nat.sub u s) fun m =>
      rowTest F a b C E p i j m hints lo hi

/-- **The meaning of the test.** -/
theorem rowCheck_sound {F : ℕ → Rule} {a b : ℕ} {C : Constants} (hC : C.Valid) {E : Format}
    {p : Piece Cell} {s u hints lo hi : ℕ} (h : rowCheck F a b C E p s u hints lo hi = true) :
    Between E.places E.offset (shapeTerm F ((a : ℝ) / b) p) s u lo hi := by
  have h₁ : guard (Nat.ble s u) (force (angleCount F p.cell.order p.cell.panel) fun w =>
      force (Nat.div s w) fun i => force (Nat.mod s w) fun j => force (Nat.sub u s) fun m =>
        rowTest F a b C E p i j m hints lo hi) ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true h)
  obtain ⟨h₂, h₃⟩ := guard_ne h₁
  rw [h₃] at h₁
  simp only [force_eq] at h₁
  have h₄ := rowTest_sound hC closedForm h₁
  have h₅ : s ≤ u := Nat.le_of_ble_eq_true h₂
  have e₁ : Nat.div s (angleCount F p.cell.order p.cell.panel) *
      angleCount F p.cell.order p.cell.panel +
        Nat.mod s (angleCount F p.cell.order p.cell.panel) = s := Nat.div_add_mod' s _
  have e₂ : Nat.div s (angleCount F p.cell.order p.cell.panel) *
      angleCount F p.cell.order p.cell.panel +
        (Nat.mod s (angleCount F p.cell.order p.cell.panel) + Nat.sub u s) = u := by
    rw [← Nat.add_assoc, e₁]
    exact Nat.add_sub_cancel' h₅
  rwa [e₁, e₂] at h₄

/-- Rounding of the bounds. -/
theorem _root_.QED.FourLoop.SetFourA.Num.NodeChunk.Between.round {P C : ℕ} {S : ℕ → ℝ}
    {a b lo hi lo' hi' : ℕ} (h : Between P C S a b lo hi) (h₁ : Nat.ble lo' lo = true)
    (h₂ : Nat.ble hi hi' = true) : Between P C S a b lo' hi' where
  le := h.le
  lower := (Nat.cast_le.mpr (Nat.le_of_ble_eq_true h₁)).trans h.lower
  upper := h.upper.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true h₂))

/-! ### The sum over the grid -/

/-- One more piece, with rounded bounds and the number of its shapes. -/
theorem total_cons {F : ℕ → Rule} {h : ℝ} {Q C : ℕ} {P : List (Piece Cell)} {n lo hi : ℕ}
    (T : Total F h Q C P n lo hi) {p : Piece Cell} {m lo' hi' : ℕ}
    (B : Between Q C (shapeTerm F h p) 0 m lo' hi') (hm : Nat.beq (shapeCount F p.cell) m = true) :
    Total F h Q C (p :: P) (m + n) (lo' + lo) (hi' + hi) :=
  T.cons B (Nat.eq_of_beq_eq_true hm)

/-- **The value of the finite sum**, for the step `a / b`: the test compares it with `v / 2 ^ q`, up
to `e / 2 ^ q`. -/
theorem nodeSum_of_total {F : ℕ → Rule} {g : Grid} {P : List (Piece Cell)} {Q C n lo hi a b q : ℕ}
    {v e : ℤ} (T : Total F ((a : ℝ) / b) Q C P n lo hi) (hs : g.step = (a : ℚ) / b)
    (hP : piecesOk g.left g.right (fun k => cells (g.shape k)) P = true)
    (h : decide (0 < b ∧ (v - e) * b * 2 ^ Q ≤ a * ((lo : ℤ) - n * C) * 2 ^ q ∧
      a * ((hi : ℤ) - n * C) * 2 ^ q ≤ (v + e) * b * 2 ^ Q) = true) :
    NodeSum (family F) g ((v : ℝ) / 2 ^ q) ((e : ℝ) / 2 ^ q) := by
  obtain ⟨h₁, h₂, h₃⟩ := of_decide_eq_true h
  have hs' : (g.step : ℝ) = (a : ℝ) / b := by rw [hs]; push_cast; rfl
  rw [← hs'] at T
  exact T.nodeSum hP h₁ hs h₂ h₃

end QED.FourLoop.SetFourA.Num.NodeRow
end
