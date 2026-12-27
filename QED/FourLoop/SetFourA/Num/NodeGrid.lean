/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeChunk
public import QED.FourLoop.SetFourA.Num.NodeFamily
public import QED.FourLoop.SetFourA.Num.NodePiece
public import QED.FourLoop.SetFourA.Num.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite sum of the grid, one shape at a time

The rules are given by a function `F : ℕ → Rule`, one rule with rational nodes for each order;
`family F` is the family of the contract, and `isRule` its property. A `Cell` is a region in the
shapes: a part of the ratios with a rule, and an interval of the angular variable with a rule.

* `ratioPoints`, `anglePoints`: the nodes and weights of a cell in `r` and in `y`;
* `shapeTerm`: the contribution of one shape to a piece, a sum over neighbouring scales;
* `gridSum_eq`: the finite sum of the grid is the step times the sum over the pieces of the sums of
  `shapeTerm` over one index.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeGrid
open Finset NodeRule NodePiece

noncomputable section

/-! ### The rules -/

/-- The family of rules of the contract. -/
def family (F : ℕ → Rule) : RuleFamily := ⟨fun n => (F n).size, fun n => (F n).node, fun n =>
  (F n).weight⟩

/-- A tested rule has the property of the contract. -/
theorem isRule {R : Rule} {n E : ℕ} (h : R.test n E = true) :
    IsRule (n + 1) R.node R.weight (2 * (E + 1) / 2 ^ R.bits) where
  mem i := (R.point_facts h i).1
  pos i := (R.point_facts h i).2
  near k hk := by
    rw [R.sum_eq fun x => (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x]
    exact R.near h hk

theorem apply_eq (F : ℕ → Rule) (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : (family F).apply n a b f =
    (F n).sum fun x => (b - a) / 2 * f (a + (b - a) / 2 * (1 + x)) := by
  rw [← Rule.sum_eq, RuleFamily.apply]
  exact sum_congr rfl fun i _ => by
    change (b - a) / 2 * (F n).weight i * f (a + (b - a) / 2 * (1 + (F n).node i)) = _
    ring

theorem rule_sum_points (R : Rule) (f : ℝ → ℝ) :
    R.sum f = (R.points.map fun q => q.2 * f q.1).sum := by
  rw [← R.sum_eq]
  exact Fin.sum_univ_fun_getElem R.points fun q : ℝ × ℝ => q.2 * f q.1

/-- For an even function half of the rule is enough. -/
theorem rule_sum_abs (R : Rule) (f : ℝ → ℝ) : R.sum (fun x => f |x|) / 2 =
    (R.pairs.map fun p => (p.weight : ℝ) / 2 ^ R.bits * f ((p.node : ℝ) / 2 ^ R.bits)).sum := by
  rw [Rule.sum]
  induction R.pairs with
  | nil => simp
  | cons p l ih =>
    have h : 0 ≤ (p.node : ℝ) / 2 ^ R.bits := by positivity
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih, abs_neg, abs_of_nonneg h]
    ring

/-! ### The cells -/

/-- A region in the shapes: `long` tells the part of the ratios, `cut` is the logarithm of the
smallest ratio of the logarithmic part. -/
structure Cell where
  long : Bool
  cut : ℕ
  ratioOrder : ℕ
  panel : Panel
  order : ℕ
deriving DecidableEq

/-- The cells of the rule at one scale. -/
def cells (s : ShapeRule) : List Cell :=
  (s.panels.map fun p => ⟨false, s.cut, s.core, p.1, p.2⟩) ++
    if s.cut = 0 then [] else s.panels.map fun p => ⟨true, s.cut, s.long, p.1, p.2⟩

/-- The nodes and weights in the ratio `r`, for the measure `dr`. -/
def ratioPoints (F : ℕ → Rule) (c : Cell) : List (ℝ × ℝ) :=
  (F c.ratioOrder).points.map fun q =>
    if c.long then (Real.exp (-(c.cut / 2 * (1 + q.1))),
      c.cut / 2 * q.2 * Real.exp (-(c.cut / 2 * (1 + q.1))))
    else (Real.exp (-c.cut) / 2 * (1 + q.1), Real.exp (-c.cut) / 2 * q.2)

/-- The nodes and weights in `y`. -/
def anglePoints (F : ℕ → Rule) (n : ℕ) : Panel → List (ℝ × ℝ)
  | .full => (F (2 * n)).pairs.map fun p =>
      ((p.node : ℝ) / 2 ^ (F (2 * n)).bits, (p.weight : ℝ) / 2 ^ (F (2 * n)).bits)
  | .step p => (F n).points.map fun q =>
      ((1 / 5) ^ (p + 1) * (3 + 2 * q.1), 2 * (1 / 5) ^ (p + 1) * q.2)
  | .last p => (F n).points.map fun q => ((1 / 5) ^ p / 2 * (1 + q.1), (1 / 5) ^ p / 2 * q.2)

theorem panelSum_eq (F : ℕ → Rule) (n : ℕ) (x r : ℝ) (p : Panel) : panelSum (family F) n x r p =
    ((anglePoints F n p).map fun q => q.2 * edge x r q.1).sum := by
  rcases p with _ | p | p
  · rw [panelSum, apply_eq, anglePoints, List.map_map]
    have e : (fun t => ((1 : ℝ) - -1) / 2 * edge x r |(-1) + (1 - -1) / 2 * (1 + t)|) =
        fun t => edge x r |t| := by
      funext t
      rw [show (-1 : ℝ) + (1 - -1) / 2 * (1 + t) = t by ring]
      ring
    rw [e, rule_sum_abs _ (edge x r)]
    rfl
  · rw [panelSum, apply_eq, anglePoints, List.map_map, rule_sum_points]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    have e : ((1 : ℝ) / 5) ^ p = 5 * (1 / 5) ^ (p + 1) := by rw [pow_succ]; ring
    simp only [Function.comp_apply]
    rw [e, show (1 / 5 : ℝ) ^ (p + 1) + (5 * (1 / 5) ^ (p + 1) - (1 / 5) ^ (p + 1)) / 2 *
      (1 + q.1) = (1 / 5) ^ (p + 1) * (3 + 2 * q.1) by ring]
    ring
  · rw [panelSum, apply_eq, anglePoints, List.map_map, rule_sum_points]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, sub_zero, zero_add]
    ring

/-- The sum over the nodes of a cell at the scale `x`. -/
def cellSum (F : ℕ → Rule) (c : Cell) (x : ℝ) : ℝ :=
  ((ratioPoints F c).map fun q => q.2 *
    ((anglePoints F c.order c.panel).map fun q' => q'.2 * edge x q.1 q'.1).sum).sum

theorem sum_swap {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℝ) :
    (l.map fun a => (l'.map fun b => f a b).sum).sum =
      (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem shapeSum_eq (F : ℕ → Rule) (s : ShapeRule) (x : ℝ) :
    shapeSum (family F) s x = ((cells s).map (cellSum F · x)).sum := by
  have h (b : Bool) (n : ℕ) (g : ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ)
      (hu : ∀ c : Cell, c.long = b → c.cut = s.cut → c.ratioOrder = n →
        ratioPoints F c = (F n).points.map u) (hg : ∀ q, (u q).2 = q.2 * g q.1) :
      (F n).sum (fun t => g t * angularSum (family F) s x (u (t, 0)).1) =
        ((s.panels.map fun p => (⟨b, s.cut, n, p.1, p.2⟩ : Cell)).map (cellSum F · x)).sum ∨
          ∃ q : ℝ × ℝ, (u q).1 ≠ (u (q.1, 0)).1 := by
    by_cases hq : ∃ q : ℝ × ℝ, (u q).1 ≠ (u (q.1, 0)).1
    · exact Or.inr hq
    push Not at hq
    left
    rw [rule_sum_points, List.map_map]
    have e (p : Panel × ℕ) : (((cellSum F · x) ∘ fun p : Panel × ℕ =>
        (⟨b, s.cut, n, p.1, p.2⟩ : Cell)) p) = ((F n).points.map fun q => (u q).2 *
          panelSum (family F) p.2 x (u q).1 p.1).sum := by
      simp only [Function.comp_apply, cellSum]
      rw [hu _ rfl rfl rfl, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      rw [Function.comp_apply, panelSum_eq]
    rw [List.map_congr_left fun p _ => e p, ← sum_swap]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [List.sum_map_mul_left, hg, hq q, angularSum]
    ring
  rw [shapeSum, cells, List.map_append, List.sum_append, apply_eq, apply_eq]
  congr 1
  · refine Eq.trans ?_ ((h false s.core (fun _ => Real.exp (-s.cut) / 2) (fun q =>
      (Real.exp (-s.cut) / 2 * (1 + q.1), Real.exp (-s.cut) / 2 * q.2)) ?_ ?_).resolve_right ?_)
    · simp only [sub_zero, zero_add]
    · rintro ⟨_, _, _, _, _⟩ h₁ h₂ h₃
      simp only at h₁ h₂ h₃
      subst h₁ h₂ h₃
      simp [ratioPoints]
    · intro q; ring
    · simp
  · split_ifs with hc
    · simp [hc, Rule.sum]
    · refine Eq.trans ?_ ((h true s.long (fun t => s.cut / 2 * Real.exp (-(s.cut / 2 * (1 + t))))
        (fun q => (Real.exp (-(s.cut / 2 * (1 + q.1))),
          s.cut / 2 * q.2 * Real.exp (-(s.cut / 2 * (1 + q.1))))) ?_ ?_).resolve_right ?_)
      · simp only [sub_zero, zero_add, mul_assoc]
      · rintro ⟨_, _, _, _, _⟩ h₁ h₂ h₃
        simp only at h₁ h₂ h₃
        subst h₁ h₂ h₃
        simp [ratioPoints]
      · intro q; ring
      · simp

/-! ### One index for the shapes -/

/-- The number of nodes in `y` of a cell. -/
def Cell.width (F : ℕ → Rule) (c : Cell) : ℕ := (anglePoints F c.order c.panel).length

/-- The number of shapes of a cell. -/
def Cell.count (F : ℕ → Rule) (c : Cell) : ℕ := (ratioPoints F c).length * c.width F

/-- **The contribution of one shape to a piece.** -/
def shapeTerm (F : ℕ → Rule) (h : ℝ) (p : Piece Cell) (t : ℕ) : ℝ :=
  let q := (ratioPoints F p.cell).getD (t / p.cell.width F) 0
  let q' := (anglePoints F p.cell.order p.cell.panel).getD (t % p.cell.width F) 0
  q.2 * q'.2 * ∑ i ∈ range p.count, edge ((p.first + i : ℤ) * h) q.1 q'.1

theorem sum_getD {α : Type*} (l : List α) (d : α) (f : α → ℝ) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
    rfl

theorem piece_sum (F : ℕ → Rule) (h : ℝ) (p : Piece Cell) :
    ∑ i ∈ range p.count, cellSum F p.cell ((p.first + i : ℤ) * h) =
      ∑ t ∈ range (p.cell.count F), shapeTerm F h p t := by
  have e (i : ℕ) : cellSum F p.cell ((p.first + i : ℤ) * h) =
      ∑ a ∈ range (ratioPoints F p.cell).length, ∑ b ∈ range (p.cell.width F),
        ((ratioPoints F p.cell).getD a 0).2 *
          ((anglePoints F p.cell.order p.cell.panel).getD b 0).2 *
            edge ((p.first + i : ℤ) * h) ((ratioPoints F p.cell).getD a 0).1
              ((anglePoints F p.cell.order p.cell.panel).getD b 0).1 := by
    rw [cellSum, sum_getD _ 0]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_getD _ 0, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl fun i _ => e i, sum_comm]
  refine Eq.trans (sum_congr rfl fun a _ => ?_) (NodeChunk.sum_rows (fun a b =>
    ((ratioPoints F p.cell).getD a 0).2 *
      ((anglePoints F p.cell.order p.cell.panel).getD b 0).2 *
        ∑ i ∈ range p.count, edge ((p.first + i : ℤ) * h) ((ratioPoints F p.cell).getD a 0).1
          ((anglePoints F p.cell.order p.cell.panel).getD b 0).1) (p.cell.width F) _)
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [mul_sum]

/-- **The finite sum of the grid**, by pieces and shapes. -/
theorem gridSum_eq {F : ℕ → Rule} {g : Grid} {P : List (Piece Cell)}
    (h : piecesOk g.left g.right (fun k => cells (g.shape k)) P = true) :
    gridSum (family F) g = g.step *
      (P.map fun p => ∑ t ∈ range (p.cell.count F), shapeTerm F g.step p t).sum := by
  rw [gridSum]
  congr 1
  rw [sum_congr rfl fun k _ => shapeSum_eq F (g.shape k) _,
    pieces_sum h fun c k => cellSum F c (k * g.step)]
  congr 1
  exact List.map_congr_left fun p _ => piece_sum F g.step p

end
end QED.FourLoop.SetFourA.Num.NodeGrid
end
