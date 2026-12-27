/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceSystem
public import QED.FourLoop.SetTwoB.TwinSpaceBalance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first order system of the fifty-four functions

The rows of the forty finite parts are the relations between the forms with their boundary terms;
the other fourteen rows are the system of the values at `t = s` and of their products with the
angle.
-/

@[expose] public section

open Real Set
namespace QED.ChainPilot.Twin.Space.Sys
noncomputable section
open Tele (Coef root)
variable {s x : ℝ}

/-! ### Sums over the rows -/

/-- The sum of a list of coefficients times the values `v`. -/
def rowSum {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : List (Fin n × Coef) → ℝ
  | [] => 0
  | r :: l => r.2.val x * v r.1 + rowSum x v l

theorem sum_entry {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : ∀ l : List (Fin n × Coef),
    ∑ j, entryOf l j x * v j = rowSum x v l
  | [] => by simp [entryOf, rowSum]
  | r :: l => by
    have ih := sum_entry x v l
    simp only [entryOf, rowSum, ← ih, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp

theorem sum_entryAt (x : ℝ) (v : Fin 40 → ℝ) : ∀ l : List (Fin 40 × Coef),
    ∑ j, Tele.entryAt l j x * v j = rowSum x v l
  | [] => by simp [Tele.entryAt, rowSum]
  | r :: l => by
    have ih := sum_entryAt x v l
    simp only [Tele.entryAt, rowSum, ← ih, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp

theorem rowSum_append {n : ℕ} (x : ℝ) (v : Fin n → ℝ) (q : List (Fin n × Coef)) :
    ∀ l, rowSum x v (l ++ q) = rowSum x v l + rowSum x v q
  | [] => (zero_add _).symm
  | r :: l => by simp only [List.cons_append, rowSum, rowSum_append x v q l, add_assoc]

theorem rowSum_map {n m : ℕ} (x : ℝ) (v : Fin n → ℝ) (f : Fin m → Fin n) :
    ∀ l : List (Fin m × Coef), rowSum x v (l.map fun r => (f r.1, r.2)) = rowSum x (v ∘ f) l
  | [] => rfl
  | r :: l => by simp only [List.map, rowSum, rowSum_map x v f l, Function.comp_apply]

theorem outer_part (s : ℝ) : outer s ∘ Fin.castAdd 14 = fun k => part k s :=
  funext fun k => Fin.append_left (m := 40) (fun k => part k s) (rim s) k

theorem outer_rim (s : ℝ) : outer s ∘ Fin.natAdd 40 = rim s :=
  funext fun k => Fin.append_right (m := 40) (fun k => part k s) (rim s) k

/-- A row of coefficients applied to the fifty-four functions. -/
theorem joinRow_sum (s x : ℝ) (l : List (Fin 40 × Coef)) (m : List (Fin 14 × Coef)) :
    ∑ j, entryOf (joinRow l m) j x * outer s j =
      rowSum x (fun k => part k s) l + rowSum x (rim s) m := by
  rw [sum_entry, joinRow, rowSum_append, rowSum_map, rowSum_map, outer_part, outer_rim]

theorem rim_edges (s : ℝ) : rim s = fun j => Ends.edges j s := by
  funext j; fin_cases j <;> first | rfl | exact mul_one _

theorem rowSum_bound (s : ℝ) : ∀ l, rowSum (root s) (rim s) l = Ends.boundVal s l
  | [] => rfl
  | r :: l => by rw [rowSum, rowSum_bound s l, rim_edges]; rfl

theorem bound_eq (k : Fin 40) : bound k = Ends.boundRow k := by fin_cases k <;> rfl

/-! ### The last fourteen rows -/

local macro "edge_tac" : tactic => `(tactic| (
  have hx := Tele.root_pos ‹0 < s›
  have hm := (sub_pos.mpr (Tele.root_lt ‹0 < s›)).ne'
  have p := Tele.phi_root ‹0 < s›
  have q := Tele.disc_root ‹0 < s›
  have e₀ := Tele.eq_root ‹0 < s›
  simp only [rowSum, edgeTable, edgeTable0, edgeTable1, edgeTable2, edgeTable3, edgeTable4,
    edgeTable5, edgeTable6, edgeTable7, edgeTable8, edgeTable9, edgeTable10, edgeTable11,
    edgeTable12, edgeTable13, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceCastAdd, Fin.reduceNatAdd, Fin.sum_univ_seven, Ends.edges, Edge.edgeRow, Edge.edge,
    Edge.twoAt, Edge.rightAt, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Coef.val, Rows.val₁, p, q, Tele.angle]
  try push_cast
  try generalize Diag.joined 1 s s = a
  try generalize Diag.joined 3 s s = b
  try generalize Diag.joined 4 s s = c
  try generalize Diag.joined 5 s s = d
  try generalize Diag.joined 6 s s = e
  try generalize Edge.bend s = f
  try generalize arsinh (√s / 2) = l
  generalize root s = x at *
  have hl : 1 + x ≠ 0 := by positivity
  have h₂ : 1 + x ^ 2 ≠ 0 := by positivity
  have h₃ : 1 - x + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (1 - x)]
  have h₅ : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero hm hl
  have e₁ : s + 1 = (1 - x + x ^ 2) / x := by rw [e₀]; field_simp; ring
  have e₂ : s + 2 = (1 + x ^ 2) / x := by rw [e₀]; field_simp; ring
  have e₄ : s + 4 = (1 + x) ^ 2 / x := by rw [e₀]; field_simp; ring
  try simp only [e₁, e₂, e₄]
  try rw [e₀]
  try field_simp
  try ring))

theorem edge_rows (hs : 0 < s) (k : Fin 7) :
    rowSum (root s) (rim s) (edgeTable (Fin.castAdd 7 k)) =
      ∑ j, Edge.edgeRow s k j * Edge.edge j s := by
  rw [rim_edges]
  fin_cases k <;> edge_tac

theorem edge_log_rows (hs : 0 < s) (k : Fin 7) :
    rowSum (root s) (rim s) (edgeTable (Fin.natAdd 7 k)) =
      ∑ j, Edge.edgeRow s k j * (2 * arsinh (√s / 2) * Edge.edge j s) +
        (disc s)⁻¹ * Edge.edge k s := by
  rw [rim_edges]
  fin_cases k <;> edge_tac

theorem rim_deriv (hs : 0 < s) (k : Fin 14) :
    HasDerivAt (fun s => rim s k) (rowSum (root s) (rim s) (edgeTable k)) s := by
  refine Fin.addCases (m := 7) (n := 7) (motive := fun k =>
    HasDerivAt (fun s => rim s k) (rowSum (root s) (rim s) (edgeTable k)) s) (fun k => ?_)
    (fun k => ?_) k
  · rw [edge_rows hs]
    have e : (fun s => rim s (Fin.castAdd 7 k)) = Edge.edge k :=
      funext fun s => Fin.append_left _ _ k
    rw [e]
    exact Edge.edge_system hs k
  · rw [edge_log_rows hs]
    have e : (fun s => rim s (Fin.natAdd 7 k)) = fun s => 2 * arsinh (√s / 2) * Edge.edge k s :=
      funext fun s => Fin.append_right _ _ k
    rw [e]
    exact Edge.edge_log_system hs k

/-! ### The system -/

/-- **The first order system of the fifty-four functions.** -/
theorem systemStatement : SystemStatement := by
  intro s hs k
  refine Fin.addCases (m := 40) (n := 14) (motive := fun k =>
    HasDerivAt (fun s => outer s k) (∑ l, sysMatrix k l s * outer s l) s) (fun k => ?_)
    (fun k => ?_) k
  · have r : sysRow (Fin.castAdd 14 k) = joinRow (Tele.row k) (bound k) := Fin.append_left _ _ k
    have e : (fun s => outer s (Fin.castAdd 14 k)) = part k :=
      funext fun s => Fin.append_left _ _ k
    simp only [sysMatrix, r]
    rw [e, joinRow_sum, rowSum_bound, bound_eq, ← sum_entryAt]
    exact Ends.finite_system hs part_finite k
  · have r : sysRow (Fin.natAdd 40 k) = joinRow [] (edgeTable k) := Fin.append_right _ _ k
    have e : (fun s => outer s (Fin.natAdd 40 k)) = fun s => rim s k :=
      funext fun s => Fin.append_right _ _ k
    simp only [sysMatrix, r]
    rw [e, joinRow_sum, rowSum, zero_add]
    exact rim_deriv hs k

end
end QED.ChainPilot.Twin.Space.Sys
end
