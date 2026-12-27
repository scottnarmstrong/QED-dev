/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeRule
public import QED.Quadrature.EllipseRule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A tested rule as a family of nodes and weights

`Rule.points` is the list of all nodes with their weights, both signs written out; a node `0`,
whose pair has half of the weight, is written once. For a rule which
passes the test, `Rule.ellipse` is the hypothesis `Ellipse.Rule` of the error bounds for functions
holomorphic in an ellipse. The nodes lie in the open interval and the weights are positive.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRule
open Polynomial.Chebyshev QED.Quadrature

noncomputable section

/-- The nodes and weights of a pair. -/
def Pair.points (b : ℕ) (p : Pair) : List (ℝ × ℝ) :=
  if p.node = 0 then [(0, 2 * (p.weight : ℝ) / 2 ^ b)] else
    [((p.node : ℝ) / 2 ^ b, (p.weight : ℝ) / 2 ^ b), (-((p.node : ℝ) / 2 ^ b),
      (p.weight : ℝ) / 2 ^ b)]

/-- All nodes and weights. -/
def Rule.points (R : Rule) : List (ℝ × ℝ) := R.pairs.flatMap (Pair.points R.bits)

/-- The number of nodes. -/
def Rule.size (R : Rule) : ℕ := R.points.length

/-- The nodes. -/
def Rule.node (R : Rule) (i : Fin R.size) : ℝ := (R.points[i]).1

/-- The weights. -/
def Rule.weight (R : Rule) (i : Fin R.size) : ℝ := (R.points[i]).2

theorem Rule.sum_eq (R : Rule) (f : ℝ → ℝ) : ∑ i, R.weight i * f (R.node i) = R.sum f := by
  have h := Fin.sum_univ_fun_getElem R.points fun q : ℝ × ℝ => q.2 * f q.1
  refine h.trans ?_
  rw [Rule.points, Rule.sum]
  induction R.pairs with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [Pair.points]
    split_ifs with h₀
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h₀, Nat.cast_zero,
        zero_div, neg_zero]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

theorem Rule.point_facts {R : Rule} {n E : ℕ} (h : R.test n E = true) (i : Fin R.size) :
    R.node i ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < R.weight i := by
  have hi : R.points[i] ∈ R.points := List.getElem_mem _
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hi
  obtain ⟨h₁, h₂⟩ := (test_facts h).1 p hp
  have hD : (0 : ℝ) < 2 ^ R.bits := by positivity
  have h₁' : (p.node : ℝ) / 2 ^ R.bits < 1 := by
    rw [div_lt_one hD]; exact_mod_cast h₁
  have h₀ : 0 ≤ (p.node : ℝ) / 2 ^ R.bits := by positivity
  have h₂' : 0 < (p.weight : ℝ) / 2 ^ R.bits := div_pos (by exact_mod_cast h₂) hD
  rw [Rule.node, Rule.weight]
  generalize R.points[i] = q at hq ⊢
  rw [Pair.points] at hq
  split_ifs at hq with hp₀
  · rw [List.mem_singleton] at hq
    subst hq
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    change 0 < 2 * (p.weight : ℝ) / 2 ^ R.bits
    rw [mul_div_assoc]
    linarith
  · have hq' : q = ((p.node : ℝ) / 2 ^ R.bits, (p.weight : ℝ) / 2 ^ R.bits) ∨
        q = (-((p.node : ℝ) / 2 ^ R.bits), (p.weight : ℝ) / 2 ^ R.bits) := by
      simpa using hq
    rcases hq' with e | e <;> rw [e] <;> exact ⟨⟨by linarith, by linarith⟩, h₂'⟩

/-- **The hypothesis of the error bounds on an ellipse.** -/
theorem Rule.ellipse {R : Rule} {n E : ℕ} (h : R.test n E = true) :
    Ellipse.Rule Finset.univ R.node R.weight (2 * (n + 1))
      (fun _ => 2 * (E + 1) / 2 ^ R.bits) (2 + 2 * E / 2 ^ R.bits) where
  mem i _ := ⟨(R.point_facts h i).1.1.le, (R.point_facts h i).1.2.le⟩
  weight := by
    have e : ∑ i, |R.weight i| = 2 * ((weightSum R.pairs : ℝ) / 2 ^ R.bits) := by
      have h₁ := R.sum_eq fun _ => 1
      simp only [mul_one] at h₁
      rw [Finset.sum_congr rfl fun i _ => abs_of_pos (R.point_facts h i).2, h₁, Rule.sum,
        weightSum_eq]
      induction R.pairs with
      | nil => simp
      | cons p l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
        push_cast; ring
    have h₂ := (abs_le.mp (R.weights_near h)).2
    rw [e]
    have e₂ : 2 * (E : ℝ) / 2 ^ R.bits = 2 * (E / 2 ^ R.bits) := by ring
    linarith
  defect k hk := by
    rw [R.sum_eq fun x => (T ℝ (k : ℤ)).eval x, ← Ellipse.integral_chebyshev]
    exact R.near h hk

end
end QED.FourLoop.SetFourA.Num.NodeRule
end
