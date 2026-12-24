/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveSum

/-!
# Set (e), master I₄: collection of density terms

Density terms with the same outer part, reciprocal word and weight are
collected into one group. The common denominator in `z` is
`z ^ 2 * (1 - z) ^ 2 * (1 - 2 * z)`.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- A multiple of one ray word times a zeta constant. -/
def I4P2RayTree.leaf (c : ℤ) : List I4RayLetter → I4P2RayTree
  | [] => .node c .nil .nil .nil .nil
  | .harmonic .zero :: u => .node 0 (leaf c u) .nil .nil .nil
  | .harmonic .one :: u => .node 0 .nil (leaf c u) .nil .nil
  | .harmonic .negOne :: u => .node 0 .nil .nil (leaf c u) .nil
  | .quadratic :: u => .node 0 .nil .nil .nil (leaf c u)

private theorem i4_p2_ray_eval_leaf (F : List I4RayLetter → ℝ) (c : ℤ) (m : ℕ)
    (u : List I4RayLetter) :
    (I4P2RayTree.leaf c u).eval F (u.length + m) = c * i4P2RayZeta m * F u := by
  have h (G : List I4RayLetter → ℝ) (n : ℕ) : I4P2RayTree.nil.eval G n = 0 :=
    I4P2RayTree.eval_of_isZero G n rfl
  induction u generalizing F with
  | nil =>
    cases m <;> simp [I4P2RayTree.leaf, I4P2RayTree.eval, i4P2RayZeta, h]
  | cons a u ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases a with (_ | _ | _) | _ <;>
      simp only [I4P2RayTree.leaf, I4P2RayTree.eval, ih, h, Int.cast_zero, zero_mul, zero_add,
        add_zero]

theorem I4P2RayTree.value_leaf (c : ℤ) (m : ℕ) (u : List I4RayLetter) (x : ℝ) :
    (leaf c u).value (u.length + m) x = c * i4P2RayZeta m * i4RayWord u x :=
  i4_p2_ray_eval_leaf _ c m u

namespace I4P2RayGroup

/-- Equality of outer part, word and weight. -/
def same (g h : I4P2RayGroup) : Bool :=
  Nat.beq g.weight h.weight && (decide (g.word = h.word) && decide (g.part = h.part))

/-- Insert a group, adding coefficients of equal keys. -/
def insert (g : I4P2RayGroup) : List I4P2RayGroup → List I4P2RayGroup
  | [] => [g]
  | h :: L => bif g.same h then { h with coeff := g.coeff.add h.coeff } :: L
      else h :: insert g L

/-- Sum of the groups against a functional of outer part and word. -/
noncomputable def pair (z x : ℝ) (Φ : I4P2RayPart → List I4OuterRoot → ℝ)
    (L : List I4P2RayGroup) : ℝ :=
  (L.map fun g => g.coeff.value g.weight z x * Φ g.part g.word).sum

theorem pair_insert (z x : ℝ) (Φ : I4P2RayPart → List I4OuterRoot → ℝ) (g : I4P2RayGroup)
    (L : List I4P2RayGroup) :
    pair z x Φ (insert g L) = g.coeff.value g.weight z x * Φ g.part g.word + pair z x Φ L := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    unfold insert
    cases hs : g.same h
    · simp only [Bool.cond_false]
      change _ + pair z x Φ (insert g L) = _ + (_ + pair z x Φ L)
      rw [ih]
      ring
    · simp only [Bool.cond_true]
      simp only [same, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hs
      obtain ⟨h₁, h₂, h₃⟩ := hs
      simp only [pair, List.map_cons, List.sum_cons, I4P2RayPoly.value_add, ← h₁, ← h₂, ← h₃]
      ring

end I4P2RayGroup

end QED.ThreeLoopE

end
