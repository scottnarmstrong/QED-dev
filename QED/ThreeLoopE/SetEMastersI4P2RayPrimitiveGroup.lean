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

/-- Position of a root. -/
def rootCode : I4OuterRoot → ℕ
  | .zero => 1
  | .left => 2
  | .right => 3
  | .one => 4
  | .prod => 5

/-- Position of an outer part. -/
def partCode : I4P2RayPart → ℕ
  | .one => 6
  | .lin => 7
  | .pole e => rootCode e

/-- Equality of words by positions. -/
def sameWord : List I4OuterRoot → List I4OuterRoot → Bool
  | [], [] => true
  | a :: u, b :: v => bif Nat.beq (rootCode a) (rootCode b) then sameWord u v else false
  | _, _ => false

/-- Equality of outer part, word and weight. -/
def same (g h : I4P2RayGroup) : Bool :=
  bif Nat.beq (partCode g.part) (partCode h.part) then
    bif sameWord g.word h.word then Nat.beq g.weight h.weight else false
  else false

private theorem eq_of_rootCode {a b : I4OuterRoot} (h : Nat.beq (rootCode a) (rootCode b) = true) :
    a = b := by
  revert h
  cases a <;> cases b <;> decide

private theorem eq_of_partCode {a b : I4P2RayPart} (h : Nat.beq (partCode a) (partCode b) = true) :
    a = b := by
  revert h
  rcases a with _ | _ | (_ | _ | _ | _ | _) <;> rcases b with _ | _ | (_ | _ | _ | _ | _) <;> decide

private theorem eq_of_sameWord : ∀ {u v : List I4OuterRoot}, sameWord u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameWord] at h
  | _ :: _, [], h => by simp [sameWord] at h
  | a :: u, b :: v, h => by
    simp only [sameWord, Bool.cond_false_right, Bool.and_eq_true] at h
    rw [eq_of_rootCode h.1, eq_of_sameWord h.2]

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
      simp only [same, Bool.cond_false_right, Bool.and_eq_true] at hs
      have h₁ := Nat.eq_of_beq_eq_true hs.2.2
      have h₂ := eq_of_sameWord hs.2.1
      have h₃ := eq_of_partCode hs.1
      simp only [pair, List.map_cons, List.sum_cons, I4P2RayPoly.value_add, ← h₁, ← h₂, ← h₃]
      ring

end I4P2RayGroup

end QED.ThreeLoopE

end
