/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The Ward identity for a word of any length

A word is a list of letters, the factors of a product along an open electron line, written from left
to right. A letter is a propagator, a vertex or a counterterm step. It has two values: `value` at
the momenta of the graph, and `moved`, where the momentum of a longitudinal photon is added. Two
more elements of the ring belong to it: `single`, the letter with one end of the longitudinal
photon, and `double`, the letter with both ends.

The Ward identity for a letter is `Letter.HasWard`: `single = value - moved`. It holds for
propagators (`ward_line`), vertices (`ward_vertex`) and counterterm steps (`ward_step`), and for the
external lines multiplied by the inverse propagator that amputates them (`ward_left`, `ward_right`).

The results are for lists of any length, with counterterm steps at any place, in any ring:
* `enterSum_eq`, `leaveSum_eq`: the sum over all places of one end is `value - moved` of the word;
* `pairSum_eq`: the sum over all pairs of places is `moved - value` of the word, plus the sum
  `restSum` of the insertions at momentum zero;
* `pairSum_legs`: the same for a word between two amputated external lines;
* `insertSum_smul`: the sum of the insertions of multiples of the letters themselves.

A sum over places is written as a sum over `splits L`, the list of all ways to write
`L = A ++ l :: B` (`mem_splits`).
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Ward

/-- A factor of a word, its value at the moved momentum, and its insertions of one end and of both
ends of a longitudinal photon. -/
structure Letter (R : Type*) where
  value : R
  moved : R
  single : R
  double : R

/-- `s` and `a` are inverse to each other. -/
def Inverse {R : Type*} [Ring R] (s a : R) : Prop := s * a = 1 ∧ a * s = 1

variable {R : Type*} [Ring R]

/-! ### Letters -/

namespace Letter

/-- The Ward identity for a letter. -/
def HasWard (l : Letter R) : Prop := l.single = l.value - l.moved

/-- What the insertion of both ends contains beside the difference of the two values. -/
def rest (l : Letter R) : R := l.double - (l.moved - l.value)

/-- A propagator `s`, with the value `t` at the moved momentum; `K` is the contracted vertex. -/
def line (s t K : R) : Letter R := ⟨s, t, s * K * t, s * K * t * K * s⟩

/-- A vertex. No end of the longitudinal photon sits on it. -/
def vertex (v : R) : Letter R := ⟨v, v, 0, 0⟩

/-- A counterterm step with the values `v` and `w`; `u` is the contracted counterterm vertex. No
counterterm has two photons. -/
def step (v w u : R) : Letter R := ⟨v, w, u, 0⟩

/-- The external line on the left, amputated by `a`; `t` is the propagator at the moved momentum. A
graph with both ends on this line is not one-particle irreducible. -/
def left (a t K : R) : Letter R := ⟨1, a * t, K * t, 0⟩

/-- The external line on the right, amputated by `a`. -/
def right (a t K : R) : Letter R := ⟨1, t * a, t * K, 0⟩

variable {s t a b K : R}

theorem ward_line (hs : Inverse s a) (ht : Inverse t b) (hK : K = b - a) :
    (line s t K).HasWard := by
  change s * K * t = s - t
  rw [hK, mul_sub, sub_mul, hs.1, one_mul, mul_assoc, ht.2, mul_one]

/-- The two orders of a line and its moved line give the same insertion. -/
theorem line_comm (hs : Inverse s a) (ht : Inverse t b) (hK : K = b - a) :
    t * K * s = s * K * t := by
  rw [show s * K * t = s - t from ward_line hs ht hK, hK, mul_sub, sub_mul, ht.1, one_mul,
    mul_assoc, hs.2, mul_one]

/-- For a propagator the remainder is the insertion at momentum zero. -/
theorem rest_line (hs : Inverse s a) (ht : Inverse t b) (hK : K = b - a) :
    (line s t K).rest = s * K * s := by
  have h1 : s * K * t = s - t := ward_line hs ht hK
  have h2 : t * K * s = s - t := (line_comm hs ht hK).trans h1
  change s * K * t * K * s - (t - s) = s * K * s
  rw [h1, sub_mul, sub_mul, h2]
  abel

theorem ward_vertex (v : R) : (vertex v).HasWard := (sub_self v).symm

theorem rest_vertex (v : R) : (vertex v).rest = 0 := by simp [rest, vertex]

theorem ward_step {v w u : R} (h : u = v - w) : (step v w u).HasWard := h

theorem rest_step {v w u : R} (h : u = v - w) : (step v w u).rest = u := by
  simp [rest, step, h]

theorem ward_left (ht : Inverse t b) (hK : K = b - a) : (left a t K).HasWard := by
  change K * t = 1 - a * t
  rw [hK, sub_mul, ht.2]

theorem ward_right (ht : Inverse t b) (hK : K = b - a) : (right a t K).HasWard := by
  change t * K = 1 - t * a
  rw [hK, mul_sub, ht.1]

end Letter

/-! ### Words -/

/-- The value of a word. -/
def value (L : List (Letter R)) : R := (L.map Letter.value).prod

/-- The value of a word at the moved momenta. -/
def moved (L : List (Letter R)) : R := (L.map Letter.moved).prod

@[simp] theorem value_nil : value ([] : List (Letter R)) = 1 := rfl
@[simp] theorem moved_nil : moved ([] : List (Letter R)) = 1 := rfl
@[simp] theorem value_cons (l : Letter R) (L : List (Letter R)) :
    value (l :: L) = l.value * value L := List.prod_cons
@[simp] theorem moved_cons (l : Letter R) (L : List (Letter R)) :
    moved (l :: L) = l.moved * moved L := List.prod_cons
@[simp] theorem value_append (L M : List (Letter R)) : value (L ++ M) = value L * value M := by
  simp [value]
@[simp] theorem moved_append (L M : List (Letter R)) : moved (L ++ M) = moved L * moved M := by
  simp [moved]

/-- All ways to write a list as `A ++ l :: B`. -/
def splits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | l :: L => ([], l, L) :: (splits L).map fun s => (l :: s.1, s.2)

theorem mem_splits {α : Type*} {L A B : List α} {l : α} :
    (A, l, B) ∈ splits L ↔ L = A ++ l :: B := by
  induction L generalizing A with
  | nil => simp [splits]
  | cons x L ih =>
    cases A with
    | nil => simp [splits, Prod.ext_iff, eq_comm]
    | cons y A =>
      simp only [splits, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
        List.mem_map, Prod.exists, List.cons.injEq, List.cons_append]
      constructor
      · rintro ⟨A', l', B', h, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, ih.mp h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨A, l, B, ih.mpr h, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem length_splits {α : Type*} (L : List α) : (splits L).length = L.length := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [splits, ih]

/-- The sum over all places of a word. -/
def placeSum {α : Type*} (F : List α → α → List α → R) (L : List α) : R :=
  ((splits L).map fun s => F s.1 s.2.1 s.2.2).sum

@[simp] theorem placeSum_nil {α : Type*} (F : List α → α → List α → R) : placeSum F [] = 0 := rfl

theorem placeSum_cons {α : Type*} (F : List α → α → List α → R) (l : α) (L : List α) :
    placeSum F (l :: L) = F [] l L + placeSum (fun A => F (l :: A)) L := by
  simp [placeSum, splits, Function.comp_def]

theorem placeSum_mul_left {α : Type*} (F : List α → α → List α → R) (c : R) (L : List α) :
    placeSum (fun A l B => c * F A l B) L = c * placeSum F L :=
  List.sum_map_mul_left ..

/-- The insertion of a function of the letter at every place of the word. -/
def insertSum (f : Letter R → R) (L : List (Letter R)) : R :=
  placeSum (fun A l B => value A * f l * value B) L

/-- One end of the longitudinal photon at every place; the other end is on the left of the word. The
letters on the left of the place are moved. -/
def enterSum (L : List (Letter R)) : R :=
  placeSum (fun A l B => moved A * l.single * value B) L

/-- One end at every place; the other end is on the right of the word. The letters on the right of
the place are moved. -/
def leaveSum (L : List (Letter R)) : R :=
  placeSum (fun A l B => value A * l.single * moved B) L

/-- Both ends at all pairs of places: either on two letters, and then the letters between them are
moved, or on the same letter. -/
def pairSum (L : List (Letter R)) : R :=
  placeSum (fun A l B => value A * l.single * enterSum B + value A * l.double * value B) L

/-- The sum of the insertions at momentum zero. -/
def restSum (L : List (Letter R)) : R := insertSum Letter.rest L

theorem insertSum_cons (f : Letter R → R) (l : Letter R) (L : List (Letter R)) :
    insertSum f (l :: L) = f l * value L + l.value * insertSum f L := by
  simp only [insertSum, placeSum_cons, value_nil, one_mul, value_cons, mul_assoc,
    placeSum_mul_left]

theorem enterSum_cons (l : Letter R) (L : List (Letter R)) :
    enterSum (l :: L) = l.single * value L + l.moved * enterSum L := by
  simp only [enterSum, placeSum_cons, moved_nil, one_mul, moved_cons, mul_assoc, placeSum_mul_left]

theorem leaveSum_cons (l : Letter R) (L : List (Letter R)) :
    leaveSum (l :: L) = l.single * moved L + l.value * leaveSum L := by
  simp only [leaveSum, placeSum_cons, value_nil, one_mul, value_cons, mul_assoc, placeSum_mul_left]

theorem pairSum_cons (l : Letter R) (L : List (Letter R)) :
    pairSum (l :: L) = l.single * enterSum L + l.double * value L + l.value * pairSum L := by
  simp only [pairSum, placeSum_cons, value_nil, one_mul, value_cons, mul_assoc, ← mul_add,
    placeSum_mul_left]

/-- The insertions into a product of two words. -/
theorem insertSum_append (f : Letter R → R) (L M : List (Letter R)) :
    insertSum f (L ++ M) = insertSum f L * value M + value L * insertSum f M := by
  induction L with
  | nil => simp [insertSum]
  | cons l L ih =>
    rw [List.cons_append, insertSum_cons, insertSum_cons, ih, value_append, value_cons]
    noncomm_ring

/-- **The Ward identity for one end**, the other end being on the left of the word. -/
theorem enterSum_eq {L : List (Letter R)} (h : ∀ l ∈ L, l.HasWard) :
    enterSum L = value L - moved L := by
  induction L with
  | nil => simp [enterSum]
  | cons l L ih =>
    rw [enterSum_cons, ih fun x hx => h x (.tail _ hx),
      show l.single = l.value - l.moved from h l (.head _), value_cons, moved_cons]
    noncomm_ring

/-- **The Ward identity for one end**, the other end being on the right of the word. -/
theorem leaveSum_eq {L : List (Letter R)} (h : ∀ l ∈ L, l.HasWard) :
    leaveSum L = value L - moved L := by
  induction L with
  | nil => simp [leaveSum]
  | cons l L ih =>
    rw [leaveSum_cons, ih fun x hx => h x (.tail _ hx),
      show l.single = l.value - l.moved from h l (.head _), value_cons, moved_cons]
    noncomm_ring

/-- **The Ward identity for both ends**, for a word of any length. -/
theorem pairSum_eq {L : List (Letter R)} (h : ∀ l ∈ L, l.HasWard) :
    pairSum L = moved L - value L + restSum L := by
  induction L with
  | nil => simp [pairSum, restSum, insertSum]
  | cons l L ih =>
    have hL : ∀ x ∈ L, x.HasWard := fun x hx => h x (.tail _ hx)
    have hd : l.double = l.moved - l.value + l.rest := by simp [Letter.rest]
    rw [pairSum_cons, ih hL, enterSum_eq hL, hd, restSum, restSum, insertSum_cons,
      show l.single = l.value - l.moved from h l (.head _), value_cons, moved_cons]
    noncomm_ring

/-- **Both ends on a word or on its two amputated external lines**, but not both on the same
external line. The factors `a * t` and `t' * a'` belong to external lines at the moved momentum. -/
theorem pairSum_legs {L : List (Letter R)} (h : ∀ l ∈ L, l.HasWard) {a t b K a' t' b' K' : R}
    (ht : Inverse t b) (hK : K = b - a) (ht' : Inverse t' b') (hK' : K' = b' - a') :
    pairSum (Letter.left a t K :: (L ++ [Letter.right a' t' K'])) =
      a * t * moved L * (t' * a') - a * t * value L - value L * (t' * a') + value L +
        restSum L := by
  have hl := Letter.ward_left ht hK
  have hr := Letter.ward_right ht' hK'
  have hw : ∀ l ∈ Letter.left a t K :: (L ++ [Letter.right a' t' K']), l.HasWard := by
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hl
    rcases List.mem_append.mp hm with hm | hm
    · exact h l hm
    · rw [List.mem_singleton.mp hm]; exact hr
  rw [pairSum_eq hw, restSum, insertSum_cons, insertSum_append, insertSum_cons]
  simp only [moved_cons, moved_append, value_cons, value_append, moved_nil, value_nil, mul_one,
    Letter.rest, Letter.left, Letter.right, one_mul, restSum, insertSum, placeSum_nil, mul_zero,
    add_zero, zero_sub]
  noncomm_ring

/-- **The insertion of multiples of the letters themselves.** This is the sum of the graphs in which
one letter is replaced by a counterterm that is a multiple of it. -/
theorem insertSum_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] (c : Letter R → 𝕜)
    (L : List (Letter R)) :
    insertSum (fun l => c l • l.value) L = (L.map c).sum • value L := by
  induction L with
  | nil => simp [insertSum]
  | cons l L ih => rw [insertSum_cons, ih]; simp [add_smul]

end QED.FourLoop.SetThree.Ward
end
