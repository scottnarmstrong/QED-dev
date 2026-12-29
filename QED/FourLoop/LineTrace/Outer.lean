/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceInner
import Mathlib.Tactic.LinearCombination

/-!
# The outer factors of the Pauli projection

The projection of a vertex on its anomalous magnetic moment uses the numerators `1 - slash p` of
the outer electron at rest, and a sum over the directions orthogonal to `p`. This sum is the sum
over all directions plus the term with `p`, because the square of `p` is `-1`. Here the indices of
the projection are contracted.

* `outer_rest`: the part at transfer zero has only three words;
* `outer_kick`: in the part of the first order in the transfer, the terms with `p` cancel.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R] (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) {p : V}
  (hp : B p p = -1) {x y : ℕ} {W : List (Factor V)}

include hB in
/-- Three letters with a contracted pair, in a word. -/
private theorem idx_three (hxy : y ≠ x) (u m : List (Letter V)) (h : Paired (.idx x :: (u ++ m)))
    (hy : count y (u ++ m) = 0) :
    letterTrace d B (u ++ .idx x :: .idx y :: .idx y :: m) =
        -d * letterTrace d B (u ++ .idx x :: m) ∧
      letterTrace d B (u ++ .idx y :: .idx y :: .idx x :: m) =
        -d * letterTrace d B (u ++ .idx x :: m) ∧
      letterTrace d B (u ++ .idx y :: .idx x :: .idx y :: m) =
        (d - 2) * letterTrace d B (u ++ .idx x :: m) := by
  have h1 : Paired (u ++ .idx x :: m) := fun q => by simpa [count_append, add_assoc] using h q
  have h2 : count y (u ++ .idx x :: m) = 0 := by
    simpa [count_append, hxy.symm] using hy
  have hu : count y u = 0 ∧ count y m = 0 := by rw [count_append] at hy; omega
  have e1 := letterTrace_idx_idx d hB (u ++ [.idx x]) m y (by simpa using h1) (by simpa using h2)
  have e2 := letterTrace_idx_idx d hB u (.idx x :: m) y h1 h2
  have h3 : Paired (.idx y :: .idx x :: (u ++ .idx y :: m)) := fun q => by
    have := h q
    by_cases hq : y = q
    · subst hq
      right
      simp [count_append, count_idx, hu.1, hu.2, hxy.symm]
    · simpa [count_append, count_idx, hq] using this
  have e3 := letterTrace_swap_idx_idx d hB u (.idx y :: m) hxy h3
  rw [List.map_append, List.map_cons, put_eq_self hu.1, put_eq_self hu.2, Letter.put,
    ite_eq_left rfl] at e3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1
  exact ⟨e1, e2, by linear_combination e3 - e1⟩

include hB hp

/-- Two neighbouring outer momenta. -/
private theorem vec_two (u m : List (Letter V)) (h : Paired (u ++ m)) :
    letterTrace d B (u ++ .vec p :: .vec p :: m) = letterTrace d B (u ++ m) := by
  rw [letterTrace_vec_vec d hB u m p h, hp]; ring

/-- **The Pauli projection at transfer zero**, for the external vertex `x`. The index `y` is the
direction that is summed over. -/
theorem outer_rest (hxy : y ≠ x) (hW : PairedF (.site (.idx x) :: W)) (hy : countF y W = 0) :
    let T (F : List (Factor V)) := wordTrace d B 1 (F ++ W)
    let S (a : Letter V) := T [.prop p, .site (.idx x), .site a, .site a] -
      T [.prop p, .site a, .site (.idx x), .site a] -
      T [.site a, .site (.idx x), .site a, .prop p] + T [.site a, .site a, .site (.idx x), .prop p]
    S (.idx y) + S (.vec p) + 2 * (d - 1) ^ 2 * T [.prop p, .site (.idx x), .prop p] =
      -((2 * d - 4) * (T [.site (.idx x), .prop p] + T [.prop p, .site (.idx x)]) +
        (4 * d - 2 * d ^ 2) * T [.prop p, .site (.idx x), .prop p]) := by
  intro T S
  simp only [S, T, wordTrace_eq_ev, List.cons_append, List.nil_append, ev_prop, ev_site]
  rw [← sub_eq_zero, sub_neg_eq_add]
  simp only [← ev_mul, ← ev_add, sub_eq_add_neg, ← neg_one_mul (ev _ _ _)]
  rw [← ev_zero (M := (1 : R)) W]
  refine ev_congr fun l hl => ?_
  have h0 : Paired (.idx x :: l) := fun q => by
    have := hW q
    rw [countF, List.countP_cons, ← countF, ← hl] at this
    simpa [count_idx] using this
  have hy' : count y l = 0 := by rw [hl, hy]
  have hv (u : List (Letter V)) (n : ℕ) (e : List.replicate n (.vec p) = u) (m : List (Letter V))
      (k : ℕ) (f : List.replicate k (.vec p) ++ l = m) : count y (u ++ m) = 0 ∧
        Paired (.idx x :: (u ++ m)) ∧ Paired (u ++ .idx x :: m) := by
    have h1 (n q : ℕ) : count q (List.replicate n (Letter.vec p)) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, count_vec, ih]
    subst e f
    refine ⟨by simp only [count_append, h1, hy'], fun q => ?_, fun q => ?_⟩ <;>
      simpa [count_append, count_idx, h1] using h0 q
  have a1 := hv [] 0 rfl l 0 rfl
  have a2 := hv [.vec p] 1 rfl l 0 rfl
  have a3 := hv [] 0 rfl (.vec p :: l) 1 rfl
  obtain ⟨b1, b2, b3⟩ := idx_three d hB hxy [] l a1.2.1 a1.1
  obtain ⟨c1, _, c3⟩ := idx_three d hB hxy [.vec p] l a2.2.1 a2.1
  obtain ⟨_, e2, e3⟩ := idx_three d hB hxy [] (.vec p :: l) a3.2.1 a3.1
  have f1 := vec_two d hB hp [.idx x] l a1.2.2
  have f2 := vec_two d hB hp [.vec p, .idx x] l a2.2.2
  have f3 := vec_two d hB hp [] (.idx x :: l) a1.2.2
  have f4 := vec_two d hB hp [] (.idx x :: .vec p :: l) a3.2.2
  simp only [List.cons_append, List.nil_append] at b1 b2 b3 c1 c3 e2 e3 f1 f2 f3 f4
  rw [b1, b2, b3, c1, c3, e2, e3, f1, f2, f3, f4]
  ring

/-- **The first order in the transfer**: the terms with the outer momentum in the place of the
index cancel, for every rest `W'` of the word. -/
theorem outer_kick {W' : List (Factor V)} (hW : PairedF (.site (.idx x) :: W')) :
    wordTrace d B 1 ([.prop p, .site (.vec p), .site (.idx x), .prop p] ++ W') -
      wordTrace d B 1 ([.prop p, .site (.idx x), .site (.vec p), .prop p] ++ W') = 0 := by
  simp only [wordTrace_eq_ev, List.cons_append, List.nil_append, ev_prop, ev_site]
  simp only [← ev_mul, ← ev_add, sub_eq_add_neg, ← neg_one_mul (ev _ _ _)]
  rw [← ev_zero (M := (1 : R)) W']
  refine ev_congr fun l hl => ?_
  have h0 : Paired (.idx x :: l) := fun q => by
    have := hW q
    rw [countF, List.countP_cons, ← countF, ← hl] at this
    simpa [count_idx] using this
  have f1 := vec_two d hB hp [] (.idx x :: l) h0
  have f2 := vec_two d hB hp [] (.idx x :: .vec p :: l) fun q => by simpa [count_idx] using h0 q
  have f3 := vec_two d hB hp [.idx x] l h0
  have f4 := vec_two d hB hp [.vec p, .idx x] l fun q => by simpa [count_idx] using h0 q
  simp only [List.cons_append, List.nil_append] at f1 f2 f3 f4
  rw [f1, f2, f3, f4]
  ring

end QED.DimReg.FormalTrace
