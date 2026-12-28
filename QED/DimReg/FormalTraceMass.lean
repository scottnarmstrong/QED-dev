/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix
public import Mathlib.RingTheory.Derivation.Basic

/-!
# A repeated propagator, and the derivative in the mass

* `wordTrace_repeat`: **two equal numerators of propagators next to each other**: since the square
  of `slash v` is `-v²`, the square of `M - slash v` is `2 M (M - slash v) - (v² + M²)`;
* `cutProp`, `propMom`: the word without the propagator number `c`, and the momentum of this
  propagator;
* `derivative_wordTrace`: **the derivative in the mass** is the sum of the traces in which one
  propagator is left out.
-/

@[expose] public section

open Finset

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R]

/-- **Two equal propagators next to each other.** -/
theorem wordTrace_repeat (d M : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (v : V)
    (a c : List (Factor V)) (hp : ∀ q, countF q (a ++ c) = 0 ∨ countF q (a ++ c) = 2) :
    wordTrace d B M (a ++ .prop v :: .prop v :: c) =
      2 * M * wordTrace d B M (a ++ .prop v :: c) -
        (B v v + M ^ 2) * wordTrace d B M (a ++ c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_prop]
  rw [sub_eq_add_neg, ← neg_mul, ← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ?_
  simp only [← ev_mul, ← ev_add]
  refine ev_congr fun k hk => ?_
  have h0 : Paired (l ++ k) := fun q => by
    have := hp q
    rw [count_append, hl, hk]
    rwa [countF, List.countP_append] at this
  linear_combination letterTrace_vec_vec d hB l k v h0

/-- The word without the propagator number `c`. -/
def cutProp : ℕ → List (Factor V) → List (Factor V)
  | _, [] => []
  | c, .site z :: w => .site z :: cutProp c w
  | 0, .prop _ :: w => w
  | c + 1, .prop v :: w => .prop v :: cutProp c w

/-- The momentum of the propagator number `c`. -/
def propMom [Zero V] : ℕ → List (Factor V) → V
  | _, [] => 0
  | c, .site _ :: w => propMom c w
  | 0, .prop v :: _ => v
  | c + 1, .prop _ :: w => propMom c w

/-- A word is the product of the factors before a propagator, the propagator, and the rest. -/
theorem exists_split_prop [Zero V] {c : ℕ} {l : List (Factor V)}
    (hc : c < propCount (fun _ => true) l) : ∃ a b, l = a ++ .prop (propMom c l) :: b ∧
      cutProp c l = a ++ b := by
  induction l generalizing c with
  | nil => exact absurd hc (Nat.not_lt_zero c)
  | cons z l ih =>
    rcases z with z | v
    · obtain ⟨a, b, h1, h2⟩ := ih (c := c) hc
      exact ⟨.site z :: a, b, congrArg _ h1, congrArg _ h2⟩
    · rcases c with _ | c
      · exact ⟨[], l, rfl, rfl⟩
      · obtain ⟨a, b, h1, h2⟩ := ih (c := c) (by
          simp only [propCount, ite_true] at hc
          omega)
        exact ⟨.prop v :: a, b, congrArg _ h1, congrArg _ h2⟩

/-- The derivative of a sum over the terms of a word that is multiplied out. -/
theorem derivation_ev (δ : Derivation ℤ R R) (M : R) {f : List (Letter V) → R}
    (hf : ∀ l, δ (f l) = 0) (w : List (Factor V)) :
    δ (ev f M w) = δ M * ∑ c ∈ range (propCount (fun _ => true) w), ev f M (cutProp c w) := by
  induction w generalizing f with
  | nil => rw [ev_nil, hf, propCount, range_zero, sum_empty, mul_zero]
  | cons z w ih =>
    rcases z with z | v
    · rw [ev_site, ih fun l => hf _]
      simp only [propCount, cutProp, ev_site]
    · have h1 (w' : List (Factor V)) :
          ev f M (.prop v :: w') = M * ev f M w' - ev (fun l => f (.vec v :: l)) M w' := by
        have h := ev_add (fun l => M * f l) (fun l => -1 * f (.vec v :: l)) M w'
        rw [ev_mul, ev_mul] at h
        rw [ev_prop, sub_eq_add_neg, ← neg_one_mul, ← h]
        exact congrArg (ev · M w') (funext fun l => by ring)
      rw [h1, map_sub, Derivation.leibniz, ih hf, ih fun l => hf _, propCount, ite_eq_left rfl,
        add_comm 1, sum_range_succ']
      simp only [cutProp, h1, sum_sub_distrib, ← mul_sum, smul_eq_mul]
      ring

/-- A derivation that is zero on the dimension and the scalar products is zero on the traces. -/
theorem derivation_letterTrace (δ : Derivation ℤ R R) {d : R} {B : V → V → R}
    (hB : ∀ v w, δ (B v w) = 0) (hd : δ d = 0) (l : List (Letter V)) :
    δ (letterTrace d B l) = 0 := by
  induction l using word_induction with
  | h0 => rw [letterTrace_nil]; exact_mod_cast δ.map_natCast 4
  | h a l ih =>
    rw [letterTrace, map_sum]
    refine sum_eq_zero fun j _ => ?_
    have h1 : δ (letterTrace d B (joined a l[j] (l.eraseIdx j))) = 0 := ih _ (by
      rw [length_joined, List.length_eraseIdx_of_lt j.2]
      have := j.2
      omega)
    have h2 : δ (pairing d B a l[j]) = 0 := by
      rcases a with v | q <;> rcases l[j] with w | r
      · exact hB v w
      · exact δ.map_one_eq_zero
      · exact δ.map_one_eq_zero
      · rw [pairing]
        split_ifs
        · exact hd
        · exact δ.map_one_eq_zero
    have h3 : δ ((-1) ^ (j.val + 1)) = 0 := by
      rcases neg_one_pow_eq_or R (j.val + 1) with h | h <;> rw [h]
      · exact δ.map_one_eq_zero
      · rw [map_neg, δ.map_one_eq_zero, neg_zero]
    rw [Derivation.leibniz, Derivation.leibniz, h1, h2, h3]
    simp only [smul_zero, add_zero]

/-- **The derivative in the mass.** -/
theorem derivative_wordTrace (δ : Derivation ℤ R R) (d M : R) {B : V → V → R}
    (hB : ∀ v w, δ (B v w) = 0) (hd : δ d = 0) (l : List (Factor V)) :
    δ (wordTrace d B M l) = δ M * ∑ c ∈ range (propCount (fun _ => true) l),
      wordTrace d B M (cutProp c l) :=
  derivation_ev δ M (derivation_letterTrace δ hB hd) l

end QED.DimReg.FormalTrace

end
