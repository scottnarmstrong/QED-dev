/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LineSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): identities for one line of a word

All identities hold at any place of a word, before any integration.

* `expand_plain`: a propagator, expanded at external momentum zero up to two factors of the
  external momentum;
* `expand_insert`: the same for a propagator with an insertion of the external momentum;
* `gain_later`, `gain_front`: a spatial insertion between two propagators has a factor of the
  photon momentum, after the sum over the index and the external momentum. The second place of the
  insertion follows later or stands in front;
* `sum_front`, `sum_later`: the same as sums over the two values of the insertion.
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (IsForm lineD one countF_site one_idx one_vec
  resolvent_right trace_prop_add trace_between trace_rest trace_project_sq trace_comm)

namespace QED.FourLoop.LoopD

variable {F V : Type*} [Field F] [AddCommGroup V] {B : V → V → F} (hB : IsForm B) (d : F)
  {p k : V} {a b c : List (Factor V)}

include hB

/-- **A propagator** up to two factors of the external momentum `p`. -/
theorem expand_plain (h : lineD B (p + k) ≠ 0) (h' : lineD B k ≠ 0) (hp : PairedF (a ++ c)) :
    (lineD B (p + k))⁻¹ * wordTrace d B 1 (a ++ .prop (p + k) :: c) =
      (lineD B k)⁻¹ * wordTrace d B 1 (a ++ .prop k :: c) -
        (lineD B k)⁻¹ ^ 2 * wordTrace d B 1 (a ++ .prop k :: .site (.vec p) :: .prop k :: c) +
          (lineD B k)⁻¹ ^ 2 * (lineD B (p + k))⁻¹ * wordTrace d B 1
            (a ++ .prop k :: .site (.vec p) :: .prop k :: .site (.vec p) ::
              .prop (p + k) :: c) := by
  rw [add_comm p k] at h ⊢
  have e1 := resolvent_right hB d h h' hp
  have e2 := resolvent_right hB d h h' (a := a ++ [.prop k, .site (.vec p)]) (c := c) fun q => by
    simpa [countF_append, countF_site] using hp q
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
  linear_combination e1 - (lineD B k)⁻¹ * e2

/-- **An insertion of the external momentum** into a propagator, in the same form. -/
theorem expand_insert (h : lineD B (p + k) ≠ 0) (h' : lineD B k ≠ 0) (hp : PairedF (a ++ c)) :
    (lineD B (p + k))⁻¹ ^ 2 *
        wordTrace d B 1 (a ++ .prop (p + k) :: .site (.vec p) :: .prop (p + k) :: c) =
      (lineD B k)⁻¹ ^ 2 * wordTrace d B 1 (a ++ .prop k :: .site (.vec p) :: .prop k :: c) -
        2 * ((lineD B k)⁻¹ ^ 2 * (lineD B (p + k))⁻¹ * wordTrace d B 1
          (a ++ .prop k :: .site (.vec p) :: .prop k :: .site (.vec p) :: .prop (p + k) :: c)) +
        (lineD B k)⁻¹ ^ 2 * (lineD B (p + k))⁻¹ ^ 2 * wordTrace d B 1
          (a ++ .prop k :: .site (.vec p) :: .prop k :: .site (.vec p) :: .prop (p + k) ::
            .site (.vec p) :: .prop (p + k) :: c) := by
  rw [add_comm p k] at h ⊢
  have e1 := resolvent_right hB d h h' (a := a) (c := .site (.vec p) :: .prop (k + p) :: c)
    fun q => by simpa [countF_append, countF_site] using hp q
  have e2 := resolvent_right hB d h h' (a := a ++ [.prop k, .site (.vec p)]) (c := c) fun q => by
    simpa [countF_append, countF_site] using hp q
  have e3 := resolvent_right hB d h h' (a := a ++ [.prop k, .site (.vec p)])
    (c := .site (.vec p) :: .prop (k + p) :: c) fun q => by
      simpa [countF_append, countF_site] using hp q
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e3
  linear_combination (lineD B (k + p))⁻¹ * e1 + (lineD B k)⁻¹ * e2 -
    (lineD B k)⁻¹ * (lineD B (k + p))⁻¹ * e3

/-- The factor of the photon momentum, for one insertion `z`. -/
theorem gain_one (z : Factor V) (hp : PairedF (a ++ z :: c)) :
    wordTrace d B 1 (a ++ .prop (p + k) :: z :: .prop (p + k) :: c) +
      wordTrace d B 1 (a ++ .site (.vec k) :: z :: .prop (p + k) :: c) +
        wordTrace d B 1 (a ++ .prop p :: z :: .site (.vec k) :: c) =
          wordTrace d B 1 (a ++ .prop p :: z :: .prop p :: c) := by
  have e1 := trace_prop_add hB d p k a (z :: .prop (p + k) :: c) fun q => by
    simpa [countF_append, countF, List.countP_cons] using hp q
  have e2 := trace_prop_add hB d p k (a ++ [.prop p, z]) c fun q => by
    simpa [countF_append, countF, List.countP_cons] using hp q
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
  linear_combination e1 + e2

/-- **A spatial insertion between two propagators**, with its second place later in the word. -/
theorem gain_later (hp1 : B p p = -1) {q : ℕ} (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) :
    let t (z : Factor V) := wordTrace d B 1 (a ++ .prop (p + k) :: z :: .prop (p + k) ::
        (b ++ z :: c)) + wordTrace d B 1 (a ++ .site (.vec k) :: z :: .prop (p + k) ::
        (b ++ z :: c)) + wordTrace d B 1 (a ++ .prop p :: z :: .site (.vec k) :: (b ++ z :: c))
    t (.site (.idx q)) + t (.site (.vec p)) = 0 := by
  intro t
  have e1 := gain_one hB d (p := p) (k := k) (a := a) (c := b ++ .site (.idx q) :: c)
    (.site (.idx q)) fun s => by
      have h1 := hp s
      simp only [countF_append, countF_site, one_idx, Nat.add_eq_zero_iff] at h1 hq ⊢
      by_cases e : q = s
      · subst e; simp [hq.1, hq.2.1, hq.2.2]
      · simpa [e] using h1
  have hv (s : ℕ) : countF s (a ++ (b ++ .site (.vec p) :: c)) = countF s (a ++ (b ++ c)) := by
    simp only [countF_append, countF_site, one_vec]; omega
  have e2 := gain_one hB d (p := p) (k := k) (a := a) (c := b ++ .site (.vec p) :: c)
    (.site (.vec p)) fun s => by
      have h1 := hp s
      simp only [countF_append, countF_site, one_vec] at h1 ⊢
      omega
  have e3 := trace_between hB d hp1 a b c hp hq
  have e4 := trace_rest hB d hp1 a (.prop p :: (b ++ .site (.vec p) :: c)) fun s => by
    have h1 := hp s
    simp only [countF_append, countF_site, countF_prop, one_vec] at h1 ⊢
    omega
  have e5 := trace_project_sq hB d hp1 a (b ++ .site (.vec p) :: c) fun s => by
    rw [hv]; exact hp s
  linear_combination e1 + e2 + e3 + e4 - e5

/-- **A spatial insertion between two propagators**, with its second place earlier in the word. -/
theorem gain_front (hp1 : B p p = -1) {q : ℕ} (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) :
    let t (z : Factor V) := wordTrace d B 1 (a ++ z :: (b ++ .prop (p + k) :: z :: .prop (p + k) ::
        c)) + wordTrace d B 1 (a ++ z :: (b ++ .site (.vec k) :: z :: .prop (p + k) :: c)) +
        wordTrace d B 1 (a ++ z :: (b ++ .prop p :: z :: .site (.vec k) :: c))
    t (.site (.idx q)) + t (.site (.vec p)) = 0 := by
  intro t
  -- the word is cyclic: the insertion between the propagators becomes the first one
  have e := gain_later hB d (p := p) (k := k) (a := []) (b := c ++ a) (c := b) hp1 (q := q)
    (fun s => by
      have h1 := hp s
      simp only [countF_append, countF_nil] at h1 ⊢
      omega) (by simp only [countF_append, countF_nil] at hq ⊢; omega)
  have h (z x y : Factor V) (hz : z = .site (.idx q) ∨ z = .site (.vec p))
      (hx : ∀ s, countF s [x] = 0) (hy : ∀ s, countF s [y] = 0) :
      wordTrace d B 1 (a ++ z :: (b ++ x :: z :: y :: c)) =
        wordTrace d B 1 ([] ++ x :: z :: y :: ((c ++ a) ++ z :: b)) := by
    have h1 := trace_comm hB d (a ++ z :: b) (x :: z :: y :: c) fun s => by
      have h2 := hp s
      have h3 := hx s
      have h4 := hy s
      have h5 : countF s (x :: z :: y :: c) = countF s [x] + (countF s [z] + (countF s [y] +
          countF s c)) := by
        rw [← countF_append, ← countF_append, ← countF_append]; rfl
      have h6 : countF s (z :: b) = countF s [z] + countF s b := by rw [← countF_append]; rfl
      rw [countF_append, countF_append, h5, h6, h3, h4]
      simp only [countF_append, Nat.add_eq_zero_iff] at h2 hq
      rcases hz with rfl | rfl
      · simp only [countF_site, one_idx, countF_nil]
        by_cases e : q = s
        · subst e; simp [hq.1, hq.2.1, hq.2.2]
        · simp only [e, ite_false]; omega
      · simp only [countF_site, one_vec, countF_nil]; omega
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
  have n1 (v : V) (s : ℕ) : countF s [Factor.prop v] = 0 := by simp [countF_prop, countF_nil]
  have n2 (v : V) (s : ℕ) : countF s [Factor.site (.vec v)] = 0 := by
    simp [countF_site, one_vec, countF_nil]
  simp only [t, h _ _ _ (.inl rfl) (n1 _) (n1 _), h _ _ _ (.inl rfl) (n2 _) (n1 _),
    h _ _ _ (.inl rfl) (n1 _) (n2 _), h _ _ _ (.inr rfl) (n1 _) (n1 _),
    h _ _ _ (.inr rfl) (n2 _) (n1 _), h _ _ _ (.inr rfl) (n1 _) (n2 _)]
  exact e

/-! ### Two spatial insertions -/

/-- The factors of a spatial insertion on the line `k`: twice a propagator, or the photon momentum
on one side. -/
def side (p k : V) : Fin 3 → Factor V × Factor V :=
  ![(.prop (p + k), .prop (p + k)), (.site (.vec k), .prop (p + k)), (.prop p, .site (.vec k))]

/-- The two values of a spatial insertion. -/
def spat (p : V) (q : ℕ) : Fin 2 → Factor V := ![.site (.idx q), .site (.vec p)]

omit hB in
theorem countF_side (s : ℕ) (g : Fin 3) (w : List (Factor V)) :
    countF s ((side p k g).1 :: w) = countF s w ∧ countF s ((side p k g).2 :: w) = countF s w := by
  fin_cases g <;> simp [side, countF_site]

omit hB [AddCommGroup V] in
theorem paired_spat {q : ℕ} (i : Fin 2) {a b c : List (Factor V)} (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) :
    PairedF (a ++ spat p q i :: (b ++ spat p q i :: c)) := fun s => by
  have h1 := hp s
  simp only [countF_append, Nat.add_eq_zero_iff] at h1 hq ⊢
  fin_cases i
  · simp only [spat, Matrix.cons_val, Fin.zero_eta, countF_site, countF_append, one_idx]
    by_cases e : q = s
    · subst e; simp [hq.1, hq.2.1, hq.2.2]
    · simpa [e] using h1
  · simp only [spat, Matrix.cons_val, Fin.mk_one, countF_site, countF_append, one_vec]
    omega

/-- `gain_front` with sums. -/
theorem sum_front (hp1 : B p p = -1) {q : ℕ} (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) : ∑ i, ∑ g, wordTrace d B 1 (a ++ spat p q i ::
      (b ++ (side p k g).1 :: spat p q i :: (side p k g).2 :: c)) = 0 := by
  have h := gain_front hB d (k := k) hp1 hp hq
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, spat, side, Matrix.cons_val]
  linear_combination h

/-- `gain_later` with sums. -/
theorem sum_later (hp1 : B p p = -1) {q : ℕ} (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) : ∑ i, ∑ g, wordTrace d B 1 (a ++ (side p k g).1 ::
      spat p q i :: (side p k g).2 :: (b ++ spat p q i :: c)) = 0 := by
  have h := gain_later hB d (k := k) hp1 hp hq
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, spat, side, Matrix.cons_val]
  linear_combination h

end QED.FourLoop.LoopD

end
