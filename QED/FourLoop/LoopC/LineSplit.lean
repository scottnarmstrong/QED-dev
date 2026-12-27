/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the subtraction for the photon on the open line

The words are those of an electron line with three outer photons `z 0, z 1, z 2` and an inner
photon with the index `5`, closed by the projection on the rest state. The trace of a word
is divided by the lines `D v = v² + 1` of its propagators.

* `resolvent_left`, `resolvent_right`: the difference of two propagators;
* `trace_project`: the photon between two projections;
* `split_vertex`, `split_self`, `split_whole`: each of the eight places of the inner photon is a
  sum of products that converge and of a subtracted term.
-/

@[expose] public section

namespace QED.FourLoop.LoopC

open QED.DimReg.FormalTrace

variable {V F : Type*} [AddCommGroup V] [Field F]

/-- A symmetric form that is additive. -/
structure IsForm (B : V → V → F) : Prop where
  symm : ∀ v w, B v w = B w v
  add : ∀ v w y, B (v + w) y = B v y + B w y

/-- The line of an electron with the momentum `v`. -/
def lineD (B : V → V → F) (v : V) : F := B v v + 1

/-- The number of times that the index `q` occurs in one letter. -/
def one (q : ℕ) (z : Letter V) : ℕ := count q [z]

omit [AddCommGroup V] in
theorem countF_site (q : ℕ) (z : Letter V) (w : List (Factor V)) :
    countF q (.site z :: w) = one q z + countF q w := by
  rcases z with v | r
  · simp [countF, one]
  · simp [countF, one, List.countP_cons, add_comm]

omit [AddCommGroup V] in
@[simp] theorem one_vec (q : ℕ) (v : V) : one q (.vec v) = 0 := by simp [one]

omit [AddCommGroup V] in
@[simp] theorem one_idx (q r : ℕ) : one q (.idx r : Letter V) = if r = q then 1 else 0 := by
  simp [one]

section Words

variable {B : V → V → F} (hB : IsForm B) (d : F)

include hB

theorem IsForm.add_right (v w y : V) : B y (v + w) = B y v + B y w := by
  rw [hB.symm, hB.add, hB.symm v, hB.symm w]

theorem IsForm.zero (y : V) : B 0 y = 0 := by
  have h := hB.add 0 0 y
  rw [add_zero] at h
  linear_combination -h

theorem IsForm.neg (v y : V) : B (-v) y = -B v y := by
  have h := hB.add v (-v) y
  rw [add_neg_cancel, hB.zero] at h
  linear_combination -h

/-- A word with a combination of two vectors at one place. -/
theorem trace_site {v v₁ v₂ : V} {x y : F} (h : ∀ w, B v w = x * B v₁ w + y * B v₂ w)
    (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ .site (.vec v) :: c) = x * wordTrace d B 1 (a ++ .site (.vec v₁) :: c) +
      y * wordTrace d B 1 (a ++ .site (.vec v₂) :: c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_site, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ev_congr fun l' hl' => ?_
  refine letterTrace_add d hB.symm l l' h fun q => ?_
  rw [count_append, hl, hl', ← countF_append]
  exact hp q

omit [AddCommGroup V] hB in
/-- A propagator as mass and slashed vector. -/
theorem trace_prop (v : V) (a c : List (Factor V)) :
    wordTrace d B 1 (a ++ .prop v :: c) = wordTrace d B 1 (a ++ c) -
      wordTrace d B 1 (a ++ .site (.vec v) :: c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_site, ev_prop, ← ev_sub, one_mul]

/-- The numerator of a propagator with a sum of momenta. -/
theorem trace_prop_add (v w : V) (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ .prop (v + w) :: c) = wordTrace d B 1 (a ++ .prop v :: c) -
      wordTrace d B 1 (a ++ .site (.vec w) :: c) := by
  rw [trace_prop, trace_prop d v, trace_site hB d (v₁ := v) (v₂ := w) (x := 1) (y := 1)
    (fun y => by rw [hB.add]; ring) a c hp]
  ring

variable {w y : V} {a c : List (Factor V)}

/-- **The difference of two propagators.** -/
theorem resolvent_left (h : lineD B (w + y) ≠ 0) (h' : lineD B w ≠ 0) (hp : PairedF (a ++ c)) :
    (lineD B (w + y))⁻¹ * wordTrace d B 1 (a ++ .prop (w + y) :: c) =
      (lineD B w)⁻¹ * wordTrace d B 1 (a ++ .prop w :: c) - (lineD B (w + y))⁻¹ *
        (lineD B w)⁻¹ *
          wordTrace d B 1 (a ++ .prop (w + y) :: .site (.vec y) :: .prop w :: c) := by
  have e := wordTrace_resolvent d 1 hB.symm (v := w + y) (w := w) (z := y)
    (fun u => by rw [hB.add]; ring) a c hp
  rw [one_pow] at e
  change lineD B w * _ - lineD B (w + y) * _ = _ at e
  field_simp
  linear_combination e

/-- **The difference of two propagators**, in the other order. -/
theorem resolvent_right (h : lineD B (w + y) ≠ 0) (h' : lineD B w ≠ 0) (hp : PairedF (a ++ c)) :
    (lineD B (w + y))⁻¹ * wordTrace d B 1 (a ++ .prop (w + y) :: c) =
      (lineD B w)⁻¹ * wordTrace d B 1 (a ++ .prop w :: c) - (lineD B w)⁻¹ *
        (lineD B (w + y))⁻¹ *
          wordTrace d B 1 (a ++ .prop w :: .site (.vec y) :: .prop (w + y) :: c) := by
  have e := wordTrace_resolvent d 1 hB.symm (v := w) (w := w + y) (z := -y)
    (fun u => by rw [hB.neg, hB.add]; ring) a c hp
  have e1 := trace_site hB d (v := -y) (v₁ := y) (v₂ := y) (x := -1) (y := 0)
    (fun u => by rw [hB.neg]; ring) (a ++ [.prop w]) (.prop (w + y) :: c) fun q => by
      simpa [countF_append, countF_site] using hp q
  simp only [List.append_assoc, List.singleton_append] at e1
  rw [one_pow, e1] at e
  change lineD B (w + y) * _ - lineD B w * _ = _ at e
  field_simp
  linear_combination -e

/-- The square of a momentum. -/
theorem trace_sq (v : V) (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ .site (.vec v) :: .site (.vec v) :: c) =
      -B v v * wordTrace d B 1 (a ++ c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_site, ← ev_mul]
  refine ev_congr fun l hl => ev_congr fun l' hl' => ?_
  refine letterTrace_vec_vec d hB.symm l l' v fun q => ?_
  rw [count_append, hl, hl', ← countF_append]
  exact hp q

/-- The momentum of a propagator next to it. -/
theorem trace_momentum (v : V) (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ .prop v :: .site (.vec v) :: .prop v :: c) =
      lineD B v * wordTrace d B 1 (a ++ .prop v :: c) -
        wordTrace d B 1 (a ++ .prop v :: .prop v :: c) := by
  have e1 := trace_prop (B := B) d v (a ++ [.prop v, .site (.vec v)]) c
  have e2 := trace_prop (B := B) d v (a ++ [.prop v]) c
  have e3 := trace_sq hB d v (a ++ [.prop v]) c fun q => by
    simpa [countF_append, countF_site] using hp q
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3
  rw [e1, e2, e3, lineD]
  ring

/-- The momentum of a rest state next to its projection. -/
theorem trace_rest {p : V} (hp1 : B p p = -1) (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ .prop p :: .site (.vec p) :: c) =
      -wordTrace d B 1 (a ++ .prop p :: c) := by
  rw [trace_prop, trace_prop d p a c, trace_sq hB d p a c hp, hp1]
  ring

/-- **The word is cyclic.** -/
theorem trace_comm (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    wordTrace d B 1 (a ++ c) = wordTrace d B 1 (c ++ a) := wordTrace_append_comm hB.symm hp

/-- A vector and an index are exchanged. The other place of the index follows later. -/
theorem trace_swap_idx (v : V) {q : ℕ} (a c₁ c₂ : List (Factor V)) (hp : PairedF (a ++ (c₁ ++ c₂)))
    (hq : countF q (a ++ (c₁ ++ c₂)) = 0) :
    wordTrace d B 1 (a ++ .site (.vec v) :: .site (.idx q) :: (c₁ ++ .site (.idx q) :: c₂)) +
      wordTrace d B 1 (a ++ .site (.idx q) :: .site (.vec v) :: (c₁ ++ .site (.idx q) :: c₂)) =
        -2 * wordTrace d B 1 (a ++ (c₁ ++ .site (.vec v) :: c₂)) := by
  simp only [wordTrace_eq_ev, ev_append, ev_site, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ev_congr fun l₁ h₁ => ev_congr fun l₂ h₂ => ?_
  simp only [countF_append, Nat.add_eq_zero_iff, ← hl, ← h₁, ← h₂] at hq
  have hp' : Paired (l ++ (l₁ ++ l₂)) := fun s => by
    have := hp s
    simpa only [countF_append, count_append, ← hl, ← h₁, ← h₂] using this
  have h := letterTrace_swap_idx d hB.symm l (l₁ ++ .idx q :: l₂) v q fun s => by
    have h1 := hp' s
    simp only [count_append, count_idx] at h1 ⊢
    by_cases e : q = s
    · subst e; simp [hq.1, hq.2.1, hq.2.2]
    · simpa [e] using h1
  rw [h, List.map_append, put_split hq.2.1 hq.2.2, put_eq_self hq.1]

/-- **The index between two projections** becomes the momentum of the rest state. -/
theorem trace_between {p : V} (hp1 : B p p = -1) {q : ℕ} (a c₁ c₂ : List (Factor V))
    (hp : PairedF (a ++ (c₁ ++ c₂))) (hq : countF q (a ++ (c₁ ++ c₂)) = 0) :
    wordTrace d B 1 (a ++ .prop p :: .site (.idx q) :: .prop p :: (c₁ ++ .site (.idx q) :: c₂)) =
      2 * wordTrace d B 1 (a ++ .prop p :: (c₁ ++ .site (.vec p) :: c₂)) := by
  have e1 := trace_prop (B := B) d p (a ++ [.prop p, .site (.idx q)]) (c₁ ++ .site (.idx q) :: c₂)
  have e2 := trace_swap_idx hB d p (q := q) (a ++ [.prop p]) c₁ c₂
    (fun s => by simpa [countF_append, countF_site] using hp s)
    (by simpa [countF_append, countF_site] using hq)
  have e3 := trace_rest hB d hp1 a (.site (.idx q) :: (c₁ ++ .site (.idx q) :: c₂)) fun s => by
    have h1 := hp s
    simp only [countF_append, countF_site, one_idx, Nat.add_eq_zero_iff] at h1 hq ⊢
    by_cases e : q = s
    · subst e; simp [hq.1, hq.2.1, hq.2.2]
    · simpa [e] using h1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3
  linear_combination e1 - e2 + e3

/-- The square of the projection. -/
theorem trace_project_sq {p : V} (hp1 : B p p = -1) (a c : List (Factor V))
    (hp : PairedF (a ++ c)) : wordTrace d B 1 (a ++ .prop p :: .prop p :: c) =
      2 * wordTrace d B 1 (a ++ .prop p :: c) := by
  have e1 := trace_prop (B := B) d p (a ++ [.prop p]) c
  have e2 := trace_rest hB d hp1 a c hp
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1
  linear_combination e1 - e2

/-- **The photon over the whole line**, between two projections. -/
theorem trace_project {p : V} (hp1 : B p p = -1) {q : ℕ} (x : List (Factor V)) (y z : Letter V)
    (hp : PairedF (x ++ [.site y, .site z])) (hq : countF q (x ++ [.site y, .site z]) = 0) :
    wordTrace d B 1 (.site (.idx q) :: .prop p :: (x ++ [.prop p, .site (.idx q), .prop p,
      .site y, .site z, .prop p])) =
        -4 * wordTrace d B 1 (x ++ [.prop p, .site y, .site z, .prop p]) := by
  have hc (s : ℕ) : countF s (x ++ [.site y, .site z]) = countF s x + one s y + one s z := by
    simp [countF_append, countF_site]; ring
  have e1 := trace_comm hB d (.site (.idx q) :: .prop p :: (x ++ [.prop p, .site (.idx q),
      .prop p, .site y, .site z])) [.prop p] fun s => by
    have h1 := hp s
    rw [hc] at h1 hq
    simp only [countF_append, countF_site, countF_prop, countF_nil, one_idx, List.cons_append]
    split_ifs with e
    · subst e; omega
    · omega
  have e2 := trace_between hB d hp1 (q := q) [] (x ++ [.prop p]) [.prop p, .site y, .site z]
    (fun s => by have h1 := hp s; rw [hc] at h1; simp [countF_append, countF_site]; omega)
    (by rw [hc] at hq; simp [countF_append, countF_site]; omega)
  have hp' : PairedF (.prop p :: x ++ [.site y, .site z]) := fun s => by
    have h1 := hp s
    simpa using h1
  have e3 := trace_momentum hB d p (.prop p :: x) [.site y, .site z] hp'
  have e4 := trace_project_sq hB d hp1 (.prop p :: x) [.site y, .site z] hp'
  have e5 := trace_comm hB d [.prop p] (x ++ [.prop p, .site y, .site z]) fun s => by
    have h1 := hp s
    simpa [countF_append, countF_site] using h1
  have h0 : lineD B p = 0 := by rw [lineD, hp1]; ring
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, h0, e4, e5]
  ring

/-! ### The three kinds of places -/

variable {r p k v₁ v₂ y₁ y₂ : V}

/-- **The photon around a vertex.** -/
theorem split_vertex (h₁ : v₁ = r + y₁) (h₂ : v₂ = r + y₂) (d₀ : lineD B r ≠ 0)
    (d₁ : lineD B v₁ ≠ 0) (d₂ : lineD B v₂ ≠ 0) (a c : List (Factor V)) (z : Letter V)
    (hp : PairedF (a ++ .site z :: c)) :
    (lineD B v₁)⁻¹ * (lineD B v₂)⁻¹ * wordTrace d B 1 (a ++ .prop v₁ :: .site z :: .prop v₂ :: c) =
      (lineD B r)⁻¹ * (lineD B r)⁻¹ *
          wordTrace d B 1 (a ++ .prop r :: .site z :: .prop r :: c) -
        (lineD B r)⁻¹ * (lineD B v₁)⁻¹ * (lineD B v₂)⁻¹ * wordTrace d B 1
          (a ++ .prop r :: .site (.vec y₁) :: .prop v₁ :: .site z :: .prop v₂ :: c) -
        (lineD B r)⁻¹ * (lineD B r)⁻¹ * (lineD B v₂)⁻¹ * wordTrace d B 1
          (a ++ .prop r :: .site z :: .prop r :: .site (.vec y₂) :: .prop v₂ :: c) := by
  subst h₁ h₂
  have e1 := resolvent_right hB d d₁ d₀ (a := a) (c := .site z :: .prop (r + y₂) :: c)
    fun q => by simpa [countF_append, countF_site] using hp q
  have e2 := resolvent_right hB d d₂ d₀ (a := a ++ [.prop r, .site z]) (c := c)
    fun q => by simpa [countF_append, countF_site, add_assoc] using hp q
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2
  linear_combination (lineD B (r + y₂))⁻¹ * e1 + (lineD B r)⁻¹ * e2

/-- **The photon around a propagator.** -/
theorem split_self (h₁ : v₁ = r + p) (h₂ : v₂ = v₁ + k) (h₃ : y₂ = p + k) (d₀ : lineD B r ≠ 0)
    (d₁ : lineD B v₁ ≠ 0) (d₂ : lineD B v₂ ≠ 0) (a c : List (Factor V)) (hp : PairedF (a ++ c)) :
    (lineD B v₂)⁻¹ * wordTrace d B 1 (a ++ .prop v₂ :: c) =
      (lineD B v₁)⁻¹ * wordTrace d B 1 (a ++ .prop v₁ :: c) -
        (lineD B r)⁻¹ * (lineD B r)⁻¹ *
          wordTrace d B 1 (a ++ .prop r :: .site (.vec k) :: .prop r :: c) +
        (lineD B v₁)⁻¹ * (lineD B r)⁻¹ * (lineD B v₂)⁻¹ * wordTrace d B 1
          (a ++ .prop v₁ :: .site (.vec p) :: .prop r :: .site (.vec k) :: .prop v₂ :: c) +
        (lineD B r)⁻¹ * (lineD B v₂)⁻¹ * (lineD B r)⁻¹ * wordTrace d B 1
          (a ++ .prop r :: .site (.vec k) :: .prop v₂ :: .site (.vec y₂) :: .prop r :: c) := by
  have h₄ : v₂ = r + y₂ := by rw [h₂, h₁, h₃, add_assoc]
  have e1 := resolvent_right hB d (h₂ ▸ d₂) d₁ (a := a) (c := c) hp
  rw [← h₂] at e1
  have e2 := resolvent_left hB d (h₁ ▸ d₁) d₀ (a := a) (c := .site (.vec k) :: .prop v₂ :: c)
    fun q => by simpa [countF_append, countF_site] using hp q
  rw [← h₁] at e2
  have e3 := resolvent_left hB d (h₄ ▸ d₂) d₀ (a := a ++ [.prop r, .site (.vec k)]) (c := c)
    fun q => by simpa [countF_append, countF_site] using hp q
  rw [← h₄] at e3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3
  linear_combination e1 - (lineD B v₂)⁻¹ * e2 - (lineD B r)⁻¹ * e3

end Words

end QED.FourLoop.LoopC

end
