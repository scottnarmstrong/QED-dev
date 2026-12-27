/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LineSplit
public import QED.FourLoop.LoopC.Words
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the eight places are products and subtracted terms

`termVal` is the trace of one term of the open line, divided by its lines, where the outer indices
are replaced by letters. `chords_split`: the sum of the eight places of the inner photon is the sum
of the products `lineTerms` and of the subtracted terms `counterTerms`, before any integration.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-- The subtracted terms of the three vertices: the propagators at external momentum zero. -/
def vertexCounter (r : Mom) : List Term := [
  ⟨1, [ix 5, low r, ix 0, low r, ix 5, el k₁, ix 1, el k₃, ix 2], [3, 12, 12, 4, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 5, low r, ix 1, low r, ix 5, el k₃, ix 2], [3, 4, 12, 12, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, low r, ix 2, low r, ix 5], [3, 4, 5, 12, 12]⟩]

/-- The subtracted terms of the two self-energies. -/
def selfCounter (r : Mom) : List Term := [
  ⟨1, [ix 0, el k₁, ix 5, el r, ix 5, el k₁, ix 1, el k₃, ix 2], [3, 4, 6, 4, 5]⟩,
  ⟨-1, [ix 0, el k₁, ix 5, low r, sl k₁, low r, ix 5, el k₁, ix 1, el k₃, ix 2],
    [3, 4, 12, 12, 4, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, el r, ix 5, el k₃, ix 2], [3, 4, 5, 6, 5]⟩,
  ⟨-1, [ix 0, el k₁, ix 1, el k₃, ix 5, low r, sl k₃, low r, ix 5, el k₃, ix 2],
    [3, 4, 5, 12, 12, 5]⟩]

/-- All subtracted terms. The last one belongs to the photon over the whole line. -/
def counterTerms (r : Mom) : List Term :=
  vertexCounter r ++ (selfCounter r ++ [⟨-4, (treeTerm []).word, [3, 6, 6, 4, 5]⟩])

variable {F : Type*} [Field F]

/-- The lines of the union as functions of the scalar products. -/
structure IsLines (B : Mom → Mom → F) (r : Mom) (ℓ : ℕ → F) : Prop where
  four : ℓ 4 = lineD B (ext + k₁)
  five : ℓ 5 = lineD B (ext + k₃)
  six : ℓ 6 = lineD B (ext + r)
  seven : ℓ 7 = lineD B (ext + (k₁ + r))
  eight : ℓ 8 = lineD B (ext + (k₃ + r))
  twelve : ℓ 12 = lineD B r
  ne : ∀ i, ℓ i ≠ 0

/-- The letters in the place of the outer indices: the inner index `5` stays, and the other
indices are paired. -/
structure Outer (σ : ℕ → Letter Mom) (y z : Letter Mom) : Prop where
  five : σ 5 = .idx 5
  free : one 5 (σ 0) + one 5 (σ 1) + one 5 (σ 2) + one 5 y + one 5 z = 0
  paired : ∀ q, one q (σ 0) + one q (σ 1) + one q (σ 2) + one q y + one q z = 0 ∨
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q y + one q z = 2

/-- The rest state with the letters of the external photon and of the derivative. -/
def tail (y z : Letter Mom) : List (Factor Mom) := [.prop ext, .site y, .site z, .prop ext]

/-- **The trace of a term** of the open line, divided by its lines. -/
def termVal (d : F) (B : Mom → Mom → F) (ℓ : ℕ → F) (σ : ℕ → Letter Mom) (y z : Letter Mom)
    (τ : Term) : F :=
  τ.coef * wordTrace d B 1 (τ.word.map (Factor.sub σ) ++ tail y z) *
    (τ.den.map fun i => (ℓ i)⁻¹).prod

variable {d : F} {B : Mom → Mom → F} {r : Mom} {ℓ : ℕ → F} {σ : ℕ → Letter Mom} {y z : Letter Mom}

theorem sub_ix (σ : ℕ → Letter Mom) (q : ℕ) : (ix q).sub σ = .site (σ q) := rfl
theorem sub_sl (σ : ℕ → Letter Mom) (v : Mom) : (sl v).sub σ = .site (.vec v) := rfl
theorem sub_el (σ : ℕ → Letter Mom) (v : Mom) : (el v).sub σ = .prop (ext + v) := rfl
theorem sub_low (σ : ℕ → Letter Mom) (v : Mom) : (low v).sub σ = .prop v := rfl
theorem sub_prop (σ : ℕ → Letter Mom) (v : Mom) : (Factor.prop v).sub σ = .prop v := rfl

/-- The indices of a word from those of the outer letters. -/
theorem Outer.pairs (h : Outer σ y z) {w : List (Factor Mom)} (hw : ∀ q, countF q w =
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q y + one q z ∨ countF q w =
      one q (σ 0) + one q (σ 1) + one q (σ 2) + one q y + one q z + if 5 = q then 2 else 0) :
    PairedF w := fun q => by
  have h1 := h.paired q
  have h2 := h.free
  rcases hw q with e | e <;> rw [e]
  · exact h1
  · split_ifs with e
    · subst e; omega
    · exact h1

section Split

variable (hB : IsForm B) (hℓ : IsLines B r ℓ) (hσ : Outer σ y z)
include hB hℓ hσ

/-- **The vertices.** -/
theorem split_vertices : ([chord r 0, chord r 4, chord r 7].map (termVal d B ℓ σ y z)).sum =
    ((vertexTerms r).map (termVal d B ℓ σ y z)).sum +
      ((vertexCounter r).map (termVal d B ℓ σ y z)).sum := by
  have e0 := split_vertex hB d (r := r) (v₁ := ext + r) (v₂ := ext + (k₁ + r)) (y₁ := ext)
    (y₂ := ext + k₁) (by abel) (by abel) (hℓ.twelve ▸ hℓ.ne 12) (hℓ.six ▸ hℓ.ne 6)
    (hℓ.seven ▸ hℓ.ne 7) [.site (.idx 5)]
    (.site (.idx 5) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) ::
      tail y z) (σ 0)
    (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  have e1 := split_vertex hB d (r := r) (v₁ := ext + (k₁ + r)) (v₂ := ext + (k₃ + r))
    (y₁ := ext + k₁) (y₂ := ext + k₃) (by abel) (by abel) (hℓ.twelve ▸ hℓ.ne 12)
    (hℓ.seven ▸ hℓ.ne 7) (hℓ.eight ▸ hℓ.ne 8) [.site (σ 0), .prop (ext + k₁), .site (.idx 5)]
    (.site (.idx 5) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) (σ 1)
    (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  have e2 := split_vertex hB d (r := r) (v₁ := ext + (k₃ + r)) (v₂ := ext + r) (y₁ := ext + k₃)
    (y₂ := ext) (by abel) (by abel) (hℓ.twelve ▸ hℓ.ne 12) (hℓ.eight ▸ hℓ.ne 8)
    (hℓ.six ▸ hℓ.ne 6)
    [.site (σ 0), .prop (ext + k₁), .site (σ 1), .prop (ext + k₃), .site (.idx 5)]
    (.site (.idx 5) :: tail y z) (σ 2)
    (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  simp only [← hℓ.six, ← hℓ.seven, ← hℓ.eight, ← hℓ.twelve, List.cons_append,
    List.nil_append] at e0 e1 e2
  simp only [termVal, sub_ix, sub_sl, sub_el, sub_low, hσ.five, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    List.cons_append, List.nil_append, Int.cast_one, Int.cast_neg, chord, vertexTerms,
    vertexCounter, Matrix.cons_val]
  linear_combination (ℓ 3)⁻¹ * (ℓ 4)⁻¹ * (ℓ 5)⁻¹ * (e0 + e1 + e2)

/-- **The self-energies.** -/
theorem split_selves : ([chord r 3, chord r 6].map (termVal d B ℓ σ y z)).sum =
    ((selfTerms r).map (termVal d B ℓ σ y z)).sum +
      ((selfCounter r).map (termVal d B ℓ σ y z)).sum := by
  have e3 := split_self hB d (r := r) (p := ext) (k := k₁) (v₁ := ext + r)
    (v₂ := ext + (k₁ + r)) (y₂ := ext + k₁) (by abel) (by abel) rfl (hℓ.twelve ▸ hℓ.ne 12)
    (hℓ.six ▸ hℓ.ne 6) (hℓ.seven ▸ hℓ.ne 7) [.site (σ 0), .prop (ext + k₁), .site (.idx 5)]
    (.site (.idx 5) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) ::
      tail y z)
    (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  have e4 := split_self hB d (r := r) (p := ext) (k := k₃) (v₁ := ext + r)
    (v₂ := ext + (k₃ + r)) (y₂ := ext + k₃) (by abel) (by abel) rfl (hℓ.twelve ▸ hℓ.ne 12)
    (hℓ.six ▸ hℓ.ne 6) (hℓ.eight ▸ hℓ.ne 8)
    [.site (σ 0), .prop (ext + k₁), .site (σ 1), .prop (ext + k₃), .site (.idx 5)]
    (.site (.idx 5) :: .prop (ext + k₃) :: .site (σ 2) ::
      tail y z)
    (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  simp only [← hℓ.six, ← hℓ.seven, ← hℓ.eight, ← hℓ.twelve, List.cons_append,
    List.nil_append] at e3 e4
  simp only [termVal, sub_ix, sub_sl, sub_el, sub_low, hσ.five, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    List.cons_append, List.nil_append, Int.cast_one, Int.cast_neg, chord, selfTerms,
    selfCounter, Matrix.cons_val]
  linear_combination (ℓ 3)⁻¹ * (ℓ 4)⁻¹ * (ℓ 5)⁻¹ * ((ℓ 4)⁻¹ * e3 + (ℓ 5)⁻¹ * e4)

/-- **The photon over the whole line.** -/
theorem split_whole (hp : B ext ext = -1) : termVal d B ℓ σ y z (chord r 2) =
    ((wholeTerms r).map (termVal d B ℓ σ y z)).sum +
      termVal d B ℓ σ y z ⟨-4, (treeTerm []).word, [3, 6, 6, 4, 5]⟩ := by
  have d1 : lineD B (ext + k₁ + r) ≠ 0 := by rw [add_assoc, ← hℓ.seven]; exact hℓ.ne 7
  have d3 : lineD B (ext + k₃ + r) ≠ 0 := by rw [add_assoc, ← hℓ.eight]; exact hℓ.ne 8
  have e1 := trace_prop_add hB d ext r [.site (.idx 5)] (.site (σ 0) :: .prop (ext + (k₁ + r)) ::
    .site (σ 1) :: .prop (ext + (k₃ + r)) :: .site (σ 2) :: .prop (ext + r) :: .site (.idx 5) ::
      tail y z) (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  have e2 := trace_prop_add hB d ext r [.site (.idx 5), .prop ext, .site (σ 0),
    .prop (ext + (k₁ + r)), .site (σ 1), .prop (ext + (k₃ + r)), .site (σ 2)]
      (.site (.idx 5) :: tail y z) (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx]; split_ifs <;> omega)
  have e3 := trace_prop_add hB d ext r [.site (.idx 5), .site (.vec r), .site (σ 0),
    .prop (ext + (k₁ + r)), .site (σ 1), .prop (ext + (k₃ + r)), .site (σ 2)]
      (.site (.idx 5) :: tail y z) (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil, one_idx, one_vec]; split_ifs <;> omega)
  have e4 := trace_project hB d hp (q := 5) [.site (σ 0), .prop (ext + (k₁ + r)), .site (σ 1),
    .prop (ext + (k₃ + r)), .site (σ 2)] y z (hσ.pairs fun q => by
      simp only [List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil]; omega) (by
      have := hσ.free
      simp only [List.cons_append, List.nil_append, countF_site, countF_prop, countF_nil]
      omega)
  have e5 := resolvent_right hB d (w := ext + k₁) (y := r) d1 (hℓ.four ▸ hℓ.ne 4)
    (a := [.site (σ 0)]) (c := .site (σ 1) :: .prop (ext + (k₃ + r)) :: .site (σ 2) :: tail y z)
      (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil]; omega)
  have e6 := resolvent_right hB d (w := ext + k₃) (y := r) d3 (hℓ.five ▸ hℓ.ne 5)
    (a := [.site (σ 0), .prop (ext + k₁), .site (σ 1)]) (c := .site (σ 2) :: tail y z)
      (hσ.pairs fun q => by
      simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
        countF_nil]; omega)
  rw [add_assoc] at e5 e6
  simp only [← hℓ.four, ← hℓ.five, ← hℓ.seven, ← hℓ.eight, tail, List.cons_append,
    List.nil_append] at e1 e2 e3 e4 e5 e6
  simp only [termVal, sub_ix, sub_sl, sub_el, sub_prop, hσ.five, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, tail, List.cons_append,
    List.nil_append, Int.cast_one, Int.cast_neg, Int.cast_ofNat, chord, wholeTerms, treeTerm,
    Matrix.cons_val]
  linear_combination (ℓ 3)⁻¹ * (ℓ 6)⁻¹ * (ℓ 6)⁻¹ * ((ℓ 7)⁻¹ * (ℓ 8)⁻¹ * (e1 + e2 - e3 + e4) -
    4 * ((ℓ 8)⁻¹ * e5 + (ℓ 4)⁻¹ * e6))

/-- **The eight places of the inner photon** are the products and the subtracted terms. -/
theorem chords_split (hp : B ext ext = -1) :
    ((List.ofFn (chord r)).map (termVal d B ℓ σ y z)).sum =
      ((lineTerms r).map (termVal d B ℓ σ y z)).sum +
        ((counterTerms r).map (termVal d B ℓ σ y z)).sum := by
  have e1 := split_vertices (d := d) hB hℓ hσ
  have e2 := split_selves (d := d) hB hℓ hσ
  have e3 := split_whole (d := d) hB hℓ hσ hp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
  simp only [lineTerms, counterTerms, List.map_cons, List.map_nil, List.map_append, List.sum_cons,
    List.sum_nil, List.sum_append, show List.ofFn (chord r) = [chord r 0, chord r 1, chord r 2,
      chord r 3, chord r 4, chord r 5, chord r 6, chord r 7] from rfl]
  linear_combination e1 + e2 + e3

end Split

end QED.FourLoop.LoopC

end
