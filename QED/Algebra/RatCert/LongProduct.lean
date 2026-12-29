/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongLimit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Products of matrices with entries that are rational functions

A long relation is one row of a product: the record of the relation is the row of the first matrix,
one function for each column, and the lanes of the labels are the rows of the second matrix, each
lane with a scale. `LongRelation.entry` is the entry of the first matrix, `LongRelation.val_eq_sum`
the row of the product, and `product_tendsto` its limit at `e = 0`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

noncomputable section

open Filter Topology
open QED.Algebra.RowCert (Pol2 ev py)

/-- The entry of a row in the column with the key `κ`. -/
def LongRelation.entry (Fs : ℕ → Factor) (x y : ℂ) (r : LongRelation) (κ : ℕ) : ℂ :=
  (r.list.map fun u => if u.2.2.key = κ then r.V.fn Fs x y u.1 else 0).sum

/-- **The row of the product**: the sum over the terms is the sum over the columns. -/
theorem LongRelation.val_eq_sum {n : ℕ} (Fs : ℕ → Factor) (x y : ℂ) (r : LongRelation) {L : Fin n →
    Label}
    (hL : Function.Injective fun j => (L j).key) (h : ∀ u ∈ r.list, ∃ j, L j = u.2.2) (X : Label →
        ℂ) :
    r.val Fs x y X = ∑ j, r.entry Fs x y (L j).key * X (L j) := by
  unfold LongRelation.val LongRelation.entry
  generalize r.V = V
  generalize r.list = l at h
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨j, hj⟩ := h u List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv), ← hj]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right fun h1 => hi (hL h1.symm), zero_mul]
    · exact fun h1 => (h1 (Finset.mem_univ j)).elim

/-- The value of the record is the sum over the columns. -/
theorem LongRelation.record_eq_sum {n : ℕ} {Fs : ℕ → Factor} {r : LongRelation} (hA : checkLongShape
    r = true)
    (x y : ℂ) {L : Fin n → Label} (hL : Function.Injective fun j => (L j).key)
    (h : ∀ u ∈ r.list, ∃ j, L j = u.2.2) (J : ℕ → ℂ) :
    r.V.val Fs J x y = ∑ j, r.entry Fs x y (L j).key * J (L j).key := by
  rw [longValueSound Fs r hA J x y (fun L => J L.key) fun _ _ => rfl]
  exact r.val_eq_sum Fs x y hL h fun L => J L.key

/-- **The limit of an entry of a product.** The entry `j` of the column is the lane `t` of the label
`L j`, divided by the scale `y ^ s * W`. The hypotheses are those of `longRelation_tendsto`. -/
theorem product_tendsto {n : ℕ} {Fs : ℕ → Factor} {P : PackParams} {c : DigitClass} {q g : ℕ}
    {r : LongRelation}
    {L : Fin n → Label} (hL : Function.Injective fun j => (L j).key) (h : ∀ u ∈ r.list, ∃ j,
        L j = u.2.2)
    (hP : checkParams P = true) (hA : checkLongShape r = true) (hR : checkLongInGroup Fs P c q g r =
        true)
    (hS : ∀ j, smallLabelInGroup P g (L j) = true) (hM : smallLabelInGroup P g r.M = true)
    {t : ℕ} (ht : t < P.ts) {i₀ : ℕ} (h0 : i₀ < 64) (hF : (Fs i₀).pol = py) {s b : ℕ} {W M : Pol2}
    (hs : factorPower r.E i₀ + s < comparedPowers q t)
    (hb : factorPower (cofactorPowers r.v) i₀ + b = factorPower r.E i₀ + s)
    (hMb : labelPoly P r.M g t = py ^ b * M) {x : ℂ} (hW : ev x 0 W ≠ 0)
    (hx : ∀ i < 64, i ≠ i₀ → factorPower r.E i ≠ 0 → ev x 0 (Fs i).pol ≠ 0)
    {α : Type*} {l : Filter α} {y : α → ℂ} (hy : Tendsto y l (𝓝 0)) (hy0 : ∀ᶠ d in l, y d ≠ 0)
    (hFs : ∀ᶠ d in l, ∀ i < 64, ev x (y d) (Fs i).pol ≠ 0) :
    Tendsto (fun d => ∑ j, r.entry Fs x (y d) (L j).key *
        (ev x (y d) (labelPoly P (L j) g t) / (y d ^ s * ev x (y d) W))) l
      (𝓝 (denominatorAtZero Fs i₀ x (cofactorInteger r.v) (cofactorPowers r.v) * ev x 0 M /
        (denominatorAtZero Fs i₀ x r.K r.E * ev x 0 W))) := by
  have h1 := longRelation_tendsto hP hA hR
    (fun u hu => by
        obtain ⟨j, hj⟩ := h u hu; exact hj ▸ hS j) hM ht h0 hF hs hb hMb hW hx hy hy0 hFs
  refine h1.congr fun d => ?_
  rw [r.val_eq_sum Fs x (y d) hL h, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _

end

end QED.Algebra.RatCert.Replay

end
