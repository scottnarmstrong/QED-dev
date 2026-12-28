/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelCore
public import QED.Algebra.RowCert.Num

/-!
# How large a box has to be

A box (`QED.Algebra.RowCert.Box`) has `W` bits for each coefficient of a polynomial, and the
coefficients of the multipliers have `H` bits. The tests of a certificate are correct for every box
which satisfies `Box.ok`; but if the box is too small, a correct certificate is refused. The two
statements of this file say which box is large enough.

* `coef_fits`: a coefficient from `-2 ^ (H - 1)` to `2 ^ (H - 1) - 1` is not changed when its `H`
  lowest bits are taken, as in `Cfg.norm`.
* `IsMul.tags_le`: the tag of a multiplier, and that of its negative, is at most `3 * 2 ^ 24`.
* `tags_lt`: if the sum of the absolute values of the coefficients of a label is at most `S`, and
  `3 S < 2 ^ (W - H + 1)`, then the sum of the tags is below the bound of the test `Cfg.isZ`.
-/

public section

namespace QED.Algebra.RowCert

open Finset

/-- **The room for a coefficient.** -/
theorem coef_fits {H : ℕ} (hH : 1 ≤ H) {c : ℤ} (h1 : -2 ^ (H - 1) ≤ c) (h2 : c < 2 ^ (H - 1)) :
    (((c + 2 ^ (H - 1)).toNat % 2 ^ H : ℕ) : ℤ) - 2 ^ (H - 1) = c := by
  have e : (2 : ℤ) ^ H = 2 * 2 ^ (H - 1) := by rw [← pow_succ', Nat.sub_add_cancel hH]
  have h3 : (c + 2 ^ (H - 1)).toNat < 2 ^ H := by
    zify
    rw [Int.toNat_of_nonneg (by linarith), e]
    linarith
  rw [Nat.mod_eq_of_lt h3, Int.toNat_of_nonneg (by linarith)]
  ring

/-- The tag of a multiplier, and that of its negative. -/
theorem IsMul.tags_le {P : Box} {y : ℕ} {f : Pol2} (hy : IsMul P y f) :
    y % T64 ≤ 3 * 2 ^ 24 ∧ (P.cfg.M2 - y) % T64 ≤ 3 * 2 ^ 24 :=
  ⟨hy.tag_le, hy.neg.tag_le⟩

/-- **The room for the sum of a label.** The term `i` has the coefficient `±a i` and the tag
`a i * t i`. -/
theorem tags_lt {P : Box} (hP : P.H < P.W) {ι : Type*} {s : Finset ι} {a t : ι → ℕ} {S : ℕ}
    (ht : ∀ i ∈ s, t i ≤ 3 * 2 ^ 24) (hS : ∑ i ∈ s, a i ≤ S) (h : 3 * S < 2 ^ (P.W - P.H + 1)) :
    ∑ i ∈ s, a i * t i < P.cfg.Z := by
  have e : P.cfg.Z = 2 ^ 24 * 2 ^ (P.W - P.H + 1) := by
    change 1 <<< (25 + P.W - P.H) = _
    rw [Nat.one_shiftLeft, ← pow_add]
    congr 1
    omega
  calc ∑ i ∈ s, a i * t i ≤ ∑ i ∈ s, a i * (3 * 2 ^ 24) :=
        sum_le_sum fun i hi => Nat.mul_le_mul_left _ (ht i hi)
    _ = (∑ i ∈ s, a i) * (3 * 2 ^ 24) := (sum_mul ..).symm
    _ ≤ S * (3 * 2 ^ 24) := Nat.mul_le_mul_right _ hS
    _ = 2 ^ 24 * (3 * S) := by ring
    _ < 2 ^ 24 * 2 ^ (P.W - P.H + 1) := by gcongr
    _ = P.cfg.Z := e.symm

end QED.Algebra.RowCert

end
