/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointLayout
public import QED.FourLoop.Passage.PathRowTests

/-!
# Bounds for the legs of the joint row

The estimates supplied by the integral certificates are used once per
function. All finite legs after one use the right endpoint of the leg.
-/

open QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- One bound before and after one. The growth exponent can be two. -/
structure Estimates {n : ℕ} (G : ℝ → Fin n → ℝ) (edge growth : Fin n → ℕ)
    (B : Fin n → ℚ) : Prop where
  near : ∀ i, ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ edge i * |G t i| ≤ B i
  far : ∀ i, ∀ t : ℝ, 1 ≤ t → |G t i| ≤ B i * t ^ growth i

namespace Estimates

variable {n : ℕ} {G : ℝ → Fin n → ℝ} {edge growth : Fin n → ℕ}
  {B : Fin n → ℚ} (h : Estimates G edge growth B)

include h

/-- The estimate at one ensures a nonnegative constant. -/
theorem nonneg (i : Fin n) : 0 ≤ (B i : ℝ) := by
  simpa only [one_pow, mul_one] using (abs_nonneg _).trans (h.far i 1 le_rfl)

/-- The bound on a leg to the left of one. -/
theorem before {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) : BoundedOnLeg G edge B a b :=
  fun t hat htb i =>
    h.near i t (lt_of_le_of_lt (by exact_mod_cast ha) hat)
      (htb.le.trans (by exact_mod_cast hb))

/-- To the right of one use the right endpoint of each finite leg. -/
theorem after {a b : ℚ} (ha : 1 ≤ a) :
    BoundedOnLeg G (fun _ => 0) (fun i => B i * b ^ growth i) a b := by
  intro t hat htb i
  have ht : 1 ≤ t := le_trans (by exact_mod_cast ha) hat.le
  rw [pow_zero, one_mul, Rat.cast_mul, Rat.cast_pow]
  exact (h.far i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans ht) htb.le _) (h.nonneg i))

/-- On the infinite leg keep the exact growth exponent. -/
theorem last {a : ℚ} (ha : 1 ≤ a) : BoundedFrom G growth B a :=
  fun t hat i => h.far i t (le_trans (by exact_mod_cast ha) hat.le)

end Estimates

/-- The exponent test on the unbounded leg forces growth at least two on each
row in which a squared numerator has a nonzero coefficient. -/
theorem square_growth {n : ℕ} {a : ℕ → ℤ} {c : Fin n → Fin 857 → ℚ}
    (h : ∀ j i, c j i ≠ 0 → (degree i : ℤ) ≤ a j)
    {j : Fin n} {i : Fin 857} (hi : degree i = 2) (hc : c j i ≠ 0) : 2 ≤ a j := by
  simpa only [hi, Nat.cast_ofNat] using h j i hc

end QED.FourLoop.GroupV.OtherFive
