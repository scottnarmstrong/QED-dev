/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointDirect

/-!
# Integer checks for the initial weights of a row

Only the leading digits of the readout enter the row. The identity
of the higher Laurent orders is independent of this rounding test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- A scaled integer comparison proves an absolute bound on a difference of fractions. -/
theorem abs_div_sub_div {a b s d p : ℤ} (hs : 0 < s) (hd : 0 < d) (hp : 0 < p)
    (h : |a * d - s * b| * p ≤ s * d) :
    |(a : ℚ) / s - (b : ℚ) / d| ≤ 1 / (p : ℚ) := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  rw [div_sub_div _ _ hs'.ne' hd'.ne', abs_div, abs_of_pos (mul_pos hs' hd'),
    div_le_div_iff₀ (mul_pos hs' hd') hp', one_mul]
  exact_mod_cast h

/-- The integers `y k` over `d` are the shell coefficients. The integers `x i`
over `s` are the initial row weights. A nonzero row weight must have an index
back to the correct shell place. The tolerance is `1 / p`. -/
structure Rounded (y : ℕ → ℤ) (d p : ℤ) where
  s : ℤ
  x : Fin 857 → ℤ
  index : Fin 857 → ℕ
  pos : 0 < s
  den : 0 < d
  precision : 0 < p
  support : ∀ i, x i = 0 ∨ index i < 283 ∧ shellSlot (index i) = i
  test : ∀ j : Fin 283, |x (shellSlot j) * d - s * y j| * p ≤ s * d

namespace Rounded

variable {y : ℕ → ℤ} {d p : ℤ} (R : Rounded y d p)

/-- The actual weights bound to the initial row test. -/
def w (i : Fin 857) : ℚ := R.x i / (R.s : ℚ)

/-- Off the shell we charge no error, even for a function singular at zero. -/
def tolerance (p : ℤ) (i : Fin 857) : ℚ :=
  if ∃ j : Fin 283, shellSlot j = i then 1 / (p : ℚ) else 0

/-- A bound only needs to be supplied at the convergent places. -/
theorem supported {i : Fin 857} (h : tolerance p i ≠ 0) : ∃ j : Fin 283, shellSlot j = i := by
  by_contra he
  exact h (ite_eq_right he)

include R in
/-- All weights satisfy the same tolerance. -/
theorem small (i : Fin 857) : tolerance p i ≤ 1 / (p : ℚ) := by
  have := R.precision
  unfold tolerance
  split
  · rfl
  · positivity

/-- Read the order-zero data alone. No assumption on the higher orders is needed here. -/
theorem weights {c : ℕ → ℕ → ℚ}
    (hc : ∀ j : Fin 283, c j 0 = (y j : ℚ) / d) (i : Fin 857) :
    |R.w i - weight c i| ≤ tolerance p i := by
  refine match_weights (w := R.w) (η := tolerance p) (c := fun k => c k 0) ?_ ?_ i
  · intro j
    have he : tolerance p (shellSlot j) = 1 / (p : ℚ) :=
      ite_eq_left ⟨j, rfl⟩
    rw [hc j, he]
    exact abs_div_sub_div R.pos R.den R.precision (R.test j)
  · intro i h
    have hx := (R.support i).resolve_right fun hi => h ⟨_, hi.1⟩ hi.2
    have he : tolerance p i = 0 := ite_eq_right (not_exists.mpr h)
    rw [he, w, hx, Int.cast_zero, zero_div, abs_zero]

end Rounded

end QED.FourLoop.GroupV.OtherFive
