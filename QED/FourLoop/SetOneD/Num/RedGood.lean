/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Tree

/-!
# Polynomials as numbers at a power of two

`GoodP` is the notion `GaussCert.Good` with the point `(2^W, 2^(W D))` instead of
`(2^W + 1, (2^W + 1)^D)`. At a power of two a factor of the second variable can be read off from
the last digits; the checks to a finite order at `d = 4` need this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

variable {K : Type*} [CommRing K]

/-- **The number `v` represents a polynomial** with the value `a` at the point `(x, y)`: it is the
value at the point `(2^W, 2^(W D))`, the exponents of `x` are at most `e`, and `n` bounds the sum
of the absolute values of the coefficients. -/
def GoodP (W D e : ℕ) (x y : K) (v : ℤ) (n : ℕ) (a : K) : Prop :=
  ∃ l, evL l ((2 : ℤ) ^ W) (2 ^ (W * D)) = v ∧ nrm l ≤ n ∧ (∀ t ∈ l, t.1 ≤ e) ∧ evL l x y = a

variable {W D e e' n n' : ℕ} {x y : K} {v v' : ℤ} {a a' : K}

theorem GoodP.zero (n : ℕ) : GoodP W D e x y 0 n 0 := ⟨[], rfl, n.zero_le, by simp, rfl⟩

theorem GoodP.add (h : GoodP W D e x y v n a) (h' : GoodP W D e x y v' n' a') :
    GoodP W D e x y (v + v') (n + n') (a + a') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', by rw [evL_append, h1, h1'], by rw [nrm_append]; exact add_le_add h2 h2',
    fun t ht => ?_, by rw [evL_append, h4, h4']⟩
  exact (List.mem_append.1 ht).elim (h3 t) (h3' t)

theorem GoodP.mul (h : GoodP W D e x y v n a) (h' : GoodP W D e' x y v' n' a') :
    GoodP W D (e + e') x y (v * v') (n * n') (a * a') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  exact ⟨mulL l l', by rw [evL_mulL, h1, h1'], by rw [nrm_mulL]; exact Nat.mul_le_mul h2 h2',
    deg_mulL h3 h3', by rw [evL_mulL, h4, h4']⟩

theorem GoodP.mono (h : GoodP W D e x y v n a) (he : e ≤ e') : GoodP W D e' x y v n a := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, fun t ht => (h3 t ht).trans he, h4⟩

/-- An integer. -/
theorem GoodP.int (c : ℤ) : GoodP W D e x y c c.natAbs (c : K) :=
  ⟨[(0, 0, c)], by simp, by simp, by simp, by simp⟩

/-- An integer times the second variable. -/
theorem GoodP.intY (c : ℤ) : GoodP W D e x y (c * 2 ^ (W * D)) c.natAbs (c * y) :=
  ⟨[(0, 1, c)], by simp, by simp, by simp, by simp⟩

/-- An integer times the first variable. -/
theorem GoodP.intX (c : ℤ) : GoodP W D 1 x y (c * 2 ^ W) c.natAbs (c * x) :=
  ⟨[(1, 0, c)], by simp, by simp, by simp, by simp⟩

end QED.FourLoop.QuenchedLoop.Num.Red
