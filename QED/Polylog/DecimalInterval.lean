/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DecimalElementary

/-! # Rational interval arithmetic for the coefficient formulas -/

@[expose] public section

namespace QED.Polylog

/-- An interval with rational endpoints. -/
structure DecimalInterval where
  lo : ℚ
  hi : ℚ

namespace DecimalInterval

/-- Interpret the interval as a real enclosure. -/
def contains (a : DecimalInterval) (x : ℝ) : Prop := DecimalContains a.lo a.hi x

/-- The interval of width one unit in the 108th decimal place. -/
def digits108 (n : ℤ) : DecimalInterval :=
  ⟨(n : ℚ) / 10 ^ 108, ((n + 1 : ℤ) : ℚ) / 10 ^ 108⟩

/-- The interval consisting of a single rational number. -/
def point (q : ℚ) : DecimalInterval := ⟨q, q⟩

/-- Addition of intervals. -/
def add (a b : DecimalInterval) : DecimalInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Subtraction of intervals. -/
def sub (a b : DecimalInterval) : DecimalInterval := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Multiplication of intervals with nonnegative lower endpoints. -/
def mul (a b : DecimalInterval) : DecimalInterval := ⟨a.lo * b.lo, a.hi * b.hi⟩

/-- Multiplication of an interval by a nonnegative rational scalar. -/
def scale (c : ℚ) (a : DecimalInterval) : DecimalInterval := ⟨c * a.lo, c * a.hi⟩

theorem contains_point (q : ℚ) : (point q).contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem contains_add {a b : DecimalInterval} {x y : ℝ} (hx : a.contains x)
    (hy : b.contains y) : (a.add b).contains (x + y) := by
  change DecimalContains (a.lo + b.lo) (a.hi + b.hi) _
  unfold DecimalContains at *
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem contains_sub {a b : DecimalInterval} {x y : ℝ} (hx : a.contains x)
    (hy : b.contains y) : (a.sub b).contains (x - y) := by
  change DecimalContains (a.lo - b.hi) (a.hi - b.lo) _
  unfold DecimalContains at *
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem contains_mul {a b : DecimalInterval} {x y : ℝ} (hx : a.contains x)
    (hy : b.contains y) (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    (a.mul b).contains (x * y) := by
  change DecimalContains (a.lo * b.lo) (a.hi * b.hi) _
  unfold DecimalContains at *
  push_cast
  exact mul_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hx hy

theorem contains_scale {a : DecimalInterval} {x : ℝ} (hx : a.contains x) (c : ℚ)
    (hc : 0 ≤ c) : (a.scale c).contains ((c : ℝ) * x) := by
  change DecimalContains (c * a.lo) (c * a.hi) _
  unfold DecimalContains at *
  push_cast
  have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hc', mul_le_mul_of_nonneg_left hx.2 hc'⟩

theorem contains_weaken {a b : DecimalInterval} {x : ℝ} (h : a.contains x)
    (hl : b.lo ≤ a.lo) (hh : a.hi ≤ b.hi) : b.contains x :=
  DecimalContains.weaken h hl hh

theorem contains_strict {a : DecimalInterval} {x : ℝ} (h : a.contains x) {lo hi : ℚ}
    (hl : lo < a.lo) (hh : a.hi < hi) : (lo : ℝ) < x ∧ x < (hi : ℝ) :=
  ⟨(Rat.cast_lt.mpr hl).trans_le h.1, h.2.trans_lt (Rat.cast_lt.mpr hh)⟩

end DecimalInterval

end QED.Polylog
