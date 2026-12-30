/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointRates

/-!
# Endpoint certificates, one function at a time

The same certificate supplies the hypotheses for the two pieces of
the row. A bound with edge exponent zero also pays for the rounding
of the weight at zero.
-/

open QED.DimReg.GaussCert QED.FourLoop.Passage
open QED.FourLoop.Ends (IsLim)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The exponent at the left endpoint may be positive for a singular function. -/
structure Bound (f : ℝ → ℝ) (edge growth : ℕ) (B : ℚ) : Prop where
  near : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ edge * |f t| ≤ B
  far : ∀ t : ℝ, 1 ≤ t → |f t| ≤ B * t ^ growth

/-- A zero edge exponent gives a bound at the shell. -/
theorem Bound.zero {f : ℝ → ℝ} {g r : ℕ} {B : ℚ} (h : Bound f g r B) (hg : g = 0) :
    |f 0| ≤ B := by simpa only [hg, pow_zero, one_mul] using h.near 0 le_rfl zero_le_one

/-- Use the explicit integral bound on the two sides of one. -/
theorem Bound.of_max {f : ℝ → ℝ} {r : ℕ} {B : ℚ}
    (h : ∀ t : ℝ, 0 ≤ t → |f t| ≤ B * max 1 |1 - t| ^ r) : Bound f 0 r B := by
  have pos : 0 ≤ (B : ℝ) := by
    simpa using (abs_nonneg _).trans (h 0 le_rfl)
  constructor
  · intro t ht ht'
    have hm : |1 - t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht')]; linarith
    simpa only [pow_zero, one_mul, max_eq_left hm, one_pow, mul_one] using h t ht
  · intro t ht
    have hm : max 1 |1 - t| ≤ t := max_le ht (by
      rw [abs_of_nonpos (sub_nonpos.mpr ht)]
      linarith)
    exact (h t (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hm _) pos)

/-- The explicit bound and the function are divided by exactly the same factor. -/
theorem Expansion.bound {n : ℕ} {D : Family n} {i : Fin n} {P : Prob} {K κ : ℕ}
    {F : ℝ → ℝ} {r b : ℕ} (x : Expansion (D.side i) P K κ)
    (hF : ∀ t : ℝ, 0 ≤ t → IsLim P K κ F t)
    (h : ∀ t : ℝ, 0 ≤ t → |F t| ≤ (b : ℝ) * max 1 |1 - t| ^ r) :
    Bound (fun t => D.value t i) 0 r (b / (D.den i : ℚ)) := by
  apply Bound.of_max
  intro t ht
  rw [x.value_eq ht (hF t ht), abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.den i : ℝ)⁻¹),
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← inv_mul_eq_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)

/-- This is the output of an endpoint proof on one row. -/
structure Endpoint {n : ℕ} (D : Family n) (i : Fin n) (c : Bool) (p : ℤ) (v : ℝ)
    (known : Option ℚ) (q : ℤ) (g : ℕ) (B : ℚ) : Prop where
  regular : Regular (D.side i)
  shell : c = true → D.OnShell i
  zero : ZeroRate (fun t => D.value t i) c p
  infinity : InfinityRate (fun t => D.value t i) v known q
  bound : Bound (fun t => D.value t i) g (D.power i) B

/-- Tables of endpoint checks for precisely the selected functions. -/
structure EndsTable {n : ℕ} (D : Family n) (f : Fin 857 → Fin n) where
  c : Fin 857 → Bool
  p : Fin 857 → ℤ
  v : Fin 857 → ℝ
  known : Fin 857 → Option ℚ
  q : Fin 857 → ℤ
  g : Fin 857 → ℕ
  B : Fin 857 → ℚ
  cert : ∀ i, Endpoint D (f i) (c i) (p i) (v i) (known i) (q i) (g i) (B i)
  final : ∀ k ∈ Finset.range 283, c (shellSlot k) = true

namespace EndsTable

variable {n : ℕ} {D : Family n} {f : Fin 857 → Fin n}

/-- The 283 readouts all have shell limits. -/
theorem shell (T : EndsTable D f) : Shell D f := fun k hk =>
  (T.cert _).shell (T.final k hk)

/-- The extension test on every selected function follows from the endpoints. -/
theorem regular (T : EndsTable D f) (i : Fin 857) : Regular (D.side (f i)) :=
  (T.cert i).regular

variable {P : Equations D} {S : Selection P} (T : EndsTable D S.f)

/-- The rates at the shell for the selected functions. -/
noncomputable def zero : SizesAtZero S.G :=
  sizesAtZero (c := T.c) (p := T.p) fun i => (T.cert i).zero

/-- The rates at infinity for the selected functions. -/
noncomputable def infinity : SizesAtInfinity S.G :=
  sizesAtInfinity (v := T.v) (known := T.known) (q := T.q) fun i => (T.cert i).infinity

/-- Use the degrees from the layout in the bounds on all legs. -/
theorem estimates : Estimates S.G T.g degree T.B where
  near i t ht := (T.cert i).bound.near t ht.le
  far i t ht := by
    rw [← S.powers i]
    exact (T.cert i).bound.far t ht

/-- Only the functions whose weights were rounded have to be bounded at zero. -/
theorem shell_values {η : Fin 857 → ℚ} (h : ∀ i, η i ≠ 0 → T.g i = 0) :
    ∀ i, η i ≠ 0 → |S.G 0 i| ≤ T.B i :=
  fun i hi => (T.cert i).bound.zero (h i hi)

end EndsTable

end QED.FourLoop.GroupV.OtherFive
