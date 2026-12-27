/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.TotalProof.LblRemNum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic

/-!
# The numerators of the electron kernels as data

`Lbl.num1` to `Lbl.num12` are polynomials in the shrink factors `A, B`, the product `z`, the angle
remainder `w`, the cosine `t` and the two outer lengths. Here they are lists of terms: a pair of
exponents of the lengths and a coefficient, which is an expression in the first five variables
(`numTerms`). The expressions can be evaluated for complex arguments (`Poly.eval`) and for bounds of
the arguments (`Poly.size`); `Poly.norm_eval_le` compares the two. `numTerms_eval` is the link to
`Lbl.numer`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Bound

/-- Polynomial expressions with integer coefficients in five variables. The factors `1 - A` and
`1 - B` are kept, since they are smaller than the sum of their terms. -/
inductive Poly where
  /-- An integer. -/
  | const (n : ℤ)
  /-- The first shrink factor. -/
  | shrinkA
  /-- The second shrink factor. -/
  | shrinkB
  /-- One minus the first shrink factor. -/
  | restA
  /-- One minus the second shrink factor. -/
  | restB
  /-- The product of the decay factors. -/
  | prod
  /-- The angle remainder. -/
  | rem
  /-- The cosine. -/
  | cosine
  /-- A sum. -/
  | add (p q : Poly)
  /-- A difference. -/
  | sub (p q : Poly)
  /-- A product. -/
  | mul (p q : Poly)
  /-- A power. -/
  | pow (p : Poly) (n : ℕ)
  /-- The negative. -/
  | neg (p : Poly)

namespace Poly

instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Mul Poly := ⟨mul⟩
instance : Neg Poly := ⟨neg⟩
instance : Pow Poly ℕ := ⟨pow⟩
instance (n : ℕ) : OfNat Poly n := ⟨const n⟩

/-- The value in a commutative ring. -/
def eval {R : Type*} [CommRing R] (A B z w t : R) : Poly → R
  | const n => n
  | shrinkA => A
  | shrinkB => B
  | restA => 1 - A
  | restB => 1 - B
  | prod => z
  | rem => w
  | cosine => t
  | add p q => p.eval A B z w t + q.eval A B z w t
  | sub p q => p.eval A B z w t - q.eval A B z w t
  | mul p q => p.eval A B z w t * q.eval A B z w t
  | pow p n => p.eval A B z w t ^ n
  | neg p => -p.eval A B z w t

/-- The bound of the modulus: `a` for the shrink factors, `b` for one minus these factors, `1` for
the product, `Ω` for the angle remainder and `T` for the cosine. -/
def size (a b Ω T : ℚ) : Poly → ℚ
  | const n => |(n : ℚ)|
  | shrinkA => a
  | shrinkB => a
  | restA => b
  | restB => b
  | prod => 1
  | rem => Ω
  | cosine => T
  | add p q => p.size a b Ω T + q.size a b Ω T
  | sub p q => p.size a b Ω T + q.size a b Ω T
  | mul p q => p.size a b Ω T * q.size a b Ω T
  | pow p n => p.size a b Ω T ^ n
  | neg p => p.size a b Ω T

section

variable {R : Type*} [CommRing R] (A B z w t : R)

@[simp] theorem eval_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Poly).eval A B z w t = OfNat.ofNat n := by
  exact (Int.cast_natCast n).trans Nat.cast_ofNat

@[simp] theorem eval_one : (1 : Poly).eval A B z w t = 1 := by
  change (((1 : ℕ) : ℤ) : R) = _
  simp

@[simp] theorem eval_add (p q : Poly) :
    (p + q).eval A B z w t = p.eval A B z w t + q.eval A B z w t := rfl

@[simp] theorem eval_sub (p q : Poly) :
    (p - q).eval A B z w t = p.eval A B z w t - q.eval A B z w t := rfl

@[simp] theorem eval_mul (p q : Poly) :
    (p * q).eval A B z w t = p.eval A B z w t * q.eval A B z w t := rfl

@[simp] theorem eval_neg (p : Poly) : (-p).eval A B z w t = -p.eval A B z w t := rfl

@[simp] theorem eval_pow (p : Poly) (n : ℕ) :
    (p ^ n).eval A B z w t = p.eval A B z w t ^ n := rfl

end

theorem size_nonneg {a b Ω T : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hΩ : 0 ≤ Ω) (hT : 0 ≤ T) (p : Poly) :
    0 ≤ p.size a b Ω T := by
  induction p with
  | const n => exact abs_nonneg _
  | shrinkA => exact ha
  | shrinkB => exact ha
  | restA => exact hb
  | restB => exact hb
  | prod => exact zero_le_one
  | rem => exact hΩ
  | cosine => exact hT
  | add p q hp hq => exact add_nonneg hp hq
  | sub p q hp hq => exact add_nonneg hp hq
  | mul p q hp hq => exact mul_nonneg hp hq
  | pow p n hp => exact pow_nonneg hp n
  | neg p hp => exact hp

/-- The value at arguments within the bounds. -/
theorem norm_eval_le {a b Ω T : ℚ} {A B z w t : ℂ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a)
    (hA' : ‖1 - A‖ ≤ b) (hB' : ‖1 - B‖ ≤ b) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ Ω) (ht : ‖t‖ ≤ T)
    (p : Poly) : ‖p.eval A B z w t‖ ≤ (p.size a b Ω T : ℚ) := by
  have cast0 : ∀ {q : ℚ} {x : ℂ}, ‖x‖ ≤ q → 0 ≤ q := fun h ↦
    Rat.cast_nonneg.1 ((norm_nonneg _).trans h)
  induction p with
  | const n =>
    change ‖(n : ℂ)‖ ≤ ((|(n : ℚ)| : ℚ) : ℝ)
    rw [Complex.norm_intCast]
    push_cast
    rfl
  | shrinkA => exact hA
  | shrinkB => exact hB
  | restA => exact hA'
  | restB => exact hB'
  | prod => simpa [eval, size] using hz
  | rem => exact hw
  | cosine => exact ht
  | add p q hp hq =>
    simp only [eval, size, Rat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  | sub p q hp hq =>
    simp only [eval, size, Rat.cast_add]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [eval, size, Rat.cast_mul]
    rw [norm_mul]
    exact mul_le_mul hp hq (norm_nonneg _) (Rat.cast_nonneg.2 (cast0 hp))
  | pow p n hp =>
    simp only [eval, size, Rat.cast_pow]
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hp n
  | neg p hp =>
    simp only [eval, size]
    rwa [norm_neg]

/-- The value at real arguments. -/
theorem eval_ofReal (A B z w t : ℝ) (p : Poly) :
    p.eval (A : ℂ) B z w t = (p.eval A B z w t : ℝ) := by
  induction p <;> simp_all [eval]

end Poly

/-- A term of a numerator: the exponents of the two outer lengths and the coefficient. -/
structure NumTerm where
  /-- The exponent of the first length. -/
  d : ℕ
  /-- The exponent of the second length. -/
  e : ℕ
  /-- The coefficient. -/
  c : Poly

namespace NumTerm

local notation "A" => Poly.shrinkA
local notation "B" => Poly.shrinkB
local notation "A'" => Poly.restA
local notation "B'" => Poly.restB
local notation "z" => Poly.prod
local notation "w" => Poly.rem
local notation "t" => Poly.cosine

/-- The terms of `Lbl.num1`. -/
def row1 : List NumTerm :=
  [⟨2, 0, A' * (4 * B ^ 2 * t * (A + 1))⟩,
   ⟨1, 1, A' * (4 * B * (2 * A * B * t ^ 2 - A + 2 * B * t ^ 2 - B * w - B - 2 * t ^ 2 + 1))⟩,
   ⟨1, 1, B' * (4 * (-A ^ 2 * w + 2 * B * t ^ 2 - B))⟩,
   ⟨0, 2, A' * (4 * t * (A + 1) * (B - 1) ^ 2)⟩,
   ⟨0, 2, B' * (4 * t * (B - 1))⟩,
   ⟨1, 1, z * (8 * A * B * t * (t ^ 2 - w - 1))⟩,
   ⟨1, 1, (A' * B') * (8 * w * (t - 1) * (t + 1))⟩]

/-- The terms of `Lbl.num2`. -/
def row2 : List NumTerm :=
  [⟨1, 1, (24 * (t - 1) * (t + 1))⟩,
   ⟨0, 2, (-8 * t * (t - 1) * (t + 1))⟩,
   ⟨1, 1, A' * (-8 * B * (t - 1) * (t + 1) * (B * w + B + 2))⟩,
   ⟨1, 1, B' * (-8 * (B + 3) * (t - 1) * (t + 1))⟩,
   ⟨0, 2, A' * (8 * B ^ 2 * t * (A + 1) * (t - 1) * (t + 1))⟩,
   ⟨0, 2, B' * (8 * t * (B + 1) * (t - 1) * (t + 1))⟩,
   ⟨1, 1, z * (16 * A * B * t * (t - 1) * (t + 1))⟩,
   ⟨1, 1, (A' * B') * (16 * w * (t - 1) * (t + 1))⟩]

/-- The terms of `Lbl.num3`. -/
def row3 : List NumTerm :=
  [⟨2, 0, (-6 * t)⟩,
   ⟨1, 1, (-4 * (2 * t ^ 2 + 1))⟩,
   ⟨0, 2, (-6 * t)⟩,
   ⟨2, 0, A' * (-4 * B * t * (A * B + B - 2))⟩,
   ⟨2, 0, B' * (-2 * t * (B - 3))⟩,
   ⟨1, 1, A' * (-2 * (4 * A * B ^ 2 * t ^ 2 - 2 * A * B + A + 8 * B ^ 2 * t ^ 2 - 2 * B ^ 2 * w - 2
     * B ^ 2 - 8 * B * t ^ 2 - 2 * B + 1))⟩,
   ⟨1, 1, B' * (-2 * (4 * A ^ 2 * t ^ 2 - 2 * A ^ 2 * w + 4 * B * t ^ 2 - B - 4 * t ^ 2 - 3))⟩,
   ⟨0, 2, A' * (-2 * t * (2 * A * B ^ 2 - 4 * A * B + 3 * A + 2 * B ^ 2 - 8 * B + 3))⟩,
   ⟨0, 2, B' * (-4 * t * (B - 3))⟩,
   ⟨1, 1, z * (-8 * A * B * t * (2 * t ^ 2 - w))⟩,
   ⟨2, 0, (A' * B') * (-8 * t * w)⟩,
   ⟨1, 1, (A' * B') * (-16 * t ^ 2 * w)⟩,
   ⟨0, 2, (A' * B') * (-8 * t * w)⟩]

/-- The terms of `Lbl.num4`. -/
def row4 : List NumTerm :=
  [⟨1, 1, (-4 * (2 * t ^ 2 - 5))⟩,
   ⟨0, 2, (-4 * t * (2 * t ^ 2 - 5))⟩,
   ⟨2, 0, A' * (8 * B ^ 2 * t * (A + 1))⟩,
   ⟨1, 1, A' * (-8 * B * (-2 * A * B * t ^ 2 + A + B * t ^ 2 * w - 3 * B * t ^ 2 + 3))⟩,
   ⟨1, 1, B' * (4 * (-2 * A ^ 2 * w + 2 * B * t ^ 2 + B + 2 * t ^ 2 - 5))⟩,
   ⟨0, 2, A' * (4 * t * (2 * A * B ^ 2 * t ^ 2 - 4 * A * B + 3 * A + 2 * B ^ 2 * t ^ 2 - 8 * B +
     3))⟩,
   ⟨0, 2, B' * (8 * t * (B * t ^ 2 + t ^ 2 - 4))⟩,
   ⟨1, 1, z * (-16 * A * B * t * (w - 1))⟩,
   ⟨1, 1, (A' * B') * (16 * w)⟩,
   ⟨0, 2, (A' * B') * (16 * t * w)⟩]

/-- The terms of `Lbl.num5`. -/
def row5 : List NumTerm :=
  [⟨4, 0, (12 * t)⟩,
   ⟨3, 1, (4 * (5 * t ^ 2 + 1))⟩,
   ⟨2, 2, (4 * t * (t ^ 2 + 2))⟩,
   ⟨4, 0, A' * (4 * B * t * (A * B + B - 4))⟩,
   ⟨4, 0, B' * (4 * t * (B - 3))⟩,
   ⟨3, 1, A' * (2 * (5 * A * B ^ 2 * t ^ 2 - 2 * A * B + 2 * A + 5 * B ^ 2 * t ^ 2 - 16 * B * t ^ 2
     - 2 * B + 2))⟩,
   ⟨3, 1, B' * (4 * (4 * A ^ 2 * t ^ 2 - A ^ 2 * w + 3 * B * t ^ 2 - B - 5 * t ^ 2 - 2))⟩,
   ⟨2, 2, A' * (2 * t * (2 * A * B ^ 2 * t ^ 2 + 2 * A * B ^ 2 - 5 * A * B + 4 * A + 2 * B ^ 2 * t ^
     2 + 2 * B ^ 2 - 4 * B * t ^ 2 - 9 * B + 4))⟩,
   ⟨2, 2, B' * (2 * t * (2 * B * t ^ 2 + B - 2 * t ^ 2 - 8))⟩,
   ⟨1, 3, A' * (2 * (A + 1) * (B - 1) * (B * t ^ 2 - t ^ 2 - 2))⟩,
   ⟨1, 3, B' * (2 * (B * t ^ 2 - t ^ 2 - 2))⟩,
   ⟨0, 4, A' * (-2 * t * (A + 1) * (B - 1))⟩,
   ⟨0, 4, B' * (-2 * t)⟩,
   ⟨3, 1, z * (2 * A * B * t * (16 * t ^ 2 - 5 * w))⟩,
   ⟨2, 2, z * (4 * A * B * (t ^ 2 + 1) * (2 * t ^ 2 - w))⟩,
   ⟨1, 3, z * (-2 * A * B * t * w)⟩,
   ⟨4, 0, (A' * B') * (16 * t * w)⟩,
   ⟨3, 1, (A' * B') * (32 * t ^ 2 * w)⟩,
   ⟨2, 2, (A' * B') * (8 * t * w * (t ^ 2 + 1))⟩]

/-- The terms of `Lbl.num6`. -/
def row6 : List NumTerm :=
  [⟨4, 0, (12 * t * (t - 1) * (t + 1))⟩,
   ⟨3, 1, (4 * (2 * t ^ 4 - t ^ 2 - 4))⟩,
   ⟨2, 2, (12 * t * (t - 2) * (t + 2))⟩,
   ⟨1, 3, (4 * (2 * t ^ 4 - 5 * t ^ 2 - 6))⟩,
   ⟨0, 4, (4 * t * (2 * t ^ 2 - 5))⟩,
   ⟨4, 0, A' * (-2 * B ^ 2 * t * (A + 1) * (2 * t - 1) * (2 * t + 1))⟩,
   ⟨4, 0, B' * (-12 * t * (B + 1) * (t - 1) * (t + 1))⟩,
   ⟨3, 1, A' * (-2 * B * (4 * A * B * t ^ 4 + 11 * A * B * t ^ 2 - 4 * A * t ^ 2 + A + 4 * B * t ^ 4
     + 11 * B * t ^ 2 - 8 * t ^ 2 - 3))⟩,
   ⟨3, 1, B' * (-2 * (-4 * A ^ 2 * t ^ 2 * w + A ^ 2 * w + 4 * B * t ^ 4 + 6 * B * t ^ 2 - 5 * B + 4
     * t ^ 4 - 2 * t ^ 2 - 8))⟩,
   ⟨2, 2, A' * (-2 * t * (18 * A * B ^ 2 * t ^ 2 + 9 * A * B ^ 2 - 4 * A * B * t ^ 2 - 11 * A * B +
     5 * A + 18 * B ^ 2 * t ^ 2 + 9 * B ^ 2 - 8 * B * t ^ 2 - 31 * B + 5))⟩,
   ⟨2, 2, B' * (-2 * t * (14 * B * t ^ 2 + 2 * B + 6 * t ^ 2 - 29))⟩,
   ⟨1, 3, A' * (-2 * (4 * A * B ^ 2 * t ^ 4 + 17 * A * B ^ 2 * t ^ 2 - 18 * A * B * t ^ 2 - 9 * A *
     B + 11 * A * t ^ 2 + 5 * A + 4 * B ^ 2 * t ^ 4 - 4 * B ^ 2 * t ^ 2 * w + 21 * B ^ 2 * t ^ 2 - 2
     * B ^ 2 * w - 2 * B ^ 2 - 34 * B * t ^ 2 - 17 * B + 11 * t ^ 2 + 5))⟩,
   ⟨1, 3, B' * (-2 * (4 * B * t ^ 4 + 13 * B * t ^ 2 + 4 * t ^ 4 - 21 * t ^ 2 - 17))⟩,
   ⟨0, 4, A' * (-2 * t * (4 * A * B ^ 2 * t ^ 2 + 2 * A * B ^ 2 - 4 * A * B * t ^ 2 - 17 * A * B + 4
     * A * t ^ 2 + 13 * A + 4 * B ^ 2 * t ^ 2 + 2 * B ^ 2 - 4 * B * t ^ 2 - 25 * B + 4 * t ^ 2 +
     13))⟩,
   ⟨0, 4, B' * (-2 * t * (4 * B * t ^ 2 + 2 * B - 23))⟩,
   ⟨3, 1, z * (2 * A * B * t * (4 * t ^ 2 * w - 4 * t ^ 2 + 11 * w - 4))⟩,
   ⟨2, 2, z * (-2 * A * B * (4 * t ^ 4 - 18 * t ^ 2 * w + 20 * t ^ 2 - 9 * w))⟩,
   ⟨1, 3, z * (2 * A * B * t * (4 * t ^ 2 * w - 16 * t ^ 2 + 17 * w - 8))⟩,
   ⟨3, 1, (A' * B') * (-8 * w * (t ^ 2 + 1))⟩,
   ⟨2, 2, (A' * B') * (-8 * t * w * (t ^ 2 + 5))⟩,
   ⟨1, 3, (A' * B') * (-16 * w * (2 * t ^ 2 + 1))⟩,
   ⟨0, 4, (A' * B') * (-16 * t * w)⟩]

/-- The terms of `Lbl.num7`. -/
def row7 : List NumTerm :=
  [⟨4, 0, (12 * t * (t - 1) * (t + 1))⟩,
   ⟨3, 1, (4 * (2 * t ^ 4 - 4 * t ^ 2 - 1))⟩,
   ⟨2, 2, (-4 * t * (t ^ 2 + 2))⟩,
   ⟨4, 0, A' * (-2 * B ^ 2 * t * (A + 1) * (2 * t - 1) * (2 * t + 1))⟩,
   ⟨4, 0, B' * (-12 * t * (B + 1) * (t - 1) * (t + 1))⟩,
   ⟨3, 1, A' * (-2 * B * (4 * A * B * t ^ 4 + 3 * A * B * t ^ 2 - 4 * A * t ^ 2 + A + 4 * B * t ^ 4
     + 3 * B * t ^ 2 - 8 * t ^ 2 - 3))⟩,
   ⟨3, 1, B' * (-2 * (-4 * A ^ 2 * t ^ 2 * w + A ^ 2 * w + 4 * B * t ^ 4 + B + 4 * t ^ 4 - 8 * t ^ 2
     - 2))⟩,
   ⟨2, 2, A' * (-2 * t * (6 * A * B ^ 2 * t ^ 2 - A * B ^ 2 - 4 * A * B * t ^ 2 - 3 * A * B + 5 * A
     + 6 * B ^ 2 * t ^ 2 - B ^ 2 - 8 * B * t ^ 2 - 7 * B + 5))⟩,
   ⟨2, 2, B' * (-2 * t * (6 * B * t ^ 2 - 2 * B - 2 * t ^ 2 - 9))⟩,
   ⟨1, 3, A' * (-2 * (A + 1) * (B - 1) * (B * t ^ 2 - 5 * t ^ 2 + 1))⟩,
   ⟨1, 3, B' * (-2 * (B * t ^ 2 - 5 * t ^ 2 + 1))⟩,
   ⟨0, 4, A' * (2 * t * (A + 1) * (B - 1))⟩,
   ⟨0, 4, B' * (2 * t)⟩,
   ⟨3, 1, z * (2 * A * B * t * (4 * t ^ 2 * w - 4 * t ^ 2 + 3 * w - 4))⟩,
   ⟨2, 2, z * (-2 * A * B * (4 * t ^ 4 - 6 * t ^ 2 * w + 4 * t ^ 2 + w))⟩,
   ⟨1, 3, z * (2 * A * B * t * w)⟩,
   ⟨3, 1, (A' * B') * (-8 * w * (t ^ 2 + 1))⟩,
   ⟨2, 2, (A' * B') * (-8 * t * w * (t ^ 2 + 1))⟩]

/-- The terms of `Lbl.num8`. -/
def row8 : List NumTerm :=
  [⟨4, 0, (4 * t * (2 * t ^ 2 - 5))⟩,
   ⟨3, 1, (4 * (2 * t ^ 4 - 4 * t ^ 2 - 1))⟩,
   ⟨4, 0, A' * (-4 * B * t * (2 * A * B * t ^ 2 + A * B + 2 * B * t ^ 2 + B - 4))⟩,
   ⟨4, 0, B' * (-4 * t * (2 * B * t ^ 2 - B + 2 * t ^ 2 - 5))⟩,
   ⟨3, 1, A' * (-4 * (2 * A * B ^ 2 * t ^ 4 + 4 * A * B ^ 2 * t ^ 2 - 2 * A * B * t ^ 2 - A * B + A
     + 2 * B ^ 2 * t ^ 4 + 4 * B ^ 2 * t ^ 2 - 6 * B * t ^ 2 - B + 1))⟩,
   ⟨3, 1, B' * (-4 * (-2 * A ^ 2 * t ^ 2 * w + 4 * A ^ 2 * t ^ 2 - A ^ 2 * w + 2 * B * t ^ 4 + 2 * B
     * t ^ 2 - B + 2 * t ^ 4 - 4 * t ^ 2 - 2))⟩,
   ⟨2, 2, A' * (-4 * t * (A + 1) * (B - 1) * (2 * B * t ^ 2 + B - 3))⟩,
   ⟨2, 2, B' * (-4 * t * (2 * B * t ^ 2 + B - 3))⟩,
   ⟨1, 3, A' * (4 * (A + 1) * (B - 1) * (2 * t ^ 2 + 1))⟩,
   ⟨1, 3, B' * (4 * (2 * t ^ 2 + 1))⟩,
   ⟨3, 1, z * (8 * A * B * t * (t ^ 2 * w - 2 * t ^ 2 + 2 * w))⟩,
   ⟨2, 2, z * (4 * A * B * w * (2 * t ^ 2 + 1))⟩,
   ⟨4, 0, (A' * B') * (-16 * t * w)⟩,
   ⟨3, 1, (A' * B') * (-16 * t ^ 2 * w)⟩]

/-- The terms of `Lbl.num9`. -/
def row9 : List NumTerm :=
  [⟨2, 0, (6 * t)⟩,
   ⟨1, 1, (4 * (t ^ 2 + 2))⟩,
   ⟨0, 2, (6 * t)⟩,
   ⟨2, 0, A' * (2 * B * t * (A * B + B - 4))⟩,
   ⟨2, 0, B' * (2 * t * (B - 3))⟩,
   ⟨1, 1, A' * (2 * (2 * A * B ^ 2 * t ^ 2 - A * B + A + 6 * B ^ 2 * t ^ 2 - B ^ 2 * w - B ^ 2 - 4 *
     B * t ^ 2 - 5 * B + 1))⟩,
   ⟨1, 1, B' * (2 * (4 * A ^ 2 * t ^ 2 - A ^ 2 * w + 2 * B * t ^ 2 - 2 * t ^ 2 - 5))⟩,
   ⟨0, 2, A' * (2 * t * (A * B ^ 2 - 2 * A * B + 2 * A + B ^ 2 - 6 * B + 2))⟩,
   ⟨0, 2, B' * (2 * t * (B - 5))⟩,
   ⟨1, 1, z * (4 * A * B * t * (2 * t ^ 2 - w + 2))⟩,
   ⟨2, 0, (A' * B') * (8 * t * w)⟩,
   ⟨1, 1, (A' * B') * (8 * w * (t ^ 2 + 1))⟩,
   ⟨0, 2, (A' * B') * (8 * t * w)⟩]

/-- The terms of `Lbl.num10`. -/
def row10 : List NumTerm :=
  [⟨3, 1, (-4 * (t - 1) * (t + 1))⟩,
   ⟨2, 2, (-4 * t * (t - 1) * (t + 1))⟩,
   ⟨1, 3, (-4 * (t - 1) * (t + 1))⟩,
   ⟨4, 0, A' * (-2 * B ^ 2 * t * (A + 1))⟩,
   ⟨3, 1, A' * (-2 * B * (3 * A * B * t ^ 2 - A + 3 * B * t ^ 2 - 4 * t ^ 2 + 3))⟩,
   ⟨3, 1, B' * (-2 * (-A ^ 2 * w + 2 * B * t ^ 2 - B - 2 * t ^ 2 + 2))⟩,
   ⟨2, 2, A' * (-2 * t * (2 * A * B ^ 2 * t ^ 2 + 2 * A * B ^ 2 - 3 * A * B + A + 2 * B ^ 2 * t ^ 2
     + 2 * B ^ 2 - 4 * B * t ^ 2 + B + 1))⟩,
   ⟨2, 2, B' * (-2 * t * (2 * B * t ^ 2 - 2 * t ^ 2 + 1))⟩,
   ⟨1, 3, A' * (-2 * (3 * A * B ^ 2 * t ^ 2 - 2 * A * B * t ^ 2 - 2 * A * B + A * t ^ 2 + A + 3 * B
     ^ 2 * t ^ 2 - B ^ 2 * w - B ^ 2 - 6 * B * t ^ 2 + 2 * B + t ^ 2 + 1))⟩,
   ⟨1, 3, B' * (-2 * (B - 1) * (3 * t ^ 2 - 1))⟩,
   ⟨0, 4, A' * (-2 * t * (A + 1) * (B - 2) * (B - 1))⟩,
   ⟨0, 4, B' * (-2 * t * (B - 2))⟩,
   ⟨3, 1, z * (-2 * A * B * t * (4 * t ^ 2 - 3 * w - 4))⟩,
   ⟨2, 2, z * (-4 * A * B * (2 * t ^ 4 - t ^ 2 * w - 2 * t ^ 2 - w))⟩,
   ⟨1, 3, z * (-2 * A * B * t * (4 * t ^ 2 - 3 * w - 4))⟩,
   ⟨3, 1, (A' * B') * (-8 * w * (t - 1) * (t + 1))⟩,
   ⟨2, 2, (A' * B') * (-8 * t * w * (t - 1) * (t + 1))⟩,
   ⟨1, 3, (A' * B') * (-8 * w * (t - 1) * (t + 1))⟩]

/-- The terms of `Lbl.num11`. -/
def row11 : List NumTerm :=
  [⟨4, 0, (8 * t * (t - 2) * (t + 2))⟩,
   ⟨3, 1, (4 * (2 * t ^ 4 - 12 * t ^ 2 - 5))⟩,
   ⟨2, 2, (-48 * t)⟩,
   ⟨1, 3, (4 * (2 * t ^ 4 - 2 * t ^ 2 - 3))⟩,
   ⟨4, 0, A' * (-8 * B * t * (A * B * t ^ 2 + A * B + B * t ^ 2 + B - 4))⟩,
   ⟨4, 0, B' * (-8 * t * (B * t ^ 2 + t ^ 2 - 4))⟩,
   ⟨3, 1, A' * (-4 * (2 * A * B ^ 2 * t ^ 4 + 9 * A * B ^ 2 * t ^ 2 - 2 * A * B * t ^ 2 - 2 * A * B
     + 2 * A + 2 * B ^ 2 * t ^ 4 + 9 * B ^ 2 * t ^ 2 - 18 * B * t ^ 2 - 6 * B + 2))⟩,
   ⟨3, 1, B' * (-4 * (-2 * A ^ 2 * t ^ 2 * w + 8 * A ^ 2 * t ^ 2 - 2 * A ^ 2 * w + 2 * B * t ^ 4 + 6
     * B * t ^ 2 - B + 2 * t ^ 4 - 12 * t ^ 2 - 7))⟩,
   ⟨2, 2, A' * (-2 * t * (16 * A * B ^ 2 * t ^ 2 + 5 * A * B ^ 2 - 4 * A * B * t ^ 2 - 18 * A * B +
     14 * A + 16 * B ^ 2 * t ^ 2 + 5 * B ^ 2 - 12 * B * t ^ 2 - 42 * B + 14))⟩,
   ⟨2, 2, B' * (-4 * t * (6 * B * t ^ 2 + 2 * B - 19))⟩,
   ⟨1, 3, A' * (-2 * (4 * A * B ^ 2 * t ^ 4 + 4 * A * B ^ 2 * t ^ 2 - 16 * A * B * t ^ 2 - 5 * A * B
     + 12 * A * t ^ 2 + 4 * A + 4 * B ^ 2 * t ^ 4 + 4 * B ^ 2 * t ^ 2 - B ^ 2 * w - B ^ 2 - 20 * B *
     t ^ 2 - 9 * B + 12 * t ^ 2 + 4))⟩,
   ⟨1, 3, B' * (-2 * (4 * B * t ^ 4 + 4 * B * t ^ 2 - B + 4 * t ^ 4 - 16 * t ^ 2 - 10))⟩,
   ⟨0, 4, A' * (2 * t * (A + 1) * (B - 1) * (-B + 4 * t ^ 2 + 3))⟩,
   ⟨0, 4, B' * (2 * t * (-B + 4 * t ^ 2 + 3))⟩,
   ⟨3, 1, z * (4 * A * B * t * (2 * t ^ 2 * w - 16 * t ^ 2 + 9 * w - 4))⟩,
   ⟨2, 2, z * (-2 * A * B * (8 * t ^ 4 - 16 * t ^ 2 * w + 24 * t ^ 2 - 5 * w))⟩,
   ⟨1, 3, z * (8 * A * B * t * (t ^ 2 + 1) * (w - 1))⟩,
   ⟨4, 0, (A' * B') * (-32 * t * w)⟩,
   ⟨3, 1, (A' * B') * (-16 * w * (4 * t ^ 2 + 1))⟩,
   ⟨2, 2, (A' * B') * (-16 * t * w * (t ^ 2 + 3))⟩,
   ⟨1, 3, (A' * B') * (-8 * w * (t ^ 2 + 1))⟩]

/-- The terms of `Lbl.num12`. -/
def row12 : List NumTerm :=
  [⟨3, 1, (-2 * (2 * t ^ 4 + 1))⟩,
   ⟨1, 3, (2 * (2 * t ^ 4 + 1))⟩,
   ⟨4, 0, A' * (-B ^ 2 * t * (A + 1))⟩,
   ⟨3, 1, A' * (B * (4 * A * B * t ^ 4 - 6 * A * B * t ^ 2 + A + 4 * B * t ^ 4 - 6 * B * t ^ 2 + 4 *
     t ^ 2 + 5))⟩,
   ⟨3, 1, B' * (A ^ 2 * w + 4 * B * t ^ 4 - 4 * B * t ^ 2 - 3 * B + 4 * t ^ 4 + 2)⟩,
   ⟨2, 2, A' * (-t * (A + 1) * (4 * B * t ^ 2 - 6 * B + 3))⟩,
   ⟨2, 2, B' * (t * (4 * B * t ^ 2 - 3 * B + 3))⟩,
   ⟨1, 3, A' * (-4 * A * B ^ 2 * t ^ 4 + 6 * A * B ^ 2 * t ^ 2 - 2 * A * t ^ 2 + 3 * A - 4 * B ^ 2 *
     t ^ 4 + 6 * B ^ 2 * t ^ 2 - B ^ 2 * w - B ^ 2 - 4 * B * t ^ 2 - 4 * B - 2 * t ^ 2 + 3)⟩,
   ⟨1, 3, B' * (-4 * B * t ^ 4 + 6 * B * t ^ 2 - B - 4 * t ^ 4 + 2 * t ^ 2 - 5)⟩,
   ⟨0, 4, A' * (t * (A + 1) * (B - 1) * (B + 4 * t ^ 2 - 5))⟩,
   ⟨0, 4, B' * (t * (B + 4 * t ^ 2 - 5))⟩,
   ⟨3, 1, z * (-2 * A * B * t * (2 * t ^ 2 * w + 2 * t ^ 2 - 3 * w + 2))⟩,
   ⟨1, 3, z * (2 * A * B * t * (2 * t ^ 2 * w + 2 * t ^ 2 - 3 * w + 2))⟩,
   ⟨3, 1, (A' * B') * (-4 * w * (t ^ 2 + 1))⟩,
   ⟨1, 3, (A' * B') * (4 * w * (t ^ 2 + 1))⟩]

end NumTerm

/-- The terms of the twelve numerators. -/
def numTerms : Fin 12 → List NumTerm :=
  ![NumTerm.row1, NumTerm.row2, NumTerm.row3, NumTerm.row4, NumTerm.row5, NumTerm.row6,
    NumTerm.row7, NumTerm.row8, NumTerm.row9, NumTerm.row10, NumTerm.row11, NumTerm.row12]

open QED.TotalProof.Lbl in
/-- **The terms give the numerators.** -/
theorem numTerms_eval (A B z w t Q₁ Q₂ : ℝ) (i : Fin 12) :
    ((numTerms i).map fun a ↦ a.c.eval A B z w t * (Q₁ ^ a.d * Q₂ ^ a.e)).sum =
      numer A B z w t Q₁ Q₂ i := by
  fin_cases i
  · change (NumTerm.row1.map _).sum = num1 A B z w t Q₁ Q₂
    simp only [NumTerm.row1, num1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row2.map _).sum = num2 A B z w t Q₁ Q₂
    simp only [NumTerm.row2, num2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row3.map _).sum = num3 A B z w t Q₁ Q₂
    simp only [NumTerm.row3, num3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row4.map _).sum = num4 A B z w t Q₁ Q₂
    simp only [NumTerm.row4, num4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row5.map _).sum = num5 A B z w t Q₁ Q₂
    simp only [NumTerm.row5, num5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row6.map _).sum = num6 A B z w t Q₁ Q₂
    simp only [NumTerm.row6, num6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row7.map _).sum = num7 A B z w t Q₁ Q₂
    simp only [NumTerm.row7, num7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row8.map _).sum = num8 A B z w t Q₁ Q₂
    simp only [NumTerm.row8, num8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row9.map _).sum = num9 A B z w t Q₁ Q₂
    simp only [NumTerm.row9, num9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row10.map _).sum = num10 A B z w t Q₁ Q₂
    simp only [NumTerm.row10, num10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row11.map _).sum = num11 A B z w t Q₁ Q₂
    simp only [NumTerm.row11, num11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring
  · change (NumTerm.row12.map _).sum = num12 A B z w t Q₁ Q₂
    simp only [NumTerm.row12, num12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Poly.eval_sub, Poly.eval_pow,
      Poly.eval]
    ring

/-- The sum of the bounds of the coefficients of a numerator. -/
def rowSize (a b Ω T : ℚ) (i : Fin 12) : ℚ := ((numTerms i).map fun x ↦ x.c.size a b Ω T).sum

/-- The exponents of the lengths: their sum is `2` for the first four kernels and the ninth, and `4`
for the others. -/
theorem numTerms_degree : ∀ i, ∀ a ∈ numTerms i,
    a.d + a.e = if (i : ℕ) < 4 ∨ (i : ℕ) = 8 then 2 else 4 := by
  decide

end QED.FourLoop.SetFourA.Num.Bound
