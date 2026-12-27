/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.TailTable
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds of the numerators from their tables

The arguments `a, b, z` are in `[0, 1]`, and `|w|, |t| ≤ 1`.

* `abs_value_le`: a value is at most `norm l α β` for `0 ≤ x ≤ α` and `0 ≤ y ≤ β`.
* `value_near_base`: when the first length is `r ≤ 1` and the second one is between `1` and `1 + r`,
  the value is within `r * change l` of `base l a b₀ τ`. The function `base` collects the terms
  without the first length and without `w`; it is odd in `τ` for a table with `parity l`.
* `mirror`: the table with the two lengths exchanged.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Tail

/-- The sum of the moduli of the coefficients times powers of the bounds of the two lengths. -/
def norm : List Term → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (c, _, _, _, _, _, d, e) :: l, α, β => c.natAbs * α ^ d * β ^ e + norm l α β

/-- The table for the exchanged lengths. -/
def mirror : List Term → List Term
  | [] => []
  | (c, i, j, g, h, k, d, e) :: l => (c, j, i, g, h, k, e, d) :: mirror l

/-- Every term without the first length either has no `z`, no `w` and an odd power of `t`, or it has
all three factors `a`, `b`, `w`. -/
def parity : List Term → Bool
  | [] => true
  | (_, i, j, g, h, k, d, _) :: l =>
    (d != 0 || (h == 0 && g == 0 && k % 2 == 1) || (h != 0 && i != 0 && j != 0)) && parity l

/-- The sum of the terms without the first length and without `w`, at `y = 1`. -/
def base : List Term → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, i, j, _, h, k, d, _) :: l, a, b, t =>
    (if d = 0 ∧ h = 0 then c * a ^ i * b ^ j * t ^ k else 0) + base l a b t

/-- The bound of `base`. -/
def baseNorm : List Term → ℕ
  | [] => 0
  | (c, _, _, _, h, _, d, _) :: l => (if d = 0 ∧ h = 0 then c.natAbs else 0) + baseNorm l

/-- The bound of the difference from `base`, in units of `r`. -/
def change : List Term → ℕ
  | [] => 0
  | (c, _, j, _, h, k, d, e) :: l =>
    c.natAbs * 2 ^ e * (if d ≠ 0 then 1 else if h ≠ 0 then 4 else 3 * j + k + 1) + change l

theorem value_mirror (l : List Term) (a b z w t x y : ℝ) :
    value (mirror l) a b z w t x y = value l b a z w t y x := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [mirror, value, value, ih]; ring

theorem abs_pow_le_one' {u : ℝ} (hu : |u| ≤ 1) (n : ℕ) : |u ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu

/-- The factor of a term without the lengths. -/
theorem abs_factor_le {a b z w t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1)
    (ht : |t| ≤ 1) (i j g h k : ℕ) : |a ^ i * b ^ j * z ^ g * w ^ h * t ^ k| ≤ 1 := by
  have m {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv
  exact m (m (m (m (abs_pow_le_one' ha i) (abs_pow_le_one' hb j)) (abs_pow_le_one' hz g))
    (abs_pow_le_one' hw h)) (abs_pow_le_one' ht k)

theorem abs_value_le {a b z w t x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hz : |z| ≤ 1)
    (hw : |w| ≤ 1) (ht : |t| ≤ 1) {α β : ℕ} (hx : 0 ≤ x) (hxα : x ≤ α) (hy : 0 ≤ y) (hyβ : y ≤ β)
    (l : List Term) : |value l a b z w t x y| ≤ norm l α β := by
  induction l with
  | nil => simp [value, norm]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [value, norm]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [show (c : ℝ) * a ^ i * b ^ j * z ^ g * w ^ h * t ^ k * x ^ d * y ^ e =
      c * (a ^ i * b ^ j * z ^ g * w ^ h * t ^ k) * (x ^ d * y ^ e) by ring, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg hx d) (pow_nonneg hy e)), Nat.cast_natAbs, Int.cast_abs,
      mul_assoc |(c : ℝ)|]
    have f := abs_factor_le ha hb hz hw ht i j g h k
    calc _ ≤ |(c : ℝ)| * (1 * ((α : ℝ) ^ d * (β : ℝ) ^ e)) := by gcongr
      _ = _ := by ring

theorem base_neg {l : List Term} (hl : parity l = true) (a b t : ℝ) :
    base l a b (-t) = -base l a b t := by
  induction l with
  | nil => simp [base]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [parity, Bool.and_eq_true] at hl
    rw [base, base, ih hl.2, neg_add]
    congr 1
    split_ifs with hd
    · obtain ⟨rfl, rfl⟩ := hd
      have hk : Odd k := by
        have := hl.1
        simp at this
        exact Nat.odd_iff.mpr this.2
      rw [hk.neg_pow]; ring
    · simp

theorem abs_base_le {a b t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : |t| ≤ 1) (l : List Term) :
    |base l a b t| ≤ baseNorm l := by
  induction l with
  | nil => simp [base, baseNorm]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [base, baseNorm]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · have f := abs_factor_le ha hb (z := 1) (w := 1) (by simp) (by simp) ht i j 0 0 k
      rw [show (c : ℝ) * a ^ i * b ^ j * t ^ k =
        c * (a ^ i * b ^ j * 1 ^ 0 * 1 ^ 0 * t ^ k) by ring, abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) f
    · simp

theorem abs_pow_sub_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (n : ℕ) :
    |u ^ n - v ^ n| ≤ n * |u - v| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u ^ (n + 1) - v ^ (n + 1) = u ^ n * (u - v) + (u ^ n - v ^ n) * v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_of_le_one_left (abs_nonneg (u - v)) (abs_pow_le_one' hu n)
    have h₂ := mul_le_of_le_one_right (abs_nonneg (u ^ n - v ^ n)) hv
    push_cast
    linarith

theorem pow_sub_one_le {r y : ℝ} (hr₁ : r ≤ 1) (hy : 1 ≤ y) (hy' : y ≤ 1 + r) (n : ℕ) :
    1 ≤ y ^ n ∧ y ^ n ≤ 2 ^ n ∧ y ^ n - 1 ≤ (2 ^ n - 1) * r := by
  refine ⟨one_le_pow₀ hy, pow_le_pow_left₀ (by linarith) (by linarith) n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : y ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h₂ : y ^ n * (y - 1) ≤ 2 ^ n * r :=
      mul_le_mul h₁ (by linarith) (by linarith) (by positivity)
    have e : y ^ (n + 1) - 1 = y ^ n * (y - 1) + (y ^ n - 1) := by ring
    rw [e, pow_succ (2 : ℝ)]
    linarith

/-- **The numerator for a short first length.** -/
theorem value_near_base {l : List Term} (hl : parity l = true) {a b b₀ z w t τ r y : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hb₀ : |b₀| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1) (ht : |t| ≤ 1)
    (hτ : |τ| ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hy : 1 ≤ y) (hy' : y ≤ 1 + r)
    (h₁ : |b - b₀| ≤ 3 * r) (h₂ : |t - τ| ≤ r) (h₃ : |a * b * w| ≤ 4 * r) :
    |value l a b z w t r y - base l a b₀ τ| ≤ r * change l := by
  induction l with
  | nil => simp [value, base, change]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [parity, Bool.and_eq_true] at hl
    rw [value, base, change, add_sub_add_comm]
    push_cast
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hl.2))
    obtain ⟨y₁, y₂, y₃⟩ := pow_sub_one_le hr₁ hy hy' e
    have y₀ : 0 ≤ y ^ e := by linarith
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases hd : d = 0
    · subst hd
      by_cases hh : h = 0
      · subst hh
        have hg : g = 0 := by
          have := hl.1
          simp at this
          exact this.1
        subst hg
        simp only [ne_eq, not_true_eq_false, ite_false, and_self, ite_true, pow_zero, mul_one]
        have p₁ := (abs_pow_sub_le hb hb₀ j).trans
          (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg j))
        have p₂ := (abs_pow_sub_le ht hτ k).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k))
        have q₁ := abs_pow_le_one' ha i
        have q₂ := abs_pow_le_one' hb₀ j
        have q₃ := abs_pow_le_one' ht k
        have q₄ := abs_pow_le_one' hτ k
        rw [show (c : ℝ) * a ^ i * b ^ j * t ^ k * y ^ e - c * a ^ i * b₀ ^ j * τ ^ k =
          c * (a ^ i * ((b ^ j - b₀ ^ j) * t ^ k * y ^ e + b₀ ^ j * (t ^ k - τ ^ k) * y ^ e +
            b₀ ^ j * τ ^ k * (y ^ e - 1))) by ring, abs_mul, abs_mul]
        have s₁ : |(b ^ j - b₀ ^ j) * t ^ k * y ^ e| ≤ j * (3 * r) * 1 * 2 ^ e := by
          rw [abs_mul, abs_mul, abs_of_nonneg y₀]; gcongr
        have s₂ : |b₀ ^ j * (t ^ k - τ ^ k) * y ^ e| ≤ 1 * (k * r) * 2 ^ e := by
          rw [abs_mul, abs_mul, abs_of_nonneg y₀]; gcongr
        have s₃ : |b₀ ^ j * τ ^ k * (y ^ e - 1)| ≤ 1 * 1 * ((2 ^ e - 1) * r) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y ^ e - 1)]; gcongr
        have s := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s₁ s₂)) s₃)
        have s' := mul_le_mul q₁ s (abs_nonneg _) zero_le_one
        calc _ ≤ |(c : ℝ)| * (1 * (j * (3 * r) * 1 * 2 ^ e + 1 * (k * r) * 2 ^ e +
              1 * 1 * ((2 ^ e - 1) * r))) := by gcongr
          _ ≤ |(c : ℝ)| * (1 * (j * (3 * r) * 1 * 2 ^ e + 1 * (k * r) * 2 ^ e +
              1 * 1 * (2 ^ e * r))) := by gcongr; linarith
          _ = _ := by ring
      · have hij : i ≠ 0 ∧ j ≠ 0 := by
          have := hl.1
          simp [hh] at this
          exact this
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hij.1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hij.2
        obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
        simp only [ne_eq, not_true_eq_false, ite_false, Nat.succ_eq_add_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, not_false_eq_true, ite_true, sub_zero, pow_zero, mul_one]
        rw [show (c : ℝ) * a ^ (i + 1) * b ^ (j + 1) * z ^ g * w ^ (h + 1) * t ^ k * y ^ e =
          c * ((a * b * w) * (a ^ i * b ^ j * z ^ g * w ^ h * t ^ k) * y ^ e) by ring, abs_mul,
          abs_mul, abs_mul, abs_of_nonneg y₀]
        have f := abs_factor_le ha hb hz hw ht i j g h k
        calc _ ≤ |(c : ℝ)| * (4 * r * 1 * 2 ^ e) := by gcongr
          _ = _ := by ring
    · simp only [hd, ne_eq, not_false_eq_true, ite_true, false_and, ite_false, sub_zero, mul_one]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      rw [show (c : ℝ) * a ^ i * b ^ j * z ^ g * w ^ h * t ^ k * r ^ (d + 1) * y ^ e =
        c * ((a ^ i * b ^ j * z ^ g * w ^ h * t ^ k) * (r * r ^ d) * y ^ e) by ring, abs_mul,
        abs_mul, abs_mul, abs_of_nonneg y₀, abs_of_nonneg (mul_nonneg hr (pow_nonneg hr d))]
      have f := abs_factor_le ha hb hz hw ht i j g h k
      have f' : r * r ^ d ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁) hr
      calc _ ≤ |(c : ℝ)| * (1 * (r * 1) * 2 ^ e) := by gcongr
        _ = _ := by ring

/-! ### Near the degenerate point -/

/-- The bound of the change from `a = b = z = 1`, `w = 0`, per unit of the change of these. -/
def drop : List Term → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (c, i, j, g, h, _, d, e) :: l, α, β =>
    c.natAbs * (i + j + g + h) * α ^ d * β ^ e + drop l α β

theorem value_near_degenerate {a b z w t x y δ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hz : |z| ≤ 1)
    (hw : |w| ≤ 1) (ht : |t| ≤ 1) {α β : ℕ} (hx : 0 ≤ x) (hxα : x ≤ α) (hy : 0 ≤ y) (hyβ : y ≤ β)
    (ha' : |a - 1| ≤ δ) (hb' : |b - 1| ≤ δ) (hz' : |z - 1| ≤ δ) (hw' : |w - 0| ≤ δ)
    (l : List Term) :
    |value l a b z w t x y - value l 1 1 1 0 t x y| ≤ δ * drop l α β := by
  have hδ := (abs_nonneg _).trans ha'
  have o : |(1 : ℝ)| ≤ 1 := by simp
  have o' : |(0 : ℝ)| ≤ 1 := by simp
  induction l with
  | nil => simp [value, drop]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [value, value, drop, add_sub_add_comm]
    push_cast
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [Nat.cast_natAbs, Int.cast_abs]
    have p₁ := (abs_pow_sub_le ha o i).trans (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg i))
    have p₂ := (abs_pow_sub_le hb o j).trans (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg j))
    have p₃ := (abs_pow_sub_le hz o g).trans (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg g))
    have p₄ := (abs_pow_sub_le hw o' h).trans (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg h))
    have q₁ := abs_pow_le_one' ha i
    have q₂ := abs_pow_le_one' hb j
    have q₃ := abs_pow_le_one' hz g
    have q₅ := abs_pow_le_one' ht k
    rw [one_pow] at p₁ p₂ p₃
    have xy : 0 ≤ x ^ d * y ^ e := by positivity
    rw [show (c : ℝ) * a ^ i * b ^ j * z ^ g * w ^ h * t ^ k * x ^ d * y ^ e -
        c * 1 ^ i * 1 ^ j * 1 ^ g * 0 ^ h * t ^ k * x ^ d * y ^ e =
      c * (((a ^ i * b ^ j * z ^ g * (w ^ h - 0 ^ h) + a ^ i * b ^ j * (z ^ g - 1) * 0 ^ h) +
        (a ^ i * (b ^ j - 1) * 0 ^ h + (a ^ i - 1) * 0 ^ h)) * t ^ k * (x ^ d * y ^ e)) by
      simp only [one_pow]; ring, abs_mul, abs_mul, abs_mul _ (t ^ k), abs_of_nonneg xy]
    have q₄ := abs_pow_le_one' o' h
    have s₁ : |a ^ i * b ^ j * z ^ g * (w ^ h - 0 ^ h)| ≤ 1 * 1 * 1 * (h * δ) := by
      rw [abs_mul, abs_mul, abs_mul]; gcongr
    have s₂ : |a ^ i * b ^ j * (z ^ g - 1) * 0 ^ h| ≤ 1 * 1 * (g * δ) * 1 := by
      rw [abs_mul, abs_mul, abs_mul]; gcongr
    have s₃ : |a ^ i * (b ^ j - 1) * 0 ^ h| ≤ 1 * (j * δ) * 1 := by
      rw [abs_mul, abs_mul]; gcongr
    have s₄ : |(a ^ i - 1) * 0 ^ h| ≤ i * δ * 1 := by
      rw [abs_mul]; gcongr
    have s := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s₁ s₂))
      ((abs_add_le _ _).trans (add_le_add s₃ s₄)))
    calc _ ≤ |(c : ℝ)| * ((1 * 1 * 1 * (h * δ) + 1 * 1 * (g * δ) * 1 +
          (1 * (j * δ) * 1 + i * δ * 1)) * 1 * ((α : ℝ) ^ d * (β : ℝ) ^ e)) := by gcongr
      _ = _ := by ring

/-- The tables and their mirror images have the parity which the pairing needs. -/
theorem parity_numerTable (i : Fin 12) :
    parity (numerTable i) = true ∧ parity (mirror (numerTable i)) = true := by
  fin_cases i <;> decide +kernel

end QED.FourLoop.SetFourA.Num.Tail

end
