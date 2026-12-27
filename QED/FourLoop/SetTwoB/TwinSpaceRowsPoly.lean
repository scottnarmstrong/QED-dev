/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Integer polynomials in two variables as nested lists

A small computable calculus used to check identities of rational functions of two variables:
polynomials are nested coefficient lists, and a sum of products of such polynomials with
unspecified factors is a list of pairs, a label of the factor and its coefficient.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Rows

variable {F : Type*} [Field F]

/-- Integer polynomials in `t`, lowest coefficient first. -/
abbrev Poly₁ := List ℤ
/-- Polynomials in `s` whose coefficients are polynomials in `t`. -/
abbrev Poly₂ := List Poly₁

/-- The value of a polynomial in `t`. -/
def val₁ (t : F) : Poly₁ → F
  | [] => 0
  | a :: l => (a : F) + t * val₁ t l

/-- The value of a polynomial in `s, t`. -/
def val₂ (s t : F) : Poly₂ → F
  | [] => 0
  | a :: l => val₁ t a + s * val₂ s t l

/-- The sum of two polynomials in `t`. -/
def add₁ : Poly₁ → Poly₁ → Poly₁
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Int.add a b :: add₁ p q

/-- The sum of two polynomials in `s, t`. -/
def add₂ : Poly₂ → Poly₂ → Poly₂
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add₁ a b :: add₂ p q

/-- The product of two polynomials in `t`. -/
def mul₁ : Poly₁ → Poly₁ → Poly₁
  | [], _ => []
  | a :: p, q => add₁ (q.map (Int.mul a)) (0 :: mul₁ p q)

/-- The product of two polynomials in `s, t`. -/
def mul₂ : Poly₂ → Poly₂ → Poly₂
  | [], _ => []
  | a :: p, q => add₂ (q.map (mul₁ a)) ([] :: mul₂ p q)

theorem val₁_add (t : F) : ∀ p q, val₁ t (add₁ p q) = val₁ t p + val₁ t q
  | [], q => by simp [add₁, val₁]
  | a :: p, [] => by simp [add₁, val₁]
  | a :: p, b :: q => by
    have h : ((Int.add a b : ℤ) : F) = a + b := Int.cast_add a b
    simp only [add₁, val₁, val₁_add t p q, h]; ring

theorem val₂_add (s t : F) : ∀ p q, val₂ s t (add₂ p q) = val₂ s t p + val₂ s t q
  | [], q => by simp [add₂, val₂]
  | a :: p, [] => by simp [add₂, val₂]
  | a :: p, b :: q => by simp only [add₂, val₂, val₂_add s t p q, val₁_add]; ring

theorem val₁_scale (t : F) (a : ℤ) : ∀ q, val₁ t (q.map (Int.mul a)) = a * val₁ t q
  | [] => by simp [val₁]
  | b :: q => by
    have h : ((Int.mul a b : ℤ) : F) = a * b := Int.cast_mul a b
    simp only [List.map, val₁, val₁_scale t a q, h]; ring

theorem val₁_mul (t : F) : ∀ p q, val₁ t (mul₁ p q) = val₁ t p * val₁ t q
  | [], q => by simp [mul₁, val₁]
  | a :: p, q => by
    simp only [mul₁, val₁, val₁_add, val₁_scale, val₁_mul t p q]; push_cast; ring

theorem val₂_scale (s t : F) (a : Poly₁) : ∀ q, val₂ s t (q.map (mul₁ a)) = val₁ t a * val₂ s t q
  | [] => by simp [val₂]
  | b :: q => by simp only [List.map, val₂, val₂_scale s t a q, val₁_mul]; ring

theorem val₂_mul (s t : F) : ∀ p q, val₂ s t (mul₂ p q) = val₂ s t p * val₂ s t q
  | [], q => by simp [mul₂, val₂]
  | a :: p, q => by
    simp only [mul₂, val₂, val₂_add, val₂_scale, val₂_mul s t p q, val₁]; ring

/-- The monomial `c t^j`. -/
def mon₁ (c : ℤ) : ℕ → Poly₁
  | 0 => [c]
  | j + 1 => 0 :: mon₁ c j

/-- The monomial `c s^i t^j`. -/
def mon₂ (c : ℤ) (j : ℕ) : ℕ → Poly₂
  | 0 => [mon₁ c j]
  | i + 1 => [] :: mon₂ c j i

theorem val₁_mon (t : F) (c : ℤ) : ∀ j, val₁ t (mon₁ c j) = c * t ^ j
  | 0 => by simp [mon₁, val₁]
  | j + 1 => by simp only [mon₁, val₁, val₁_mon t c j]; push_cast; ring

theorem val₂_mon (s t : F) (c : ℤ) (j : ℕ) : ∀ i, val₂ s t (mon₂ c j i) = c * s ^ i * t ^ j
  | 0 => by simp [mon₂, val₂, val₁_mon]
  | i + 1 => by simp only [mon₂, val₂, val₂_mon s t c j i, val₁]; ring

/-- The polynomial with the listed monomials, multiplied by an integer. -/
def ofTop (n : ℤ) : List (ℤ × ℕ × ℕ) → Poly₂
  | [] => []
  | r :: l => add₂ (mon₂ (n * r.1) r.2.2 r.2.1) (ofTop n l)

theorem val₂_ofTop (s t : F) (n : ℤ) : ∀ l, val₂ s t (ofTop n l) =
    n * (l.map fun r => (r.1 : F) * s ^ r.2.1 * t ^ r.2.2).sum
  | [] => by simp [ofTop, val₂]
  | r :: l => by
    simp only [ofTop, val₂_add, val₂_mon, val₂_ofTop s t n l, List.map, List.sum_cons]
    push_cast; ring

/-! ### Common denominators -/

/-- Repeated multiplication by one polynomial. -/
def powMul (f : Poly₂) : ℕ → Poly₂ → Poly₂
  | 0, p => p
  | n + 1, p => mul₂ f (powMul f n p)

theorem val₂_powMul (s t : F) (f p : Poly₂) :
    ∀ n, val₂ s t (powMul f n p) = val₂ s t f ^ n * val₂ s t p
  | 0 => by simp [powMul]
  | n + 1 => by simp only [powMul, val₂_mul, val₂_powMul s t f p n]; ring

/-- Multiplication by powers of `s, t, s+4, t+4, s+t+4, s-t, s+2`. -/
def powers (e : Fin 7 → ℕ) (p : Poly₂) : Poly₂ :=
  powMul [[], [1]] (e 0) <| powMul [[0, 1]] (e 1) <| powMul [[4], [1]] (e 2) <|
    powMul [[4, 1]] (e 3) <| powMul [[4, 1], [1]] (e 4) <| powMul [[0, -1], [1]] (e 5) <|
      powMul [[2], [1]] (e 6) p

/-- The product of the seven factors. -/
def base (s t : F) (e : Fin 7 → ℕ) : F :=
  s ^ e 0 * t ^ e 1 * (s + 4) ^ e 2 * (t + 4) ^ e 3 * (s + t + 4) ^ e 4 * (s - t) ^ e 5 *
    (s + 2) ^ e 6

theorem val₂_powers (s t : F) (e : Fin 7 → ℕ) (p : Poly₂) :
    val₂ s t (powers e p) = base s t e * val₂ s t p := by
  have h0 : val₂ s t [[], [1]] = s := by simp [val₂, val₁]
  have h1 : val₂ s t [[0, 1]] = t := by simp [val₂, val₁]
  have h2 : val₂ s t [[4], [1]] = s + 4 := by simp [val₂, val₁]; ring
  have h3 : val₂ s t [[4, 1]] = t + 4 := by simp [val₂, val₁]; ring
  have h4 : val₂ s t [[4, 1], [1]] = s + t + 4 := by simp [val₂, val₁]; ring
  have h5 : val₂ s t [[0, -1], [1]] = s - t := by simp [val₂, val₁]; ring
  have h6 : val₂ s t [[2], [1]] = s + 2 := by simp [val₂, val₁]; ring
  simp only [powers, val₂_powMul, h0, h1, h2, h3, h4, h5, h6, base]; ring

/-- None of the seven factors vanishes. -/
structure Regular (s t : F) : Prop where
  h0 : s ≠ 0
  h1 : t ≠ 0
  h2 : s + 4 ≠ 0
  h3 : t + 4 ≠ 0
  h4 : s + t + 4 ≠ 0
  h5 : s - t ≠ 0
  h6 : s + 2 ≠ 0

theorem base_ne {s t : F} (h : Regular s t) (e : Fin 7 → ℕ) : base s t e ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [base]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ h2)) (pow_ne_zero _ h3))
    (pow_ne_zero _ h4)) (pow_ne_zero _ h5)) (pow_ne_zero _ h6)

/-- The denominator of `q` divides `n` times the powers `m`. -/
def fits (n : ℕ) (m : Fin 7 → ℕ) (q : Ratio) : Bool :=
  Nat.beq (n % q.den) 0 && Nat.ble 1 q.den && Nat.ble (q.pows 0) (m 0) &&
    Nat.ble (q.pows 1) (m 1) && Nat.ble (q.pows 2) (m 2) && Nat.ble (q.pows 3) (m 3) &&
    Nat.ble (q.pows 4) (m 4) && Nat.ble (q.pows 5) (m 5) && Nat.ble (q.pows 6) (m 6)

/-- The numerator of `q` over the common denominator. -/
def clear (n : ℕ) (m : Fin 7 → ℕ) (q : Ratio) : Poly₂ :=
  powers (fun i => m i - q.pows i) (ofTop ((n / q.den : ℕ) : ℤ) q.top)

theorem val₂_clear [CharZero F] {s t : F} (h : Regular s t) {n : ℕ} {m : Fin 7 → ℕ} {q : Ratio}
    (hq : fits n m q = true) : val₂ s t (clear n m q) = n * base s t m * q.eval s t := by
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hd⟩, p0⟩, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := hq
  have hd' : (q.den : F) ≠ 0 := by exact_mod_cast (show q.den ≠ 0 by omega)
  have hb := base_ne h q.pows
  have hm : base s t m = base s t (fun i => m i - q.pows i) * base s t q.pows := by
    simp only [base]
    rw [← Nat.sub_add_cancel p0, ← Nat.sub_add_cancel p1, ← Nat.sub_add_cancel p2,
      ← Nat.sub_add_cancel p3, ← Nat.sub_add_cancel p4, ← Nat.sub_add_cancel p5,
      ← Nat.sub_add_cancel p6]
    simp only [pow_add, Nat.add_sub_cancel]; ring
  have hN : (n : F) = ((n / q.den : ℕ) : F) * q.den := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hn))).symm
  have he : q.eval s t = (q.top.map fun r => (r.1 : F) * s ^ r.2.1 * t ^ r.2.2).sum /
      ((q.den : F) * base s t q.pows) := by
    simp only [Ratio.eval, base]
  rw [clear, val₂_powers, val₂_ofTop, he, hm, hN]
  generalize (q.top.map fun r => (r.1 : F) * s ^ r.2.1 * t ^ r.2.2).sum = T
  generalize base s t q.pows = b at *
  rw [Int.cast_natCast]
  field_simp

/-! ### Sums over labelled factors -/

section
variable {κ : Type*} [DecidableEq κ]

/-- The value of a list of labelled coefficients. -/
def total (s t : F) (v : κ → F) : List (κ × Poly₂) → F
  | [] => 0
  | r :: l => val₂ s t r.2 * v r.1 + total s t v l

/-- Add one labelled coefficient. -/
def insert₁ (k : κ) (p : Poly₂) : List (κ × Poly₂) → List (κ × Poly₂)
  | [] => [(k, p)]
  | r :: l => if k = r.1 then (r.1, add₂ p r.2) :: l else r :: insert₁ k p l

/-- Add a list, each coefficient multiplied by one polynomial. -/
def merge (q : Poly₂) : List (κ × Poly₂) → List (κ × Poly₂) → List (κ × Poly₂)
  | [], a => a
  | r :: l, a => insert₁ r.1 (mul₂ r.2 q) (merge q l a)

/-- All coefficients vanish. -/
noncomputable def vanish (l : List (κ × Poly₂)) : Bool :=
  l.all fun r => r.2.all fun p => p.all fun a => Int.beq' a 0

omit [DecidableEq κ] in
theorem total_append (s t : F) (v : κ → F) : ∀ l a,
    total s t v (l ++ a) = total s t v l + total s t v a
  | [], a => by simp [total]
  | r :: l, a => by simp only [List.cons_append, total, total_append s t v l a]; ring

theorem total_insert (s t : F) (v : κ → F) (k : κ) (p : Poly₂) : ∀ l,
    total s t v (insert₁ k p l) = val₂ s t p * v k + total s t v l
  | [] => by simp [insert₁, total]
  | r :: l => by
    by_cases h : k = r.1
    · rw [insert₁, ite_eq_left h]
      simp only [total, val₂_add, h]; ring
    · rw [insert₁, ite_eq_right h]
      simp only [total, total_insert s t v k p l]; ring

theorem total_merge (s t : F) (v : κ → F) (q : Poly₂) (a : List (κ × Poly₂)) : ∀ l,
    total s t v (merge q l a) = val₂ s t q * total s t v l + total s t v a
  | [] => by simp [merge, total]
  | r :: l => by
    simp only [merge, total, total_insert, val₂_mul, total_merge s t v q a l]; ring

omit [DecidableEq κ] in
theorem total_vanish (s t : F) (v : κ → F) {l : List (κ × Poly₂)} (h : vanish l = true) :
    total s t v l = 0 := by
  have h1 : ∀ p : Poly₁, (p.all fun a => Int.beq' a 0) = true → val₁ t p = 0 := by
    intro p hp
    induction p with
    | nil => rfl
    | cons a p ih =>
      simp only [List.all_cons, Bool.and_eq_true, Int.beq'_eq] at hp
      simp [val₁, hp.1, ih hp.2]
  have h2 : ∀ p : Poly₂, (p.all fun p => p.all fun a => Int.beq' a 0) = true →
      val₂ s t p = 0 := by
    intro p hp
    induction p with
    | nil => rfl
    | cons a p ih =>
      rw [List.all_cons, Bool.and_eq_true] at hp
      simp [val₂, h1 a hp.1, ih hp.2]
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [vanish, List.all_cons, Bool.and_eq_true] at h
    simp [total, h2 r.2 h.1, ih h.2]

end
end QED.ChainPilot.Twin.Space.Rows
end
