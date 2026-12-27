/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsPoly
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combinations of sixteen functions with rational coefficients

The coefficients are rational functions of two variables `x, y`. A coefficient is a product of
integer polynomials divided by an integer and by powers of eleven fixed polynomials. A combination
of sixteen functions is a list of pairs, the number of the function and its coefficient. There is a
computable test that all sixteen coefficients of a combination vanish.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Tele

open Rows

/-- A fraction: an integer polynomial over an integer and powers of the listed factors. -/
structure Frac where
  /-- The numerator, a product of polynomials in `x` whose coefficients are polynomials in `y`. -/
  top : List Poly₂
  /-- The integer denominator. -/
  den : ℕ
  /-- The powers of the factors in the denominator. -/
  pows : List ℕ

/-- The factors `x, 1-x, 1+x, 1+x², 1-x+x², 1+14x+x², y, y+4, xy-(1-x)², xy+(1+x)²` and the
quadratic form of the two momenta multiplied by `x²`. -/
def factors : List Poly₂ := [[[], [1]], [[1], [-1]], [[1], [1]], [[1], [], [1]], [[1], [-1], [1]],
  [[1], [14], [1]], [[0, 1]], [[4, 1]], [[-1], [2, 1], [-1]], [[1], [2, 1], [1]],
  [[1], [4, -2], [6, 12, 1], [4, -2], [1]]]

variable {x y : ℝ}

/-- The product of inverse powers. -/
noncomputable def low (x y : ℝ) : List Poly₂ → List ℕ → ℝ
  | f :: fs, e :: es => (val₂ x y f ^ e)⁻¹ * low x y fs es
  | _, _ => 1

/-- The product of the values of polynomials. -/
noncomputable def prodVal (x y : ℝ) : List Poly₂ → ℝ
  | [] => 1
  | p :: l => val₂ x y p * prodVal x y l

/-- The value of a fraction. -/
noncomputable def Frac.val (f : Frac) (x y : ℝ) : ℝ :=
  prodVal x y f.top * (f.den : ℝ)⁻¹ * low x y factors f.pows

/-- No factor vanishes at `x, y`. -/
def Good (x y : ℝ) : Prop := ∀ f ∈ factors, val₂ x y f ≠ 0

/-- The sum of two lists of powers. -/
def plus : List ℕ → List ℕ → List ℕ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Nat.add a b :: plus p q

/-- The maximum of two lists of powers. -/
def upper : List ℕ → List ℕ → List ℕ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (bif Nat.ble a b then b else a) :: upper p q

/-- The comparison of two lists of powers. -/
def below : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => Nat.ble a b && below p q

/-- The numerator after passing from the powers `es` to the powers `Es`. -/
def raise : List Poly₂ → List ℕ → List ℕ → Poly₂ → Poly₂
  | f :: fs, e :: es, E :: Es, p => powMul f (Nat.sub E e) (raise fs es Es p)
  | f :: fs, [], E :: Es, p => powMul f E (raise fs [] Es p)
  | _, _, _, p => p

theorem low_plus : ∀ fs p q, low x y fs (plus p q) = low x y fs p * low x y fs q
  | [], p, q => by simp [low]
  | f :: fs, [], q => by simp [low, plus]
  | f :: fs, a :: p, [] => by simp [low, plus]
  | f :: fs, a :: p, b :: q => by
    have h : Nat.add a b = a + b := rfl
    simp only [low, plus, low_plus fs p q, h, pow_add, mul_inv]; ring

theorem low_raise : ∀ fs es Es p, (∀ f ∈ fs, val₂ x y f ≠ 0) → below es Es = true →
    val₂ x y (raise fs es Es p) * low x y fs Es = val₂ x y p * low x y fs es
  | [], es, Es, p, _, _ => by simp [raise, low]
  | f :: fs, [], [], p, _, _ => by simp [raise, low]
  | f :: fs, [], E :: Es, p, h, _ => by
    have hf : val₂ x y f ^ E ≠ 0 := pow_ne_zero _ (h f (by simp))
    have ih := low_raise fs [] Es p (fun g hg => h g (by simp [hg])) rfl
    have e : low x y fs [] = 1 := by cases fs <;> rfl
    simp only [raise, low, val₂_powMul]
    rw [e] at ih
    rw [← ih]
    field_simp
  | f :: fs, e :: es, [], p, _, hb => by simp [below] at hb
  | f :: fs, e :: es, E :: Es, p, h, hb => by
    simp only [below, Bool.and_eq_true, Nat.ble_eq] at hb
    have hf := h f (by simp)
    have ih := low_raise fs es Es p (fun g hg => h g (by simp [hg])) hb.2
    have e₁ : val₂ x y f ^ E = val₂ x y f ^ (Nat.sub E e) * val₂ x y f ^ e := by
      rw [← pow_add, show Nat.sub E e = E - e from rfl, Nat.sub_add_cancel hb.1]
    simp only [raise, low, val₂_powMul]
    have h₁ : val₂ x y f ^ (Nat.sub E e) ≠ 0 := pow_ne_zero _ hf
    have h₂ : val₂ x y f ^ e ≠ 0 := pow_ne_zero _ hf
    rw [e₁]
    calc _ = (val₂ x y (raise fs es Es p) * low x y fs Es) * (val₂ x y f ^ e)⁻¹ := by field_simp
      _ = _ := by rw [ih]; ring

/-! ### Products and sums -/

/-- The product of two fractions. -/
def Frac.mul (f g : Frac) : Frac := ⟨f.top ++ g.top, Nat.mul f.den g.den, plus f.pows g.pows⟩

/-- The negative of a fraction. -/
def Frac.neg (f : Frac) : Frac := ⟨[[-1]] :: f.top, f.den, f.pows⟩

theorem prodVal_append : ∀ l q, prodVal x y (l ++ q) = prodVal x y l * prodVal x y q
  | [], q => by simp [prodVal]
  | p :: l, q => by simp only [List.cons_append, prodVal, prodVal_append l q]; ring

theorem Frac.val_mul (f g : Frac) : (f.mul g).val x y = f.val x y * g.val x y := by
  have h : ((Nat.mul f.den g.den : ℕ) : ℝ) = f.den * g.den := Nat.cast_mul _ _
  simp only [Frac.val, Frac.mul, prodVal_append, low_plus, h, mul_inv]; ring

theorem Frac.val_neg (f : Frac) : f.neg.val x y = -f.val x y := by
  simp only [Frac.val, Frac.neg, prodVal, val₂, val₁]; push_cast; ring

/-- The sum of the values. -/
noncomputable def sumVal (x y : ℝ) : List Frac → ℝ
  | [] => 0
  | f :: l => f.val x y + sumVal x y l

/-- The product of a list of polynomials. -/
def flat : List Poly₂ → Poly₂
  | [] => [[1]]
  | p :: l => mul₂ p (flat l)

theorem val₂_flat : ∀ l, val₂ x y (flat l) = prodVal x y l
  | [] => by simp [flat, val₂, val₁, prodVal]
  | p :: l => by rw [flat, val₂_mul, val₂_flat l, prodVal]

/-- The sum of the numerators over the integer `D` and the powers `E`. -/
def common (D : ℕ) (E : List ℕ) : List Frac → Poly₂
  | [] => []
  | f :: l => add₂ (mul₂ [[Int.ofNat (Nat.div D f.den)]] (raise factors f.pows E (flat f.top)))
      (common D E l)

/-- The denominators divide `D` and the powers are at most `E`. -/
def fits (D : ℕ) (E : List ℕ) (l : List Frac) : Bool :=
  l.all fun f => Nat.beq (Nat.mul f.den (Nat.div D f.den)) D && below f.pows E

theorem common_val (hg : Good x y) {D : ℕ} (hD : D ≠ 0) {E : List ℕ} : ∀ l, fits D E l = true →
    val₂ x y (common D E l) * (D : ℝ)⁻¹ * low x y factors E = sumVal x y l
  | [], _ => by simp [common, sumVal, val₂]
  | f :: l, h => by
    simp only [fits, List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
    have ih := common_val hg hD l h.2
    have e : (f.den : ℝ) * ((Nat.div D f.den : ℕ) : ℝ) = D := by exact_mod_cast h.1.1
    have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have h₁ : (f.den : ℝ) ≠ 0 := fun h => hD' (by rw [← e, h, zero_mul])
    have h₂ : ((Nat.div D f.den : ℕ) : ℝ) ≠ 0 := fun h => hD' (by rw [← e, h, mul_zero])
    have r := low_raise factors f.pows E (flat f.top) hg h.1.2
    have c : val₂ x y [[Int.ofNat (Nat.div D f.den)]] = ((Nat.div D f.den : ℕ) : ℝ) := by
      simp [val₁, val₂]
    rw [val₂_flat] at r
    simp only [common, sumVal, ← ih, val₂_add, val₂_mul, c, Frac.val]
    rw [mul_right_comm (prodVal x y f.top), ← r, ← e]
    field_simp

/-! ### A test at one integer point

A polynomial with integer coefficients vanishes if its value at one point vanishes and the
coordinates of the point are larger than suitable sizes of the polynomial. -/

/-- The value of a polynomial in `y` at an integer. -/
def at₁ (Y : ℤ) : Poly₁ → ℤ
  | [] => 0
  | a :: l => Int.add a (Int.mul Y (at₁ Y l))

/-- The value of a polynomial at an integer point. -/
def at₂ (X Y : ℤ) : Poly₂ → ℤ
  | [] => 0
  | a :: l => Int.add (at₁ Y a) (Int.mul X (at₂ X Y l))

/-- The sum of the absolute values of the terms of a polynomial in `y`. -/
def size₁ (Y : ℤ) : Poly₁ → ℤ
  | [] => 0
  | a :: l => Int.add (Int.ofNat a.natAbs) (Int.mul Y (size₁ Y l))

/-- The sum of the absolute values of the terms of a polynomial, with `x = 1`. -/
def size₂ (Y : ℤ) : Poly₂ → ℤ
  | [] => 0
  | a :: l => Int.add (size₁ Y a) (size₂ Y l)

section point
variable {X Y : ℤ}

theorem at₁_cast : ∀ p, ((at₁ Y p : ℤ) : ℚ) = val₁ (Y : ℚ) p
  | [] => by simp [at₁, val₁]
  | a :: l => by
    have h : at₁ Y (a :: l) = a + Y * at₁ Y l := rfl
    rw [h]; push_cast; rw [at₁_cast l]; rfl

theorem at₂_cast : ∀ p, ((at₂ X Y p : ℤ) : ℚ) = val₂ (X : ℚ) (Y : ℚ) p
  | [] => by simp [at₂, val₂]
  | a :: l => by
    have h : at₂ X Y (a :: l) = at₁ Y a + X * at₂ X Y l := rfl
    rw [h]; push_cast; rw [at₁_cast a, at₂_cast l]; rfl

theorem at₂_add (p q : Poly₂) : at₂ X Y (add₂ p q) = at₂ X Y p + at₂ X Y q := by
  have h : ((at₂ X Y (add₂ p q) : ℤ) : ℚ) = ((at₂ X Y p + at₂ X Y q : ℤ) : ℚ) := by
    push_cast; simp only [at₂_cast, val₂_add]
  exact_mod_cast h

theorem at₂_mul (p q : Poly₂) : at₂ X Y (mul₂ p q) = at₂ X Y p * at₂ X Y q := by
  have h : ((at₂ X Y (mul₂ p q) : ℤ) : ℚ) = ((at₂ X Y p * at₂ X Y q : ℤ) : ℚ) := by
    push_cast; simp only [at₂_cast, val₂_mul]
  exact_mod_cast h

theorem size₁_cons (a : ℤ) (l : Poly₁) : size₁ Y (a :: l) = |a| + Y * size₁ Y l := by
  rw [Int.abs_eq_natAbs]; rfl

theorem size₂_cons (a : Poly₁) (l : Poly₂) : size₂ Y (a :: l) = size₁ Y a + size₂ Y l := rfl

theorem size₁_nonneg (hY : 0 ≤ Y) : ∀ p, 0 ≤ size₁ Y p
  | [] => le_rfl
  | a :: l => by have := size₁_nonneg hY l; rw [size₁_cons]; positivity

theorem size₂_nonneg (hY : 0 ≤ Y) : ∀ p, 0 ≤ size₂ Y p
  | [] => le_rfl
  | a :: l => add_nonneg (size₁_nonneg hY a) (size₂_nonneg hY l)

theorem size₁_add (hY : 0 ≤ Y) : ∀ p q, size₁ Y (add₁ p q) ≤ size₁ Y p + size₁ Y q
  | [], q => by simp [add₁, size₁]
  | a :: p, [] => by simp [add₁, size₁]
  | a :: p, b :: q => by
    have h := mul_le_mul_of_nonneg_left (size₁_add hY p q) hY
    have h' := abs_add_le a b
    have e : Int.add a b = a + b := rfl
    simp only [add₁, size₁_cons, e]; linarith

theorem size₂_add (hY : 0 ≤ Y) : ∀ p q, size₂ Y (add₂ p q) ≤ size₂ Y p + size₂ Y q
  | [], q => by simp [add₂, size₂]
  | a :: p, [] => by simp [add₂, size₂]
  | a :: p, b :: q => by
    have h := size₂_add hY p q
    have h' := size₁_add hY a b
    simp only [add₂, size₂_cons]; linarith

theorem size₁_scale (a : ℤ) : ∀ q, size₁ Y (q.map (Int.mul a)) = |a| * size₁ Y q
  | [] => by simp [size₁]
  | b :: q => by
    have e : Int.mul a b = a * b := rfl
    simp only [List.map, size₁_cons, size₁_scale a q, e, abs_mul]; ring

theorem size₁_mul (hY : 0 ≤ Y) : ∀ p q, size₁ Y (mul₁ p q) ≤ size₁ Y p * size₁ Y q
  | [], q => by simp [mul₁, size₁]
  | a :: p, q => by
    have h := mul_le_mul_of_nonneg_left (size₁_mul hY p q) hY
    have h' := size₁_add hY (q.map (Int.mul a)) (0 :: mul₁ p q)
    rw [size₁_scale, size₁_cons, abs_zero, zero_add] at h'
    simp only [mul₁, size₁_cons]
    calc _ ≤ _ := h'
      _ ≤ |a| * size₁ Y q + Y * (size₁ Y p * size₁ Y q) := by linarith
      _ = _ := by ring

theorem size₂_scale (hY : 0 ≤ Y) (a : Poly₁) :
    ∀ q, size₂ Y (q.map (mul₁ a)) ≤ size₁ Y a * size₂ Y q
  | [] => by simp [size₂]
  | b :: q => by
    have h := size₂_scale hY a q
    have h' := size₁_mul hY a b
    simp only [List.map, size₂_cons, mul_add]; linarith

theorem size₂_mul (hY : 0 ≤ Y) : ∀ p q, size₂ Y (mul₂ p q) ≤ size₂ Y p * size₂ Y q
  | [], q => by simp [mul₂, size₂]
  | a :: p, q => by
    have h := size₂_mul hY p q
    have h' := size₂_add hY (q.map (mul₁ a)) ([] :: mul₂ p q)
    have h'' := size₂_scale hY a q
    have e : size₁ Y [] = 0 := rfl
    rw [size₂_cons, e, zero_add] at h'
    simp only [mul₂, size₂_cons, add_mul]; linarith

theorem at₁_le (hY : 0 ≤ Y) : ∀ p, |at₁ Y p| ≤ size₁ Y p
  | [] => by simp [at₁, size₁]
  | a :: l => by
    have h : at₁ Y (a :: l) = a + Y * at₁ Y l := rfl
    rw [h, size₁_cons]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hY]
    have := mul_le_mul_of_nonneg_left (at₁_le hY l) hY
    linarith

theorem digit {B a v : ℤ} (h : a + B * v = 0) (ha : |a| < B) : a = 0 ∧ v = 0 := by
  have h₁ : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-v, by linarith⟩ ha
  have hB : B ≠ 0 := ((abs_nonneg a).trans_lt ha).ne'
  rw [h₁, zero_add] at h
  exact ⟨h₁, (mul_eq_zero.mp h).resolve_left hB⟩

theorem val₁_of_point (hY : 0 ≤ Y) : ∀ p, at₁ Y p = 0 → size₁ 1 p < Y → val₁ y p = 0
  | [], _, _ => rfl
  | a :: l, h, hs => by
    have e : at₁ Y (a :: l) = a + Y * at₁ Y l := rfl
    rw [e] at h
    rw [size₁_cons, one_mul] at hs
    have := size₁_nonneg zero_le_one l
    have := abs_nonneg a
    obtain ⟨h₁, h₂⟩ := digit h (by linarith)
    rw [val₁, h₁, val₁_of_point hY l h₂ (by linarith)]; simp

theorem val₂_of_point (hY : 0 ≤ Y) : ∀ p, at₂ X Y p = 0 → size₂ 1 p < Y → size₂ Y p < X →
    val₂ x y p = 0
  | [], _, _, _ => rfl
  | a :: l, h, hs, ht => by
    have e : at₂ X Y (a :: l) = at₁ Y a + X * at₂ X Y l := rfl
    rw [e] at h
    rw [size₂_cons] at hs ht
    have n₁ := size₂_nonneg zero_le_one l
    have n₂ := size₂_nonneg hY l
    have n₃ := size₁_nonneg zero_le_one a
    have n₄ := size₁_nonneg hY a
    obtain ⟨h₁, h₂⟩ := digit h (by have := at₁_le hY a; linarith)
    rw [val₂, val₁_of_point hY a h₁ (by linarith), val₂_of_point hY l h₂ (by linarith)
      (by linarith)]; simp

end point

/-- The product of the values of an integer function of polynomials. -/
def prodOf (g : Poly₂ → ℤ) : List Poly₂ → ℤ
  | [] => 1
  | p :: l => Int.mul (g p) (prodOf g l)

/-- A power as a repeated product. -/
def times (a : ℤ) : ℕ → ℤ → ℤ
  | 0, b => b
  | n + 1, b => Int.mul a (times a n b)

/-- The factors which `raise` adds. -/
def raiseOf (g : Poly₂ → ℤ) : List Poly₂ → List ℕ → List ℕ → ℤ → ℤ
  | f :: fs, e :: es, E :: Es, p => times (g f) (Nat.sub E e) (raiseOf g fs es Es p)
  | f :: fs, [], E :: Es, p => times (g f) E (raiseOf g fs [] Es p)
  | _, _, _, p => p

/-- The function `g` of the sum of the numerators, computed from the factors. -/
def commonOf (g : Poly₂ → ℤ) (D : ℕ) (E : List ℕ) : List Frac → ℤ
  | [] => 0
  | f :: l => Int.add (Int.mul (Int.ofNat (Nat.div D f.den))
      (raiseOf g factors f.pows E (prodOf g f.top))) (commonOf g D E l)

/-- A function which respects sums and products up to an inequality. -/
structure Tame (g : Poly₂ → ℤ) : Prop where
  nonneg : ∀ p, 0 ≤ g p
  zero : g [] ≤ 0
  num : ∀ n : ℕ, g [[Int.ofNat n]] ≤ n
  add : ∀ p q, g (add₂ p q) ≤ g p + g q
  mul : ∀ p q, g (mul₂ p q) ≤ g p * g q

theorem tame_size {Y : ℤ} (hY : 0 ≤ Y) : Tame (size₂ Y) where
  nonneg := size₂_nonneg hY
  zero := le_rfl
  num n := by simp [size₂, size₁]
  add := size₂_add hY
  mul := size₂_mul hY

section tame
variable {g : Poly₂ → ℤ}

theorem Tame.pow (h : Tame g) (f : Poly₂) {p : Poly₂} {b : ℤ} (hb : g p ≤ b) :
    ∀ n, g (powMul f n p) ≤ times (g f) n b
  | 0 => hb
  | n + 1 => (h.mul _ _).trans (mul_le_mul_of_nonneg_left (h.pow f hb n) (h.nonneg f))

theorem Tame.raise (h : Tame g) {p : Poly₂} {b : ℤ} (hb : g p ≤ b) :
    ∀ fs es Es, g (raise fs es Es p) ≤ raiseOf g fs es Es b
  | [], es, Es => by simpa [Tele.raise, raiseOf] using hb
  | f :: fs, [], [] => by simpa [Tele.raise, raiseOf] using hb
  | f :: fs, [], E :: Es => h.pow f (h.raise hb fs [] Es) E
  | f :: fs, e :: es, [] => by simpa [Tele.raise, raiseOf] using hb
  | f :: fs, e :: es, E :: Es => h.pow f (h.raise hb fs es Es) _

theorem Tame.flat (h : Tame g) : ∀ l, g (flat l) ≤ prodOf g l
  | [] => h.num 1
  | p :: l => (h.mul _ _).trans (mul_le_mul_of_nonneg_left (h.flat l) (h.nonneg p))

theorem Tame.common (h : Tame g) (D : ℕ) (E : List ℕ) :
    ∀ l, g (common D E l) ≤ commonOf g D E l
  | [] => h.zero
  | f :: l => (h.add _ _).trans (add_le_add ((h.mul _ _).trans (mul_le_mul (h.num _)
      (h.raise (h.flat f.top) _ _ _) (h.nonneg _) (Int.natCast_nonneg _))) (h.common D E l))

end tame

section exact
variable {X Y : ℤ}

theorem at_pow (f p : Poly₂) : ∀ n, at₂ X Y (powMul f n p) = times (at₂ X Y f) n (at₂ X Y p)
  | 0 => rfl
  | n + 1 => by
    have e : times (at₂ X Y f) (n + 1) (at₂ X Y p) =
      at₂ X Y f * times (at₂ X Y f) n (at₂ X Y p) := rfl
    rw [e, ← at_pow f p n, ← at₂_mul]; rfl

theorem at_raise (p : Poly₂) : ∀ fs es Es,
    at₂ X Y (raise fs es Es p) = raiseOf (at₂ X Y) fs es Es (at₂ X Y p)
  | [], es, Es => by simp [raise, raiseOf]
  | f :: fs, [], [] => by simp [raise, raiseOf]
  | f :: fs, [], E :: Es => by simp only [raise, raiseOf, at_pow, at_raise p fs [] Es]
  | f :: fs, e :: es, [] => by simp [raise, raiseOf]
  | f :: fs, e :: es, E :: Es => by simp only [raise, raiseOf, at_pow, at_raise p fs es Es]

theorem at_num (n : ℕ) : at₂ X Y [[Int.ofNat n]] = Int.ofNat n := by
  have e : at₂ X Y [[Int.ofNat n]] = (Int.ofNat n + Y * 0) + X * 0 := rfl
  rw [e]; simp

theorem at_flat : ∀ l, at₂ X Y (flat l) = prodOf (at₂ X Y) l
  | [] => at_num 1
  | p :: l => by rw [flat, at₂_mul, at_flat l]; rfl

theorem at_common (D : ℕ) (E : List ℕ) :
    ∀ l, at₂ X Y (common D E l) = commonOf (at₂ X Y) D E l
  | [] => rfl
  | f :: l => by rw [common, at₂_add, at₂_mul, at_common D E l, at_raise, at_flat, at_num]; rfl

end exact

/-- The second coordinate of the point. -/
def pointY : ℤ := Int.ofNat (Nat.pow 2 160)

/-- The first coordinate of the point. -/
def pointX : ℤ := Int.ofNat (Nat.pow 2 4000)

/-- The test that a sum of fractions vanishes. -/
def vanish (l : List Frac) : Bool :=
  let D := l.foldr (fun f n => Nat.lcm f.den n) 1
  let E := l.foldr (fun f n => upper f.pows n) []
  Nat.blt 0 D && fits D E l && (decide (commonOf (at₂ pointX pointY) D E l = 0) &&
    (decide (commonOf (size₂ 1) D E l < pointY) && decide (commonOf (size₂ pointY) D E l < pointX)))

theorem sumVal_vanish (hg : Good x y) {l : List Frac} (h : vanish l = true) :
    sumVal x y l = 0 := by
  simp only [vanish, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hD, hf⟩, h₀, h₁, h₂⟩ := h
  have hY : 0 ≤ pointY := Int.natCast_nonneg _
  rw [← common_val hg hD.ne' l hf, val₂_of_point hY _ ((at_common _ _ l).trans h₀)
    (((tame_size zero_le_one).common _ _ l).trans_lt h₁)
    (((tame_size hY).common _ _ l).trans_lt h₂),
    zero_mul, zero_mul]

/-! ### Combinations of sixteen functions -/

/-- A combination of sixteen functions. -/
abbrev Comb := List (Fin 16 × Frac)

/-- The value of a combination of the functions `v`. -/
noncomputable def Comb.val (x y : ℝ) (v : Fin 16 → ℝ) : Comb → ℝ
  | [] => 0
  | r :: l => r.2.val x y * v r.1 + Comb.val x y v l

/-- The multiple of a combination. -/
def Comb.times (f : Frac) (l : Comb) : Comb := l.map fun r => (r.1, f.mul r.2)

variable {v : Fin 16 → ℝ}

theorem Comb.val_append : ∀ l q : Comb,
    Comb.val x y v (l ++ q) = Comb.val x y v l + Comb.val x y v q
  | [], q => by simp [Comb.val]
  | r :: l, q => by simp only [List.cons_append, Comb.val, Comb.val_append l q]; ring

theorem Comb.val_times (f : Frac) : ∀ l : Comb,
    Comb.val x y v (Comb.times f l) = f.val x y * Comb.val x y v l
  | [] => by simp [Comb.val, Comb.times]
  | r :: l => by
    have ih := Comb.val_times f l
    have e : Comb.times f (r :: l) = (r.1, f.mul r.2) :: Comb.times f l := rfl
    rw [e]
    simp only [Comb.val, ih, Frac.val_mul]; ring

/-- The coefficients of the function with number `i`. -/
def pick (i : Fin 16) : Comb → List Frac
  | [] => []
  | r :: l => bif Nat.beq r.1.val i.val then r.2 :: pick i l else pick i l

theorem Comb.val_eq : ∀ l : Comb, Comb.val x y v l = ∑ i, sumVal x y (pick i l) * v i
  | [] => by simp [Comb.val, pick, sumVal]
  | r :: l => by
    have h (i : Fin 16) : sumVal x y (pick i (r :: l)) * v i =
        (if r.1 = i then r.2.val x y * v i else 0) + sumVal x y (pick i l) * v i := by
      by_cases e : r.1 = i
      · have : Nat.beq r.1.val i.val = true := by simp [e]
        simp only [pick, this, Bool.cond_true, sumVal, ite_eq_left e]; ring
      · have : Nat.beq r.1.val i.val = false := by
          refine Bool.eq_false_iff.mpr fun h => e (Fin.ext ?_)
          simpa using h
        simp only [pick, this, Bool.cond_false, ite_eq_right e, zero_add]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Comb.val,
      Comb.val_eq l]

/-- The test that a combination vanishes. -/
def Comb.zero (l : Comb) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].all fun i => vanish (pick i l)

/-- **The test is sound**: a combination which passes is zero for all values of the functions. -/
theorem Comb.val_zero (hg : Good x y) {l : Comb} (h : l.zero = true) : Comb.val x y v l = 0 := by
  rw [Comb.val_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : vanish (pick i l) = true := by
    simp only [Comb.zero, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    fin_cases i <;> assumption
  rw [sumVal_vanish hg hi, zero_mul]

end QED.ChainPilot.Twin.Space.Tele
end
