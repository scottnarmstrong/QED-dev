/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpacePathData
public import QED.FourLoop.SetTwoB.TwinSpaceSystem
public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The system of fifty-four functions in the variable `u`: comparison of the coefficients

The coefficients of the system in `s` and of the integrand are lists of rational functions of
`x = root s`, each with its own denominator. Here they are multiplied by a rational function, the
derivative of `s` or a part of the photon factor, and compared with the lists over one common
denominator of `TwinSpacePathData`. The comparison is a finite test with integer polynomials.
-/

@[expose] public section
open Real
namespace QED.ChainPilot.Twin.Space.Path
open Rows (val₁ add₁ mul₁ val₁_add val₁_mul val₁_scale)
open Tele (Coef)
open Sys (entryOf)

/-! ### Polynomials -/

/-- Repeated multiplication by one polynomial. -/
def timesPow (f : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => mul₁ f (timesPow f n p)

/-- Multiplication by powers of `x, 1-x, 1+x, 1+x², 1-x+x², 1+14x+x²`. -/
def raise (e : Fin 6 → ℕ) (p : List ℤ) : List ℤ :=
  timesPow [0, 1] (e 0) <| timesPow [1, -1] (e 1) <| timesPow [1, 1] (e 2) <|
    timesPow [1, 0, 1] (e 3) <| timesPow [1, -1, 1] (e 4) <| timesPow [1, 14, 1] (e 5) p

/-- Two polynomials have the same coefficients. -/
noncomputable def same (p q : List ℤ) : Bool :=
  (add₁ p (q.map (Int.mul (-1)))).all fun a => Int.beq' a 0

/-- The denominator of `c` divides `n` times the powers `m`. -/
def fits (n : ℕ) (m : Fin 6 → ℕ) (c : Coef) : Bool :=
  Nat.beq (n % c.den) 0 && Nat.ble 1 c.den && Nat.ble (c.pows 0) (m 0) &&
    Nat.ble (c.pows 1) (m 1) && Nat.ble (c.pows 2) (m 2) && Nat.ble (c.pows 3) (m 3) &&
    Nat.ble (c.pows 4) (m 4) && Nat.ble (c.pows 5) (m 5)

/-- The numerator of `c` over the common denominator. -/
def clear (n : ℕ) (m : Fin 6 → ℕ) (c : Coef) : List ℤ :=
  raise (fun i => m i - c.pows i) (c.top.map (Int.mul ((n / c.den : ℕ) : ℤ)))

/-- The numerator over the common denominator of the sum of the entries with number `j`. -/
def gather (n : ℕ) (m : Fin 6 → ℕ) (j : Fin 54) : List (Fin 54 × Coef) → List ℤ
  | [] => []
  | r :: l => cond (Nat.beq r.1.val j.val) (add₁ (clear n m r.2) (gather n m j l)) (gather n m j l)

/-- The test of the denominators. -/
noncomputable def denTest (D Q : List ℤ) (n : ℕ) (m : Fin 6 → ℕ) (c : Coef) : Bool :=
  same (mul₁ D Q) (raise c.pows (raise m [((n * c.den : ℕ) : ℤ)]))

/-- The test of one coefficient. -/
noncomputable def entryTest (N Q : List ℤ) (n : ℕ) (m : Fin 6 → ℕ) (c : Coef)
    (l : List (Fin 54 × Coef)) (j : Fin 54) : Bool :=
  same (mul₁ N Q) (mul₁ c.top (gather n m j l))

section
variable {x : ℝ}

theorem lval_eq (x : ℝ) (l : List ℤ) : Quadrature.Residual.lval l x = val₁ x l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [Quadrature.Residual.lval_cons, ih]; rfl

/-- The product of the six factors. -/
noncomputable def base (x : ℝ) (e : Fin 6 → ℕ) : ℝ :=
  x ^ e 0 * (1 - x) ^ e 1 * (1 + x) ^ e 2 * (1 + x ^ 2) ^ e 3 * (1 - x + x ^ 2) ^ e 4 *
    (1 + 14 * x + x ^ 2) ^ e 5

theorem base_pos (h0 : 0 < x) (h1 : x < 1) (e : Fin 6 → ℕ) : 0 < base x e := by
  have h2 : 0 < 1 - x := sub_pos.mpr h1
  unfold base; positivity

theorem val_timesPow (x : ℝ) (f p : List ℤ) :
    ∀ n, val₁ x (timesPow f n p) = val₁ x f ^ n * val₁ x p
  | 0 => by simp [timesPow]
  | n + 1 => by rw [timesPow, val₁_mul, val_timesPow x f p n]; ring

theorem val_raise (x : ℝ) (e : Fin 6 → ℕ) (p : List ℤ) :
    val₁ x (raise e p) = base x e * val₁ x p := by
  have e0 : val₁ x [0, 1] = x := by simp [val₁]
  have e1 : val₁ x [1, -1] = 1 - x := by simp [val₁]; ring
  have e2 : val₁ x [1, 1] = 1 + x := by simp [val₁]
  have e3 : val₁ x [1, 0, 1] = 1 + x ^ 2 := by simp [val₁]; ring
  have e4 : val₁ x [1, -1, 1] = 1 - x + x ^ 2 := by simp [val₁]; ring
  have e5 : val₁ x [1, 14, 1] = 1 + 14 * x + x ^ 2 := by simp [val₁]; ring
  simp only [raise, val_timesPow, e0, e1, e2, e3, e4, e5, base]; ring

theorem val_same {p q : List ℤ} (h : same p q = true) : val₁ x p = val₁ x q := by
  have key : ∀ l : List ℤ, (l.all fun a => Int.beq' a 0) = true → val₁ x l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true, Int.beq'_eq] at hl
      simp [val₁, hl.1, ih hl.2]
  have h1 := key _ h
  rw [val₁_add, val₁_scale] at h1
  push_cast at h1
  linarith

theorem val_clear (h0 : 0 < x) (h1 : x < 1) {n : ℕ} {m : Fin 6 → ℕ} {c : Coef}
    (h : fits n m c = true) : val₁ x (clear n m c) = n * base x m * c.val x := by
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hd⟩, p0⟩, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩ := h
  have hd' : (c.den : ℝ) ≠ 0 := by exact_mod_cast (show c.den ≠ 0 by omega)
  have hb := (base_pos h0 h1 c.pows).ne'
  have hm : base x m = base x (fun i => m i - c.pows i) * base x c.pows := by
    simp only [base]
    rw [← Nat.sub_add_cancel p0, ← Nat.sub_add_cancel p1, ← Nat.sub_add_cancel p2,
      ← Nat.sub_add_cancel p3, ← Nat.sub_add_cancel p4, ← Nat.sub_add_cancel p5]
    simp only [pow_add, Nat.add_sub_cancel]; ring
  have hN : (n : ℝ) = ((n / c.den : ℕ) : ℝ) * c.den := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hn))).symm
  have hc : c.val x = val₁ x c.top / (c.den * base x c.pows) := rfl
  rw [clear, val_raise, val₁_scale, hc, hm, hN, Int.cast_natCast]
  generalize base x c.pows = b at *
  field_simp

theorem val_gather (h0 : 0 < x) (h1 : x < 1) {n : ℕ} {m : Fin 6 → ℕ} (j : Fin 54) :
    ∀ {l : List (Fin 54 × Coef)}, (l.all fun r => fits n m r.2) = true →
      val₁ x (gather n m j l) = n * base x m * entryOf l j x
  | [], _ => by simp [gather, entryOf, val₁]
  | r :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := val_gather h0 h1 j h.2
    by_cases hr : r.1 = j
    · have hb : Nat.beq r.1.val j.val = true := by rw [hr]; exact Nat.beq_refl _
      rw [gather, hb, Bool.cond_true, val₁_add, val_clear h0 h1 h.1, ih, entryOf,
        ite_eq_left hr]
      ring
    · have hb : Nat.beq r.1.val j.val = false :=
        Bool.eq_false_iff.mpr fun e => hr (Fin.ext (Nat.eq_of_beq_eq_true e))
      rw [gather, hb, Bool.cond_false, ih, entryOf, ite_eq_right hr, zero_add]

/-- **The tests are sound**: the quotient of the two polynomials is the coefficient times `c`. -/
theorem entry_eq (h0 : 0 < x) (h1 : x < 1) {D Q N : List ℤ} {n : ℕ} {m : Fin 6 → ℕ} {c : Coef}
    {l : List (Fin 54 × Coef)} {j : Fin 54} (hn : 0 < n) (hc : 0 < c.den)
    (hd : denTest D Q n m c = true) (hf : (l.all fun r => fits n m r.2) = true)
    (h : entryTest N Q n m c l j = true) :
    val₁ x N / val₁ x D = c.val x * entryOf l j x := by
  have a := val_same (x := x) hd
  have b := val_same (x := x) h
  rw [val₁_mul, val_raise, val_raise] at a
  rw [val₁_mul, val₁_mul, val_gather h0 h1 j hf] at b
  have e : val₁ x [((n * c.den : ℕ) : ℤ)] = n * c.den := by simp [val₁]
  have p1 := base_pos h0 h1 c.pows
  have p2 := base_pos h0 h1 m
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (0 : ℝ) < c.den := by exact_mod_cast hc
  rw [e] at a
  have hDQ : val₁ x D * val₁ x Q ≠ 0 := by rw [a]; positivity
  have hQ := right_ne_zero_of_mul hDQ
  have hv : c.val x = val₁ x c.top / (c.den * base x c.pows) := rfl
  rw [← mul_div_mul_right _ _ hQ, b, a, hv]
  field_simp

end

/-! ### The factors -/

/-- The derivative of `s = (1-u)²/u` as a function of `u`. -/
def slopeCoef : Coef := ⟨[-1, 0, 1], 1, ![2, 0, 0, 0, 0, 0]⟩

/-- The two parts of the photon factor, times the derivative of `s`: the part without `L` and the
factor of `L`. -/
def dressCoef : Fin 2 → Coef :=
  ![⟨[5, -22, 0, 22, -5], 9, ![1, 4, 0, 0, 0, 0]⟩, ⟨[-3, 6, 18, 6, -3], 9, ![1, 4, 0, 0, 0, 0]⟩]

/-! ### The tests -/

theorem path_den : denTest pathDen pathQuot pathInt pathPows slopeCoef = true := by decide +kernel

theorem path_fits : ∀ i, ((Sys.sysRow i).all fun r => fits pathInt pathPows r.2) = true := by
  decide +kernel

theorem read_den : ∀ m, denTest readDen readQuot readInt readPows (dressCoef m) = true := by
  decide +kernel

theorem read_fits : (Sys.readRow.all fun r => fits readInt readPows r.2) = true := by
  decide +kernel

theorem read_test : ∀ (i : Fin 54) (m : Fin 2), entryTest ((readNum.getD i []).getD m []) readQuot
    readInt readPows (dressCoef m) Sys.readRow (order i) = true := by
  decide +kernel

theorem path_test : ∀ i j : Fin 54, entryTest ((pathNum.getD i []).getD j []) pathQuot pathInt
    pathPows slopeCoef (Sys.sysRow (order i)) (order j) = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Path
end
