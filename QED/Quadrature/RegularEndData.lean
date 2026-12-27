/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndNum
public import QED.Quadrature.RegularEndSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite tests for the normal form at a regular singular end point

The matrices `S`, `U` and the coefficient matrix of the system are given by packed polynomials with
integer coefficients. The tests are for the kernel. `Data.Passed.normal` derives the approximate
normal form `Normal` from them, with weights and constants which are read from the data.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix

/-- The data at an end point of a system of `n` equations. -/
structure Data where
  /-- the dimension -/
  n : ℕ
  /-- the width of the products -/
  w : ℕ
  /-- the width of `S` -/
  a : ℕ
  /-- the width of the coefficients of the system -/
  b : ℕ
  /-- the width of `U` -/
  u : ℕ
  /-- the power in front of the inverse -/
  p : ℕ
  /-- the additional order of the pole of the system -/
  r : ℕ
  /-- the order of the remainder of the system -/
  k : ℕ
  /-- the order of the remainder of the inverse -/
  g : ℕ
  /-- the rows of `S` -/
  S : List (List Code)
  /-- the columns of the numerators of the system -/
  N : List (List Code)
  /-- the columns of `U` -/
  U : List (List Code)
  /-- the denominator of the system -/
  D : Code
  /-- the denominators of the rows of the normal form -/
  kap : List ℕ
  /-- the rows of the normal form -/
  res : List (List Mono)
  /-- the exponents are `(f i - h) / 2` -/
  f : List ℕ
  h : ℕ
  /-- the denominators of the columns of `U` -/
  tau : List ℕ
  /-- the weights, divided by the denominators -/
  wt : List ℕ
  /-- the numbers of coefficients and the tables of the bounds of the remainders and of `U` -/
  nW : ℕ
  eW : List (List ℕ)
  nG : ℕ
  eG : List (List ℕ)
  nU : ℕ
  eU : List (List ℕ)
  /-- the norms of the remainder of the system, of the remainder of the inverse and of the nilpotent
  matrix are at most `d 2 ^ (-tW)`, `2 ^ (-tG)`, `2 ^ (-tL)` -/
  tW : ℕ
  tG : ℕ
  tL : ℕ
  /-- the first coefficient of the denominator and the bound of the others -/
  d : ℕ
  nD : ℕ
  eD : ℕ
  /-- a common multiple of the denominators of the rows of the normal form -/
  M : ℕ
  /-- the power `2 ^ sq` of the nilpotent matrix vanishes -/
  sq : ℕ

namespace Data
noncomputable section

variable (d : Data)

/-- An entry of `S`. -/
def s (i j : ℕ) : Code := nth nil (nth [] d.S i) j
/-- An entry of the normal form. -/
def c (i j : ℕ) : Mono := nth ⟨0, 0, 0⟩ (nth [] d.res i) j
/-- An entry of a table. -/
def e (T : List (List ℕ)) (i j : ℕ) : ℕ := nth 0 (nth [] T i) j

/-- The remainder of the system, multiplied by the denominator of the row. -/
def one (i j : ℕ) : Num :=
  add (mul (shift d.w d.r (ofCode d.b d.w d.D))
    (add (scale (nth 0 d.kap i) (ofSlope d.a d.w (d.s i j)))
      (neg (dot (ofMono d.w) (ofCode d.a d.w) (nth [] d.res i) (col nil d.S j)))))
    (scale (nth 0 d.kap i) (dot (ofCode d.a d.w) (ofCode d.b d.w) (nth [] d.S i) (nth [] d.N j)))

/-- The remainder of the inverse, multiplied by the denominator of the column. -/
def two (i j : ℕ) : Num :=
  add (dot (ofCode d.a d.w) (ofCode d.u d.w) (nth [] d.S i) (nth [] d.U j))
    (neg (ofMono d.w ⟨d.p, cond (Nat.beq i j) (nth 0 d.tau j) 0, 0⟩))

/-- An entry of `U`. -/
def three (i j : ℕ) : Num := ofCode d.u d.w (nth nil (nth [] d.U j) i)

/-- The test of the system for one entry. -/
def testOne (i j : ℕ) : Bool := entry d.w d.k d.nW (e d.eW i j) (d.one i j)
/-- The test of the inverse for one entry. -/
def testTwo (i j : ℕ) : Bool := entry d.w (Nat.add d.p d.g) d.nG (e d.eG i j) (d.two i j)
/-- The test of the size of one entry of `U`. -/
def testThree (i j : ℕ) : Bool := entry d.w 0 d.nU (e d.eU i j) (d.three i j)

/-- A test for the rows from `i` to `i + m - 1` and the columns from `j` to `j + m' - 1`. -/
def block (f : ℕ → ℕ → Bool) (i m j m' : ℕ) : Bool := all (fun i => all (f i) j m') i m

/-- The weight of the coordinate `i`. -/
def wn (i : ℕ) : ℕ := Nat.mul (nth 0 d.tau i) (nth 0 d.wt i)
/-- The weight of the solution `i`. -/
def vn (i : ℕ) : ℕ :=
  natSum (fun j => Nat.mul (bound d.nU (e d.eU i j)) (nth 0 d.wt j)) d.n

/-- The denominator of the system. -/
def testD : Bool :=
  and (entry d.w 1 d.nD d.eD (add (ofCode d.b d.w d.D) (neg (ofMono d.w ⟨0, d.d, 0⟩))))
    (and (Nat.ble (Nat.add (bound d.nD d.eD) 1) d.d) (Nat.ble 1 d.tG))

/-- The conditions on the row `i`: positive numbers, the form of the normal form and the norms. -/
def testRow (i : ℕ) : Bool :=
  and (and (and (Nat.ble 1 (nth 0 d.kap i)) (Nat.ble 1 (nth 0 d.tau i)))
      (and (Nat.ble 1 (nth 0 d.wt i))
        (and (Nat.ble (nth [] d.S i).length d.n) (Nat.ble (nth [] d.res i).length d.n))))
    (and (and (Nat.beq (Nat.add (Nat.mul 2 (d.c i i).p) (Nat.mul (nth 0 d.kap i) d.h))
          (Nat.add (Nat.mul 2 (d.c i i).n)
            (Nat.mul (nth 0 d.kap i) (Nat.add (Nat.mul 2 d.p) (nth 0 d.f i)))))
        (all (fun j => or (Nat.beq (d.c i j).p (d.c i j).n)
          (Nat.beq (nth 0 d.f i) (Nat.add (nth 0 d.f j) (Nat.mul 2 (d.c i j).d)))) 0 d.n))
      (and (Nat.ble (Nat.mul (Nat.pow 2 d.tL) (natSum (fun j => cond (Nat.beq i j) 0
          (Nat.mul (Nat.add (d.c i j).p (d.c i j).n) (d.wn j))) d.n))
            (Nat.mul (nth 0 d.kap i) (d.wn i)))
        (and (Nat.ble (Nat.mul (Nat.pow 2 d.tW)
            (natSum (fun j => Nat.mul (bound d.nW (e d.eW i j)) (d.vn j)) d.n))
              (Nat.mul (Nat.mul (nth 0 d.kap i) (d.wn i)) d.d))
          (Nat.ble (Nat.mul (Nat.pow 2 d.tG)
            (natSum (fun j => Nat.mul (bound d.nG (e d.eG i j)) (nth 0 d.wt j)) d.n)) (d.wn i)))))

/-- The nilpotent matrix, multiplied by `M`. -/
def nilp : List (List Num) :=
  tab (fun i => tab (fun j => cond (Nat.beq i j) zero (scale (Nat.div d.M (nth 0 d.kap i))
    ⟨(d.c i j).p, (d.c i j).n, Nat.add (d.c i j).p (d.c i j).n⟩)) d.n 0) d.n 0

/-- The square of a matrix. -/
def square (n : ℕ) (T : List (List Num)) : List (List Num) :=
  tab (fun i => tab (fun j => dot id id (nth [] T i) (col zero T j)) n 0) n 0

/-- The test of the nilpotent matrix. -/
def testNil : Bool :=
  and (all (fun i => Nat.beq (Nat.mul (nth 0 d.kap i) (Nat.div d.M (nth 0 d.kap i))) d.M) 0 d.n)
    (and (Nat.ble 1 d.M) (all (fun i => all (fun j =>
      Nat.beq (nth zero (nth [] (Nat.rec d.nilp (fun _ => square d.n) d.sq) i) j).p
        (nth zero (nth [] (Nat.rec d.nilp (fun _ => square d.n) d.sq) i) j).n) 0 d.n) 0 d.n))

/-! ### The matrices -/

/-- The matrix `S`. -/
def mS (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ := of fun i j => aeval x (poly d.a (d.s i j))
/-- The derivative of `S`. -/
def mS' (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => aeval x (derivative (poly d.a (d.s i j)))
/-- The numerators of the system. -/
def mN (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => aeval x (poly d.b (nth nil (nth [] d.N j) i))
/-- The denominator of the system. -/
def den (x : ℝ) : ℝ := aeval x (poly d.b d.D)
/-- The matrix of the system `x Z' = A Z`. -/
def mA (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ := (d.den x * x ^ d.r)⁻¹ • d.mN x
/-- The approximate inverse. -/
def mU (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => aeval x (poly d.u (nth nil (nth [] d.U j) i)) / (nth 0 d.tau j : ℕ)
/-- The exponents. -/
def ex (i : Fin d.n) : ℝ := ((nth 0 d.f i : ℕ) - (d.h : ℝ)) / 2
/-- The nilpotent matrix. -/
def mL : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => if i = j then 0 else ((d.c i j).c : ℝ) / (nth 0 d.kap i : ℕ)
/-- The weights. -/
def rw' (i : Fin d.n) : ℝ := (d.wn i : ℕ)
/-- The weights of the solutions. -/
def rv (i : Fin d.n) : ℝ := (d.vn i : ℕ)

/-- The polynomial of the remainder of the system. -/
def pOne (i j : ℕ) : ℤ[X] :=
  X ^ d.r * poly d.b d.D * (C ((nth 0 d.kap i : ℕ) : ℤ) * (X * derivative (poly d.a (d.s i j))) +
    -∑ l ∈ range d.n, C (d.c i l).c * X ^ (d.c i l).d * poly d.a (d.s l j)) +
  C ((nth 0 d.kap i : ℕ) : ℤ) *
    ∑ l ∈ range d.n, poly d.a (d.s i l) * poly d.b (nth nil (nth [] d.N j) l)

/-- The polynomial of the remainder of the inverse. -/
def pTwo (i j : ℕ) : ℤ[X] :=
  ∑ l ∈ range d.n, poly d.a (d.s i l) * poly d.u (nth nil (nth [] d.U j) l) +
    -(C (if i = j then ((nth 0 d.tau j : ℕ) : ℤ) else 0) * X ^ d.p)

/-- The remainder of the system. -/
def mW (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => (x ^ d.k)⁻¹ * (aeval x (d.pOne i j) / (nth 0 d.kap i : ℕ))
/-- The remainder of the inverse. -/
def mG (x : ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  of fun i j => (x ^ (d.p + d.g))⁻¹ * (aeval x (d.pTwo i j) / (nth 0 d.tau j : ℕ))

theorem poly_nil (a : ℕ) : poly a nil = 0 := by simp [poly, nil]

theorem code_nil (a w : ℕ) : (ofCode a w nil).m = 0 := by simp [ofCode, nil]

theorem beq_false {i j : ℕ} (h : i ≠ j) : Nat.beq i j = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

variable {d}

theorem is_one (hw : 0 < d.w) {i j : ℕ} (h : (nth [] d.S i).length ≤ d.n)
    (h' : (nth [] d.res i).length ≤ d.n) : Is d.w (d.one i j) (d.pOne i j) := by
  refine (((is_code hw d.b d.D).shift d.r).mul (((is_slope d.a _).scale _).add ?_)).add
    (Is.scale ?_ _)
  · exact (is_dot (z := (⟨0, 0, 0⟩ : Mono)) (z' := nil) rfl (code_nil _ _) d.n _ _
      (fun l => C (d.c i l).c * X ^ (d.c i l).d) (fun l => poly d.a (d.s l j)) h'
      (fun l _ => is_mono _) (fun l _ => by rw [nth_col]; exact is_code hw d.a _)).neg
  · exact is_dot (z := nil) (z' := nil) (code_nil _ _) (code_nil _ _) d.n _ _ _ _ h
      (fun l _ => is_code hw d.a _) (fun l _ => is_code hw d.b _)

theorem is_two (hw : 0 < d.w) {i j : ℕ} (h : (nth [] d.S i).length ≤ d.n) :
    Is d.w (d.two i j) (d.pTwo i j) := by
  refine (is_dot (z := nil) (z' := nil) (code_nil _ _) (code_nil _ _) d.n _ _ _ _ h
      (fun l _ => is_code hw d.a _) (fun l _ => is_code hw d.u _)).add ?_
  have := (is_mono (w := d.w) ⟨d.p, cond (Nat.beq i j) (nth 0 d.tau j) 0, 0⟩).neg
  have e : (Mono.mk d.p (cond (Nat.beq i j) (nth 0 d.tau j) 0) 0).c =
      if i = j then ((nth 0 d.tau j : ℕ) : ℤ) else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp [Mono.c]
    · simp [Mono.c, beq_false hij, hij]
  rw [e] at this
  exact this

/-! ### The nilpotent matrix -/

/-- A list of rows represents an integer matrix. -/
def IsM {n : ℕ} (T : List (List Num)) (t : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, (nth [] T i).length ≤ n) ∧
    ∀ i j : Fin n, Is 1 (nth zero (nth [] T i) j) (C (t i j))

theorem isM_square {n : ℕ} {T : List (List Num)} {t : Matrix (Fin n) (Fin n) ℤ}
    (h : IsM T t) : IsM (square n T) (t * t) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [square, nth_tab _ _ _ _ _ i.2, length_tab]
  · rw [square, nth_tab _ _ _ _ _ i.2, nth_tab _ _ _ _ _ j.2, zero_add, zero_add]
    have e : (C ((t * t) i j) : ℤ[X]) = ∑ k ∈ range n,
        (fun k => if hk : k < n then C (t i ⟨k, hk⟩) else 0) k *
          (fun k => if hk : k < n then C (t ⟨k, hk⟩ j) else 0) k := by
      rw [mul_apply, map_sum, Finset.sum_range]
      exact sum_congr rfl fun k _ => by simp
    rw [e]
    refine is_dot (z := zero) (z' := zero) rfl rfl n _ _ _ _ (h.1 i) (fun k hk => ?_)
      fun k hk => ?_
    · simpa [hk] using h.2 i ⟨k, hk⟩
    · simpa [hk, nth_col] using h.2 ⟨k, hk⟩ j

theorem isM_squares {n : ℕ} {T : List (List Num)} {t : Matrix (Fin n) (Fin n) ℤ}
    (h : IsM T t) : ∀ s : ℕ, IsM (Nat.rec T (fun _ => square n) s) (t ^ 2 ^ s)
  | 0 => by simpa using h
  | s + 1 => by
    rw [pow_succ, pow_mul, pow_two]; exact isM_square (isM_squares h s)

variable (d) in
/-- The nilpotent matrix, multiplied by `M`. -/
def mT : Matrix (Fin d.n) (Fin d.n) ℤ := of fun i j =>
  if i = j then 0 else ((d.M / nth 0 d.kap i : ℕ) : ℤ) * (d.c i j).c

variable (d) in
theorem isM_nilp : IsM d.nilp d.mT := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [nilp, nth_tab _ _ _ _ _ i.2, length_tab]
  · rw [nilp, nth_tab _ _ _ _ _ i.2, nth_tab _ _ _ _ _ j.2, zero_add, zero_add, mT, of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simpa using is_zero
    · rw [beq_false (fun h => hij (Fin.ext h)), ite_eq_right hij, map_mul]
      have h₅ := is_mono (w := 1) ⟨0, (d.c i j).p, (d.c i j).n⟩
      have := h₅.scale (Nat.div d.M (nth 0 d.kap i))
      simp only [ofMono, shift, Mono.c, Nat.mul_eq, one_mul, pow_zero, mul_one] at this
      exact this

theorem mL_eq (h : d.testNil = true) (hk : ∀ i < d.n, 0 < nth 0 d.kap i) :
    0 < d.M ∧ d.mL = (d.M : ℝ)⁻¹ • d.mT.map (Int.castRingHom ℝ) := by
  rw [testNil, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂, -⟩ := h
  have hM : 0 < d.M := Nat.le_of_ble_eq_true h₂
  refine ⟨hM, ?_⟩
  ext i j
  have h₉ : nth 0 d.kap i * (d.M / nth 0 d.kap i) = d.M :=
    Nat.eq_of_beq_eq_true (all_sound h₁ (Nat.zero_le (i : ℕ)) (by simp))
  have hk' : ((nth 0 d.kap i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hk i i.2).ne'
  have hM' : (d.M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [mL, mT, of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs
  · simp
  · have h₁₀ : (d.M : ℝ) = (nth 0 d.kap i : ℕ) * ((d.M / nth 0 d.kap i : ℕ) : ℝ) := by
      exact_mod_cast h₉.symm
    rw [map_mul]
    simp only [eq_intCast, Int.cast_natCast]
    rw [div_eq_iff hk', mul_assoc, mul_comm _ ((nth 0 d.kap i : ℕ) : ℝ),
      ← mul_assoc _ _ ((d.c i j).c : ℝ), ← h₁₀, ← mul_assoc, inv_mul_cancel₀ hM', one_mul]

/-- The test of the nilpotent matrix is sufficient. -/
theorem nilpotent (h : d.testNil = true) (hk : ∀ i < d.n, 0 < nth 0 d.kap i) :
    d.mL ^ 2 ^ d.sq = 0 := by
  have h₈ := (mL_eq h hk).2
  rw [testNil, Bool.and_eq_true, Bool.and_eq_true] at h
  have h₅ : d.mT ^ 2 ^ d.sq = 0 := by
    ext i j
    have h₆ := ((isM_squares (isM_nilp d) d.sq).2 i j).1
    have h₇ := all_sound (all_sound h.2.2 (Nat.zero_le (i : ℕ)) (by simp))
      (Nat.zero_le (j : ℕ)) (by simp)
    rw [Nat.eq_of_beq_eq_true h₇, sub_self, eval_C] at h₆
    exact h₆.symm
  rw [h₈, smul_pow, ← Matrix.map_pow, h₅]
  simp

/-! ### The normal form -/

/-- All tests. -/
structure Passed (d : Data) : Prop where
  width : 0 < d.w
  one : ∀ i < d.n, ∀ j < d.n, d.testOne i j = true
  two : ∀ i < d.n, ∀ j < d.n, d.testTwo i j = true
  three : ∀ i < d.n, ∀ j < d.n, d.testThree i j = true
  row : ∀ i < d.n, d.testRow i = true
  den : d.testD = true
  nil : d.testNil = true

/-- The facts of `testRow`. -/
structure Good (d : Data) (i : ℕ) : Prop where
  kap : 0 < nth 0 d.kap i
  tau : 0 < nth 0 d.tau i
  wt : 0 < nth 0 d.wt i
  length : (nth [] d.S i).length ≤ d.n
  length' : (nth [] d.res i).length ≤ d.n
  diag : 2 * (d.c i i).p + nth 0 d.kap i * d.h =
    2 * (d.c i i).n + nth 0 d.kap i * (2 * d.p + nth 0 d.f i)
  resonance : ∀ j < d.n, (d.c i j).p = (d.c i j).n ∨ nth 0 d.f i = nth 0 d.f j + 2 * (d.c i j).d
  norm : 2 ^ d.tL * ∑ j ∈ range d.n, (cond (Nat.beq i j) 0 (((d.c i j).p + (d.c i j).n) * d.wn j)) ≤
    nth 0 d.kap i * d.wn i
  norm_W : 2 ^ d.tW * ∑ j ∈ range d.n, bound d.nW (e d.eW i j) * d.vn j ≤
    nth 0 d.kap i * d.wn i * d.d
  norm_G : 2 ^ d.tG * ∑ j ∈ range d.n, bound d.nG (e d.eG i j) * nth 0 d.wt j ≤ d.wn i

theorem good {i : ℕ} (h : d.testRow i = true) : Good d i := by
  simp only [testRow, Bool.and_eq_true, natSum_eq] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩, ⟨h₆, h₇⟩, h₈, h₉, h₁₀⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h₁, Nat.le_of_ble_eq_true h₂, Nat.le_of_ble_eq_true h₃,
    Nat.le_of_ble_eq_true h₄, Nat.le_of_ble_eq_true h₅, Nat.eq_of_beq_eq_true h₆,
    fun j hj => ?_, Nat.le_of_ble_eq_true h₈, Nat.le_of_ble_eq_true h₉, Nat.le_of_ble_eq_true h₁₀⟩
  have := all_sound h₇ (Nat.zero_le j) (by simpa using hj)
  rw [Bool.or_eq_true] at this
  exact this.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true

/-- The rate of the logarithms. -/
def theta (d : Data) : ℝ := 2 / 2 ^ d.tL

theorem aeval_one (i j : Fin d.n) (x : ℝ) : aeval x (d.pOne i j) =
    x ^ d.r * d.den x * ((nth 0 d.kap i : ℕ) * (x * d.mS' x i j) -
      ∑ l : Fin d.n, (d.c i l).c * x ^ (d.c i l).d * d.mS x l j) +
    (nth 0 d.kap i : ℕ) * (d.mS x * d.mN x) i j := by
  have e₁ : ∑ l : Fin d.n, (d.c i l).c * x ^ (d.c i l).d * d.mS x l j =
      ∑ l ∈ range d.n, ((d.c i l).c : ℝ) * x ^ (d.c i l).d * aeval x (poly d.a (d.s l j)) :=
    Fin.sum_univ_eq_sum_range (fun l => ((d.c i l).c : ℝ) * x ^ (d.c i l).d *
      aeval x (poly d.a (d.s l j))) d.n
  have e₂ : (d.mS x * d.mN x) i j = ∑ l ∈ range d.n, aeval x (poly d.a (d.s i l)) *
      aeval x (poly d.b (nth nil (nth [] d.N j) l)) := by
    rw [mul_apply]
    exact Fin.sum_univ_eq_sum_range (fun l => aeval x (poly d.a (d.s i l)) *
      aeval x (poly d.b (nth nil (nth [] d.N j) l))) d.n
  rw [e₁, e₂]
  simp only [pOne, map_add, map_mul, map_neg, map_sum, map_pow, aeval_X, mS', of_apply,
    den, eq_intCast, map_intCast, map_natCast]
  ring

theorem aeval_two (i j : Fin d.n) (x : ℝ) (h : 0 < nth 0 d.tau j) : aeval x (d.pTwo i j) =
    (nth 0 d.tau j : ℕ) * ((d.mS x * d.mU x) i j - (1 : Matrix (Fin d.n) (Fin d.n) ℝ) i j *
      x ^ d.p) := by
  have h' : ((nth 0 d.tau j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have e : (d.mS x * d.mU x) i j = (∑ l ∈ range d.n, aeval x (poly d.a (d.s i l)) *
      aeval x (poly d.u (nth nil (nth [] d.U j) l))) / (nth 0 d.tau j : ℕ) := by
    rw [mul_apply, ← Fin.sum_univ_eq_sum_range (fun l => aeval x (poly d.a (d.s i l)) *
      aeval x (poly d.u (nth nil (nth [] d.U j) l))), sum_div]
    exact sum_congr rfl fun l _ => by rw [mU, of_apply, mS, of_apply, mul_div_assoc]
  rw [e, mul_sub, mul_div_cancel₀ _ h', one_apply]
  simp only [pTwo, map_add, map_mul, map_neg, map_sum, map_pow, aeval_X, aeval_C, Fin.ext_iff]
  split_ifs <;> simp [sub_eq_add_neg]

/-- The entries of the matrix of the powers with logarithms. -/
theorem resonant_apply {i : Fin d.n} (h : Good d i) (x : ℝ) (l : Fin d.n) :
    resonant d.ex d.mL x i l = ((d.c i l).c : ℝ) * x ^ (d.c i l).d / (nth 0 d.kap i : ℕ) -
      (d.p : ℝ) * (1 : Matrix (Fin d.n) (Fin d.n) ℝ) i l := by
  have hκ : ((nth 0 d.kap i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.kap.ne'
  rw [resonant, Matrix.add_apply, of_apply, mL, of_apply]
  rcases eq_or_ne i l with rfl | hil
  · have h₁ : (2 : ℝ) * (d.c i i).c =
        (nth 0 d.kap i : ℕ) * (2 * d.p + (nth 0 d.f i : ℕ) - d.h) := by
      have := h.diag
      have h₂ : (2 : ℝ) * (d.c i i).p + (nth 0 d.kap i : ℕ) * d.h =
        2 * (d.c i i).n + (nth 0 d.kap i : ℕ) * (2 * d.p + (nth 0 d.f i : ℕ)) := by
        exact_mod_cast this
      unfold Mono.c
      push_cast
      linarith
    have h₃ : ((d.c i i).c : ℝ) * x ^ (d.c i i).d = (d.c i i).c := by
      rcases h.resonance i i.2 with h₄ | h₄
      · have : (d.c i i).c = 0 := by unfold Mono.c; rw [h₄, sub_self]
        rw [this]; simp
      · rw [show (d.c i i).d = 0 by omega, pow_zero, mul_one]
    rw [h₃, diagonal_apply_eq, one_apply_eq, ite_eq_left rfl, zero_mul, add_zero, ex]
    field_simp
    linarith
  · rw [diagonal_apply_ne _ hil, one_apply_ne hil, ite_eq_right hil, zero_add, mul_zero, sub_zero]
    rcases h.resonance l l.2 with h₄ | h₄
    · have : (d.c i l).c = 0 := by unfold Mono.c; rw [h₄, sub_self]
      rw [this]; simp
    · have h₅ : d.ex i - d.ex l = (d.c i l).d := by
        have : ((nth 0 d.f i : ℕ) : ℝ) = (nth 0 d.f l : ℕ) + 2 * (d.c i l).d := by exact_mod_cast h₄
        unfold ex; rw [this]; ring
      rw [h₅, Real.rpow_natCast]; ring

/-- The norm of the nilpotent matrix. -/
theorem norm_mL (h : ∀ i < d.n, d.testRow i = true) : Op d.rw' d.mL (d.theta / 2) := by
  have hg (i : Fin d.n) : Good d i := good (h i i.2)
  have hκ (i : Fin d.n) : (0 : ℝ) < (nth 0 d.kap i : ℕ) := by exact_mod_cast (hg i).kap
  intro i
  have h₂ := (hg i).norm
  have h₃ : ∑ j, |d.mL i j| * d.rw' j ≤ (∑ j ∈ range d.n,
      (cond (Nat.beq i j) 0 (((d.c i j).p + (d.c i j).n) * d.wn j) : ℕ) : ℝ) /
        (nth 0 d.kap i : ℕ) := by
    rw [Finset.sum_range, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [mL, of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [ite_eq_right hij, beq_false (fun h => hij (Fin.ext h)), abs_div, abs_of_pos (hκ i),
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (hκ i).le
      have : |((d.c i j).c : ℝ)| ≤ (d.c i j).p + (d.c i j).n := by
        unfold Mono.c
        push_cast
        exact (abs_sub _ _).trans (by simp)
      simp only [Bool.cond_false, rw']
      push_cast
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  refine h₃.trans ?_
  rw [div_le_iff₀ (hκ i), theta]
  have h₄ : (2 : ℝ) ^ d.tL * (∑ j ∈ range d.n,
      (cond (Nat.beq i j) 0 (((d.c i j).p + (d.c i j).n) * d.wn j) : ℕ) : ℝ) ≤
        (nth 0 d.kap i : ℕ) * (d.wn i : ℕ) := by exact_mod_cast h₂
  have h₅ : (0 : ℝ) < 2 ^ d.tL := by positivity
  rw [show (2 : ℝ) / 2 ^ d.tL / 2 * d.rw' i * (nth 0 d.kap i : ℕ) =
    ((nth 0 d.kap i : ℕ) * (d.wn i : ℕ)) / 2 ^ d.tL by unfold rw'; ring, le_div_iff₀ h₅]
  linarith

/-- The norms of its powers. -/
theorem norm_pow (h : ∀ i < d.n, d.testRow i = true) (k : ℕ) :
    Op d.rw' (d.mL ^ k) ((d.theta / 2) ^ k) := by
  have hw (i : Fin d.n) : 0 < d.rw' i := by
    have : 0 < d.wn i := Nat.mul_pos (good (h i i.2)).tau (good (h i i.2)).wt
    unfold rw'; exact_mod_cast this
  have hθ : 0 ≤ d.theta := by unfold theta; positivity
  induction k with
  | zero => simpa using Op.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul (norm_mL h) hw (by positivity)

/-- **The normal form from the tests.** -/
theorem Passed.normal (h : Passed d) :
    Normal d.rw' d.rv d.ex d.mL (2 ^ d.sq) d.p d.r d.g d.k d.mA d.mS d.mS' d.mU d.mG d.mW d.den
      d.theta 2 (d.d / 2 ^ d.tW) 1 (1 / 2 ^ d.tG) (d.d - bound d.nD d.eD : ℝ) := by
  have hg (i : Fin d.n) : Good d i := good (h.row i i.2)
  have hκ (i : Fin d.n) : (0 : ℝ) < (nth 0 d.kap i : ℕ) := by exact_mod_cast (hg i).kap
  have hτ (i : Fin d.n) : (0 : ℝ) < (nth 0 d.tau i : ℕ) := by exact_mod_cast (hg i).tau
  have hw (i : Fin d.n) : 0 < d.rw' i := by
    have : 0 < d.wn i := Nat.mul_pos (hg i).tau (hg i).wt
    unfold rw'; exact_mod_cast this
  have hθ : 0 < d.theta := by unfold theta; positivity
  have h₁ (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hD (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : (d.d - bound d.nD d.eD : ℝ) ≤ |d.den x| := by
    have h₂ := h.den
    rw [testD, Bool.and_eq_true] at h₂
    have h₃ := entry_le (((is_code h.width d.b d.D)).add (is_mono ⟨0, d.d, 0⟩).neg) h₂.1 (h₁ x hx)
    simp only [map_add, map_neg, aeval_C, pow_zero, mul_one, pow_one, Mono.c] at h₃
    have h₄ : |d.den x - d.d| ≤ bound d.nD d.eD := by
      refine le_trans (le_of_eq ?_)
        (h₃.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (h₁ x hx)))
      simp [Data.den, sub_eq_add_neg]
    have h₅ := abs_le.mp h₄
    have := le_abs_self (d.den x)
    linarith [h₅.1]
  have hD₀ : 0 < (d.d - bound d.nD d.eD : ℝ) := by
    have h₂ := h.den
    rw [testD, Bool.and_eq_true] at h₂
    have h₃ : bound d.nD d.eD + 1 ≤ d.d := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h₂.2).1
    have h₄ : (bound d.nD d.eD : ℝ) + 1 ≤ d.d := by exact_mod_cast h₃
    linarith
  have hLk := norm_pow h.row
  refine
    { weight := hw
      order := by positivity
      nilpotent := nilpotent h.nil fun i hi => (good (h.row i hi)).kap
      rate := hθ
      size := zero_le_two
      growth := fun t => ?_
      deriv := fun x _ i j => Polynomial.hasDerivAt_aeval _ x
      system := fun x hx => ?_
      inverse := fun x hx => ?_
      bound_W := fun x hx i => ?_
      bound_U := fun x hx i => ?_
      bound_G := fun x hx i => ?_
      bound_D := hD
      om_nonneg := by positivity
      up_nonneg := zero_le_one
      ka_nonneg := by positivity
      ka_lt := ?_
      de_pos := hD₀ }
  · refine (grow_bound (a := fun k => (d.theta / 2) ^ k) hw hθ (fun k _ => by positivity)
      (fun k _ => hLk k) t).mono hw (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have e₁ (k : ℕ) : (d.theta / 2) ^ k / d.theta ^ k = (1 / 2) ^ k := by
      rw [← div_pow]; congr 1; field_simp
    rw [sum_congr rfl fun k _ => e₁ k]
    exact sum_geometric_two_le _
  · have hx₀ := hx.1.ne'
    have hd : d.den x ≠ 0 := fun h₀ => by
      have := hD x hx
      rw [h₀, abs_zero] at this
      linarith
    have hA : (d.den x * x ^ d.r) • d.mA x = d.mN x := by
      rw [mA, smul_smul, mul_inv_cancel₀ (mul_ne_zero hd (pow_ne_zero _ hx₀)), one_smul]
    rw [hA]
    ext i j
    have e₁ : (resonant d.ex d.mL x * d.mS x) i j =
        (∑ l : Fin d.n, (d.c i l).c * x ^ (d.c i l).d * d.mS x l j) / (nth 0 d.kap i : ℕ) -
          d.p * d.mS x i j := by
      rw [mul_apply, sum_div]
      have e₂ (l : Fin d.n) : resonant d.ex d.mL x i l * d.mS x l j =
          (d.c i l).c * x ^ (d.c i l).d * d.mS x l j / (nth 0 d.kap i : ℕ) -
            d.p * ((1 : Matrix (Fin d.n) (Fin d.n) ℝ) i l * d.mS x l j) := by
        rw [resonant_apply (hg i) x]; ring
      rw [sum_congr rfl fun l _ => e₂ l, sum_sub_distrib, ← mul_sum, ← mul_apply, Matrix.one_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, e₁]
    rw [mW, of_apply, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx₀), one_mul, aeval_one]
    have := (hκ i).ne'
    field_simp
    ring
  · ext i j
    have hx₀ := hx.1.ne'
    have := (hτ j).ne'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mG, of_apply, aeval_two i j x (hg j).tau, pow_add]
    field_simp
    ring
  · have h₂ := (hg i).norm_W
    have h₃ (j : Fin d.n) : |d.mW x i j| ≤ bound d.nW (e d.eW i j) / (nth 0 d.kap i : ℕ) := by
      have h₄ := entry_le (is_one h.width (hg i).length (hg i).length')
        (h.one i i.2 j j.2) (h₁ x hx)
      have hxk : 0 < x ^ d.k := pow_pos hx.1 _
      rw [mW, of_apply, abs_mul, abs_div, abs_inv, abs_of_pos hxk, abs_of_pos (hκ i),
        inv_mul_le_iff₀ hxk, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hκ i).le
      rwa [abs_of_pos hx.1, mul_comm] at h₄
    calc ∑ j, |d.mW x i j| * d.rv j
        ≤ ∑ j : Fin d.n, (bound d.nW (e d.eW i j) : ℝ) * (d.vn j : ℕ) / (nth 0 d.kap i : ℕ) :=
          sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (h₃ j) (Nat.cast_nonneg _)).trans_eq
            (div_mul_eq_mul_div _ _ _)
      _ = (∑ j ∈ range d.n, bound d.nW (e d.eW i j) * d.vn j : ℕ) / (nth 0 d.kap i : ℕ) := by
          rw [Finset.sum_range, ← sum_div]; push_cast; rfl
      _ ≤ _ := by
          rw [div_le_iff₀ (hκ i), rw', div_mul_eq_mul_div, div_mul_eq_mul_div,
            le_div_iff₀ (by positivity)]
          have : (2 : ℝ) ^ d.tW * (∑ j ∈ range d.n, bound d.nW (e d.eW i j) * d.vn j : ℕ) ≤
            (nth 0 d.kap i : ℕ) * (d.wn i : ℕ) * d.d := by exact_mod_cast h₂
          linarith
  · rw [one_mul]
    have h₃ (j : Fin d.n) : |d.mU x i j| ≤ bound d.nU (e d.eU i j) / (nth 0 d.tau j : ℕ) := by
      have h₄ := entry_le (is_code h.width d.u _) (h.three i i.2 j j.2) (h₁ x hx)
      rw [pow_zero, mul_one] at h₄
      rw [mU, of_apply, abs_div, abs_of_pos (hτ j)]
      exact div_le_div_of_nonneg_right h₄ (hτ j).le
    calc ∑ j, |d.mU x i j| * d.rw' j
        ≤ ∑ j : Fin d.n, ((bound d.nU (e d.eU i j) * nth 0 d.wt j : ℕ) : ℝ) := by
          refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (h₃ j) (hw j).le).trans_eq ?_
          have := (hτ j).ne'
          simp only [rw', wn, Nat.mul_eq]
          push_cast
          field_simp
      _ = _ := by
          rw [rv, vn, natSum_eq, Finset.sum_range, Nat.cast_sum]; rfl
  · have h₂ := (hg i).norm_G
    have h₃ (j : Fin d.n) : |d.mG x i j| ≤ bound d.nG (e d.eG i j) / (nth 0 d.tau j : ℕ) := by
      have h₄ := entry_le (is_two h.width (hg i).length) (h.two i i.2 j j.2) (h₁ x hx)
      have hxk : 0 < x ^ (d.p + d.g) := pow_pos hx.1 _
      rw [mG, of_apply, abs_mul, abs_div, abs_inv, abs_of_pos hxk, abs_of_pos (hτ j),
        inv_mul_le_iff₀ hxk, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hτ j).le
      rwa [abs_of_pos hx.1, mul_comm] at h₄
    calc ∑ j, |d.mG x i j| * d.rw' j
        ≤ ∑ j : Fin d.n, ((bound d.nG (e d.eG i j) * nth 0 d.wt j : ℕ) : ℝ) := by
          refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (h₃ j) (hw j).le).trans_eq ?_
          have := (hτ j).ne'
          simp only [rw', wn, Nat.mul_eq]
          push_cast
          field_simp
      _ = (∑ j ∈ range d.n, bound d.nG (e d.eG i j) * nth 0 d.wt j : ℕ) := by
          rw [Finset.sum_range]; push_cast; rfl
      _ ≤ _ := by
          rw [one_div, rw', inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have : (2 : ℝ) ^ d.tG * (∑ j ∈ range d.n, bound d.nG (e d.eG i j) * nth 0 d.wt j : ℕ) ≤
            (d.wn i : ℕ) := by exact_mod_cast h₂
          linarith
  · have h₂ := h.den
    rw [testD, Bool.and_eq_true, Bool.and_eq_true] at h₂
    have h₃ : 1 ≤ d.tG := Nat.le_of_ble_eq_true h₂.2.2
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ one_lt_two (by omega)

/-- The tests of a block give the tests of its entries. -/
theorem block_sound {f : ℕ → ℕ → Bool} {i m j m' : ℕ} (h : block f i m j m' = true) {i' j' : ℕ}
    (h₁ : i ≤ i') (h₂ : i' < i + m) (h₃ : j ≤ j') (h₄ : j' < j + m') : f i' j' = true :=
  all_sound (all_sound h h₁ h₂) h₃ h₄

end
end Data
end QED.Quadrature.RegularEnd.Check
end
