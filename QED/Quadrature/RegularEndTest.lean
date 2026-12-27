/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndIntegral
public import QED.Quadrature.RegularEndLead
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Leading terms at a regular singular end point from finite tests

The equations between the leading coefficients of a solution and its coordinates in the normal form
have rational coefficients. Here they are computed with integers.

* `Data.start_value`: a solution of which sufficiently many leading terms are known is known at
  `x = 1`, with an explicit error. The equations are solved by a matrix of integers.
* `Data.leading`: a leading coefficient of a solution from an approximate value at `x = 1`.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
open Filter Topology

/-- The equations. Equation `t` compares the coefficients of `x ^ a (log x) ^ k` in the component
`i` of the solution, where `(i, 2 a + h, k)` is the entry `t` of the list `eqs`. -/
structure LeadData where
  /-- the number of coefficients of `U` which are used -/
  T : ℕ
  /-- a common multiple of the denominators of the columns of `U` -/
  N : ℕ
  /-- the powers of the integer multiple of the nilpotent matrix, from the power `0` on -/
  pow : List (List (List ℤ))
  eqs : List (ℕ × ℕ × ℕ)
  /-- the left inverse of the matrix of the integer equations, multiplied by `den` -/
  K : List (List ℤ)
  den : ℕ

/-- The sum of `f i` for `i < n`. -/
def intSum (f : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec 0 (fun i s => Int.add s (f i)) n

theorem intSum_eq (f : ℕ → ℤ) (n : ℕ) : intSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

namespace Data
noncomputable section

variable (d : Data) (c : LeadData)

/-- An entry of a power of the integer multiple of the nilpotent matrix. -/
def lz (k i j : ℕ) : ℤ := nth 0 (nth [] (nth [] c.pow k) i) j

/-- An entry of the integer multiple of the nilpotent matrix. -/
def nz (i j : ℕ) : ℤ := cond (Nat.beq i j) 0
  (Int.mul (Int.ofNat (Nat.div d.M (nth 0 d.kap i))) (Int.subNatNat (d.c i j).p (d.c i j).n))

/-- A coefficient of an entry of `U`, without the denominator. -/
def uz (i j t : ℕ) : ℤ :=
  cond (Nat.ble (Nat.succ t) (nth nil (nth [] d.U j) i).len)
    (Int.subNatNat (digit d.u (nth nil (nth [] d.U j) i).code t) (half d.u)) 0

/-- The integer equation for `(i, A, k)`. -/
def eqz (q : ℕ × ℕ × ℕ) (j : ℕ) : ℤ := intSum (fun l =>
  cond (and (Nat.ble (nth 0 d.f l) q.2.1)
      (Nat.ble (Nat.succ (Nat.div (Nat.sub q.2.1 (nth 0 d.f l)) 2)) c.T))
    (Int.mul (Int.mul (d.uz q.1 l (Nat.div (Nat.sub q.2.1 (nth 0 d.f l)) 2))
      (Int.ofNat (Nat.div c.N (nth 0 d.tau l)))) (lz c q.2.2 l j)) 0) d.n

/-- The test of the powers and of the denominators. -/
def testPow : Bool :=
  and (and (all (fun i => all (fun j =>
      Int.beq' (lz c 0 i j) (cond (Nat.beq i j) 1 0)) 0 d.n) 0 d.n)
    (all (fun k => all (fun i => all (fun j => Int.beq' (lz c (Nat.succ k) i j)
      (intSum (fun l => Int.mul (lz c k i l) (d.nz l j)) d.n)) 0 d.n) 0 d.n)
        0 (Nat.sub (Nat.pow 2 d.sq) 1)))
    (and (Nat.ble 1 c.N) (all (fun i => and
      (Nat.beq (Nat.mul (nth 0 d.tau i) (Nat.div c.N (nth 0 d.tau i))) c.N)
      (Nat.beq (Nat.mod (Nat.add (nth 0 d.f i) d.h) 2) 0)) 0 d.n))

/-- The test of one equation. -/
def testEq (q : ℕ × ℕ × ℕ) : Bool :=
  and (Nat.ble (Nat.succ q.2.2) (Nat.pow 2 d.sq))
    (Nat.beq (Nat.mod (Nat.add q.2.1 d.h) 2) 0)

/-- An entry of the integer left inverse. -/
def kz (i t : ℕ) : ℤ := nth 0 (nth [] c.K i) t

/-- The equation with the number `t`. -/
def eqn (t : ℕ) : ℕ × ℕ × ℕ := nth (0, 0, 0) c.eqs t

/-- The test of the row `i` of the left inverse. The zero entries are skipped. -/
def testInv (i : ℕ) : Bool := all (fun j => Int.beq'
  (intSum (fun t => Int.rec (fun m => Nat.rec 0 (fun m _ =>
      Int.mul (Int.ofNat (Nat.succ m)) (d.eqz c (eqn c t) j)) m)
    (fun m => Int.mul (Int.negSucc m) (d.eqz c (eqn c t) j)) (kz c i t)) d.n)
  (cond (Nat.beq i j) (Int.ofNat c.den) 0)) 0 d.n

/-- All tests of the equations. -/
structure PassedLead (d : Data) (c : LeadData) : Prop where
  pow : d.testPow c = true
  eq : ∀ t < d.n, d.testEq (eqn c t) = true
  inv : ∀ i < d.n, d.testInv c i = true
  den : 0 < c.den

variable {d c}

theorem all_get {f : ℕ → Bool} {n : ℕ} (h : all f 0 n = true) {i : ℕ} (hi : i < n) : f i = true :=
  all_sound h (Nat.zero_le i) (by simpa using hi)

theorem beq_eq {a b : ℤ} (h : Int.beq' a b = true) : a = b := by simpa using h

theorem nz_eq (i j : Fin d.n) : d.nz i j = d.mT i j := by
  rw [nz, mT, of_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [beq_false (fun h => hij (Fin.ext h)), ite_eq_right hij]
    change ((d.M / nth 0 d.kap i : ℕ) : ℤ) * Int.subNatNat _ _ = _
    rw [Int.subNatNat_eq_coe]; rfl

theorem lz_eq (h : d.testPow c = true) : ∀ k < 2 ^ d.sq, ∀ i j : Fin d.n,
    lz c k i j = (d.mT ^ k) i j := by
  rw [testPow, Bool.and_eq_true, Bool.and_eq_true] at h
  intro k
  induction k with
  | zero =>
    intro _ i j
    have := beq_eq (all_get (all_get h.1.1 i.2) j.2)
    rw [this, pow_zero, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [beq_false (fun h => hij (Fin.ext h)), ite_eq_right hij]; rfl
  | succ k ih =>
    intro hk i j
    have h₁ : k < Nat.sub (Nat.pow 2 d.sq) 1 := by
      change k < 2 ^ d.sq - 1; omega
    have := beq_eq (all_get (all_get (all_get h.1.2 h₁) i.2) j.2)
    rw [this, intSum_eq, pow_succ, Matrix.mul_apply, Finset.sum_range]
    exact sum_congr rfl fun l _ => by rw [ih (by omega) i l, nz_eq]; rfl

theorem uz_eq (i j t : ℕ) :
    d.uz i j t = (poly d.u (nth nil (nth [] d.U j) i)).coeff t := by
  rw [uz, coeff_poly, coef]
  by_cases h : t < (nth nil (nth [] d.U j) i).len
  · have : Nat.ble (Nat.succ t) (nth nil (nth [] d.U j) i).len = true := Nat.ble_eq.mpr h
    rw [this, ite_eq_left h, Bool.cond_true, Int.subNatNat_eq_coe]
  · have : Nat.ble (Nat.succ t) (nth nil (nth [] d.U j) i).len = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [this, ite_eq_right h, Bool.cond_false]

/-- The powers of the nilpotent matrix. -/
def powQ (d : Data) (c : LeadData) (k : ℕ) (i j : Fin d.n) : ℚ := lz c k i j / (d.M : ℚ) ^ k

/-- The coefficients of `U`. -/
def coefQ (d : Data) (i : Fin d.n) (t : ℕ) (j : Fin d.n) : ℚ := d.uz i j t / (nth 0 d.tau j : ℕ)

/-- The exponents as integers. -/
def exZ (d : Data) (i : Fin d.n) : ℤ := ((nth 0 d.f i : ℕ) - (d.h : ℤ)) / 2

/-- The exponent and the power of the logarithm of an equation. -/
def exEq (d : Data) (q : ℕ × ℕ × ℕ) : ℤ × ℕ := (((q.2.1 : ℕ) - (d.h : ℤ)) / 2, q.2.2)

/-- The factor between the integer equation and the equation. -/
def facQ (d : Data) (c : LeadData) (q : ℕ × ℕ × ℕ) : ℚ := c.N * (d.M : ℚ) ^ q.2.2 * q.2.2.factorial

theorem powQ_eq (h : Passed d) (h' : d.testPow c = true) : ∀ k < 2 ^ d.sq, ∀ i j,
    (powQ d c k i j : ℝ) = (d.mL ^ k) i j := by
  intro k hk i j
  rw [(mL_eq h.nil fun i hi => (good (h.row i hi)).kap).2, smul_pow, ← Matrix.map_pow, powQ,
    lz_eq h' k hk]
  push_cast
  simp [div_eq_inv_mul]

theorem pow_facts (h : d.testPow c = true) : 0 < c.N ∧ ∀ i < d.n,
    nth 0 d.tau i * (c.N / nth 0 d.tau i) = c.N ∧ (nth 0 d.f i + d.h) % 2 = 0 := by
  simp only [testPow, Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.2.1, fun i hi => ?_⟩
  have := all_get h.2.2 hi
  rw [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

theorem exZ_eq (h : d.testPow c = true) : d.ex = fun i => (exZ d i : ℝ) := by
  funext i
  have h₁ := ((pow_facts h).2 i i.2).2
  have h₂ : 2 * exZ d i = (nth 0 d.f i : ℕ) - (d.h : ℤ) := by rw [exZ]; omega
  have h₃ : 2 * (exZ d i : ℝ) = (nth 0 d.f i : ℕ) - (d.h : ℝ) := by exact_mod_cast h₂
  rw [ex, ← h₃]; ring

/-- **The integer equation is a multiple of the equation.** -/
theorem equation_eq (h : Passed d) (h' : d.testPow c = true) {q : ℕ × ℕ × ℕ}
    (hq : d.testEq q = true) (hi : q.1 < d.n) (j : Fin d.n) :
    (d.eqz c q j : ℚ) = facQ d c q *
      Normal.equation (exZ d) (powQ d c) c.T (2 ^ d.sq) (coefQ d) ⟨q.1, hi⟩ (exEq d q) j := by
  rw [testEq, Bool.and_eq_true] at hq
  have hk : q.2.2 < 2 ^ d.sq := Nat.ble_eq.mp hq.1
  have hA : (q.2.1 + d.h) % 2 = 0 := Nat.eq_of_beq_eq_true hq.2
  have hM : (d.M : ℚ) ≠ 0 := by
    exact_mod_cast (mL_eq h.nil fun i hi => (good (h.row i hi)).kap).1.ne'
  have hf : (q.2.2.factorial : ℚ) ≠ 0 := by exact_mod_cast q.2.2.factorial_ne_zero
  rw [Normal.equation, ite_eq_left (show (exEq d q).2 < 2 ^ d.sq from hk), facQ, eqz, intSum_eq,
    Finset.sum_range, Int.cast_sum]
  change _ = _ * _ * (q.2.2.factorial : ℚ) * (_ / (q.2.2.factorial : ℚ))
  rw [mul_assoc _ (q.2.2.factorial : ℚ), mul_div_cancel₀ _ hf, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  obtain ⟨h₁, h₂⟩ := (pow_facts h').2 l l.2
  have hτ : ((nth 0 d.tau l : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (good (h.row l l.2)).tau.ne'
  have h₃ : (c.N : ℚ) = (nth 0 d.tau l : ℕ) * ((c.N / nth 0 d.tau l : ℕ) : ℚ) := by
    exact_mod_cast h₁.symm
  by_cases h₄ : nth 0 d.f l ≤ q.2.1 ∧ (q.2.1 - nth 0 d.f l) / 2 < c.T
  · have h₅ : (exEq d q).1 - exZ d l = ((q.2.1 - nth 0 d.f l) / 2 : ℕ) := by
      simp only [exEq, exZ]; omega
    have h₆ : (and (Nat.ble (nth 0 d.f l) q.2.1)
      (Nat.ble (Nat.succ (Nat.div (Nat.sub q.2.1 (nth 0 d.f l)) 2)) c.T)) = true := by
      rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr h₄.1, Nat.ble_eq.mpr h₄.2⟩
    rw [h₆, h₅, ite_eq_left ⟨by positivity, by exact_mod_cast h₄.2⟩, Int.toNat_natCast,
      Bool.cond_true]
    change (((d.uz q.1 l ((q.2.1 - nth 0 d.f l) / 2) *
      ((c.N / nth 0 d.tau l : ℕ) : ℤ)) * lz c q.2.2 l j : ℤ) : ℚ) = _
    rw [coefQ, powQ, h₃, show (exEq d q).2 = q.2.2 from rfl]
    generalize c.N / nth 0 d.tau l = v
    push_cast
    change _ = _ * (d.M : ℚ) ^ q.2.2 * (_ * (_ / (d.M : ℚ) ^ q.2.2))
    field_simp
  · have h₅ : ¬ (0 ≤ (exEq d q).1 - exZ d l ∧ (exEq d q).1 - exZ d l < c.T) := by
      simp only [exEq, exZ]; omega
    have h₆ : (and (Nat.ble (nth 0 d.f l) q.2.1)
      (Nat.ble (Nat.succ (Nat.div (Nat.sub q.2.1 (nth 0 d.f l)) 2)) c.T)) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true]
      exact fun h => h₄ ⟨Nat.ble_eq.mp h.1, Nat.ble_eq.mp h.2⟩
    rw [h₆, ite_eq_right h₅, Bool.cond_false, mul_zero, Int.cast_zero]

/-- The left inverse of the matrix of the equations. -/
def invQ (d : Data) (c : LeadData) (i t : Fin d.n) : ℚ :=
  kz c i t * facQ d c (eqn c t) / c.den

/-- **The test of the left inverse is sufficient.** -/
theorem inverse (h : Passed d) (h' : PassedLead d c) (hr : ∀ t < d.n, (eqn c t).1 < d.n)
    (i j : Fin d.n) : ∑ t : Fin d.n, invQ d c i t *
      Normal.equation (exZ d) (powQ d c) c.T (2 ^ d.sq) (coefQ d) ⟨_, hr t t.2⟩
        (exEq d (eqn c t)) j = if i = j then 1 else 0 := by
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast h'.den.ne'
  have h₁ := beq_eq (all_get (h'.inv i i.2) j.2)
  have h₂ (t : ℕ) : (Int.rec (fun m => Nat.rec 0 (fun m _ =>
      Int.mul (Int.ofNat (Nat.succ m)) (d.eqz c (eqn c t) j)) m)
    (fun m => Int.mul (Int.negSucc m) (d.eqz c (eqn c t) j)) (kz c i t) : ℤ) =
      kz c i t * d.eqz c (eqn c t) j := by
    rcases kz c i t with (_ | m) | m
    · exact (zero_mul _).symm
    · rfl
    · rfl
  simp only [h₂] at h₁
  rw [intSum_eq, Finset.sum_range] at h₁
  have h₃ : ((∑ t : Fin d.n, kz c i t * d.eqz c (eqn c t) j : ℤ) : ℚ) =
      if i = j then (c.den : ℚ) else 0 := by
    rw [h₁]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [beq_false (fun h => hij (Fin.ext h)), ite_eq_right hij]; rfl
  have h₄ : ∑ t : Fin d.n, invQ d c i t *
      Normal.equation (exZ d) (powQ d c) c.T (2 ^ d.sq) (coefQ d) ⟨_, hr t t.2⟩
        (exEq d (eqn c t)) j = (if i = j then (c.den : ℚ) else 0) / c.den := by
    rw [← h₃, Int.cast_sum, sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul, equation_eq h h'.pow (h'.eq t t.2) (hr t t.2), invQ]
    ring
  rw [h₄]
  split_ifs
  · exact div_self hd
  · exact zero_div _

/-! ### The matrix `U` -/

/-- The first coefficients of a polynomial and a bounded remainder. -/
theorem split_poly (P : ℤ[X]) (T : ℕ) : ∃ (E : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    aeval x P = ∑ t ∈ range T, (P.coeff t : ℝ) * x ^ t + x ^ T * E x ∧ |E x| ≤ C := by
  refine ⟨fun x => ∑ t ∈ range (P.natDegree + 1), (P.coeff (T + t) : ℝ) * x ^ t,
    ∑ t ∈ range (P.natDegree + 1), |(P.coeff (T + t) : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _,
    fun x hx => ⟨?_, ?_⟩⟩
  · rw [aeval_eq_sum_range' (show P.natDegree < T + (P.natDegree + 1) by omega), sum_range_add,
      mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun t _ => zsmul_eq_mul _ _) (sum_congr rfl fun t _ => ?_)
    rw [zsmul_eq_mul, pow_add]; ring
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)

/-- The rows of `U` as polynomial rows with a bounded remainder. -/
theorem split_U (h : Passed d) (T : ℕ) : ∃ (E : ℝ → Matrix (Fin d.n) (Fin d.n) ℝ) (ep : ℝ),
    0 ≤ ep ∧ (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      d.mU x i = polyRow (fun _ t j => (coefQ d i t j : ℝ)) T 0 x + x ^ T • E x i) ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, RowOp d.rw' (E x i) ep := by
  choose E C hC hE using fun i j : Fin d.n => split_poly (poly d.u (nth nil (nth [] d.U j) i)) T
  have hτ (i : Fin d.n) : (0 : ℝ) < (nth 0 d.tau i : ℕ) := by
    exact_mod_cast (good (h.row i i.2)).tau
  have hw := h.normal.weight
  have nn (i j : Fin d.n) : 0 ≤ C i j / (nth 0 d.tau j : ℕ) * d.rw' j :=
    mul_nonneg (div_nonneg (hC i j) (hτ j).le) (hw j).le
  refine ⟨fun x => of fun i j => E i j x / (nth 0 d.tau j : ℕ),
    ∑ i, ∑ j, C i j / (nth 0 d.tau j : ℕ) * d.rw' j,
    sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j, fun x hx i => ?_, fun x hx i => ?_⟩
  · ext j
    simp only [mU, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, polyRow]
    rw [(hE i j x hx).1, add_div, sum_div, mul_div_assoc]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [coefQ, uz_eq]; push_cast; ring
  · refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, C i j / (nth 0 d.tau j : ℕ) * d.rw' j)
      (fun i _ => sum_nonneg fun j _ => nn i j) (mem_univ i))
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j).le
    change |E i j x / (nth 0 d.tau j : ℕ)| ≤ _
    rw [abs_div, abs_of_pos (hτ j)]
    exact div_le_div_of_nonneg_right (hE i j x hx).2 (hτ j).le

/-! ### The results -/

/-- The rate of the system for the coordinates is not negative. -/
theorem rate_nonneg (h : Passed d) :
    0 ≤ (2 : ℝ) ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
      (d.d - bound d.nD d.eD : ℝ) := by
  have hka : (0 : ℝ) < 1 - 1 / 2 ^ d.tG := sub_pos.mpr h.normal.ka_lt
  have hde := h.normal.de_pos
  have := inv_pos.mpr hka
  positivity

theorem rate_le {H μ : ℝ} (hμ₀ : 0 < μ)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) :
    Real.exp (2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
        (d.d - bound d.nD d.eD : ℝ) / μ) ≤ 3 := by
  refine (Real.exp_le_exp.mpr ((div_le_one hμ₀).mpr (hH.trans hH'))).trans ?_
  linarith [Real.exp_one_lt_d9]

theorem ex_bounds {lo top : ℕ} (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) :
    (∀ i, ((lo : ℝ) - d.h) / 2 ≤ d.ex i) ∧ ∀ i, d.ex i ≤ ((top : ℝ) - d.h) / 2 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have : (lo : ℝ) ≤ (nth 0 d.f i : ℕ) := by exact_mod_cast (hf i i.2).1
    unfold ex; linarith
  · have : ((nth 0 d.f i : ℕ) : ℝ) ≤ top := by exact_mod_cast (hf i i.2).2
    unfold ex; linarith

/-- **The solution at `x = 1` from its leading terms.** The leading terms of the component `i` are
`ζ i j` times `x ^ a (log x) ^ k`, `(a, k) = P i j`, up to `O(x ^ σ i)`. The vector `S 1 *ᵥ Z 1` is
the integer left inverse, applied to the known coefficients, up to an explicit error. -/
theorem start_value {κι : Type*} (h : Passed d) (h' : PassedLead d c)
    (hr : ∀ t < d.n, (eqn c t).1 < d.n) {Z : ℝ → Fin d.n → ℝ} {J : Fin d.n → Finset κι}
    {P : Fin d.n → κι → ℝ × ℕ} {ζ : Fin d.n → κι → ℝ} {C σ : Fin d.n → ℝ} {γ : Fin d.n → ℝ}
    {b μ H : ℝ} {lo top : ℕ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) (hg : c.T ≤ d.g)
    (hz : ∀ i, ∀ᶠ x in 𝓝[>] 0,
      |Z x i - ∑ j ∈ J i, ζ i j * term (P i j) x| ≤ C i * x ^ σ i)
    (hμ : μ = d.k - d.r - d.p - ((top : ℝ) - lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : ∀ i, σ i ≤ μ + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : ∀ i, σ i ≤ c.T + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (ha : ∀ t : Fin d.n, ((exEq d (eqn c t)).1 : ℝ) < σ ⟨_, hr t t.2⟩)
    (hγ : ∀ i, ∑ t : Fin d.n, (invQ d c i t : ℝ) * ∑ j ∈ J ⟨_, hr t t.2⟩ with
      P ⟨_, hr t t.2⟩ j = (((exEq d (eqn c t)).1 : ℝ), (exEq d (eqn c t)).2),
        ζ ⟨_, hr t t.2⟩ j = γ i)
    (hb : ∀ i, |γ i| ≤ d.rw' i * b) (hb₀ : 0 ≤ b)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : 6 * H ≤ μ) (i : Fin d.n) :
    |(d.mS 1 *ᵥ Z 1) i - γ i| ≤ d.rw' i * (6 * b * H / μ) := by
  obtain ⟨E, ep, hep₀, hQ, hep⟩ := split_U h c.T
  obtain ⟨he, he'⟩ := ex_bounds hf
  have hH₀ : 0 ≤ H := (rate_nonneg h).trans hH
  have p₁ := rate_le hμ₀ hH (by linarith)
  have hμ' : μ = d.k - d.r - d.p - (((top : ℝ) - d.h) / 2 - ((lo : ℝ) - d.h) / 2) -
      2 * d.theta := by rw [hμ]; ring
  have lim := h.normal.limits_solve (τ := Fin d.n) (exZ_eq h'.pow) (powQ_eq h h'.pow) (T := c.T)
    (q := coefQ d) (row := fun t => ⟨_, hr t t.2⟩) (ex := fun t => exEq d (eqn c t))
    (K := invQ d c) (J := J) (P := P) (ζ := ζ) (C := C) (σ := σ) hZ he he' hμ' hμ₀ hg hQ hep₀ hep
    (fun t => hz _) (fun t => h₁ _) (fun t => h₂ _) ha (inverse h h' hr)
  simp only [hγ] at lim
  have hδ : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) *
      Real.exp (2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
        (d.d - bound d.nD d.eD : ℝ) / μ) / μ ≤ 3 * H / μ := by
    refine div_le_div_of_nonneg_right ?_ hμ₀.le
    rw [mul_comm 3 H]
    exact mul_le_mul hH p₁ (Real.exp_pos _).le hH₀
  refine (h.normal.start hZ he he' lim hb hμ' hμ₀ rfl (hδ.trans ?_) i).trans ?_
  · rw [div_le_div_iff₀ hμ₀ (by norm_num)]; linarith
  · refine mul_le_mul_of_nonneg_left ?_ (h.normal.weight i).le
    calc _ ≤ 2 * b * (3 * H / μ) := mul_le_mul_of_nonneg_left hδ (by linarith)
      _ = _ := by ring

/-- **A leading coefficient from an approximate value at `x = 1`.** The coefficient of
`x ^ a (log x) ^ k` in the component `i` of the solution, for `q = (i, 2 a + h, k)`. -/
theorem leading {κι : Type*} (h : Passed d) (h' : d.testPow c = true) {q : ℕ × ℕ × ℕ}
    (hq : d.testEq q = true) (hi : q.1 < d.n) {Z : ℝ → Fin d.n → ℝ} {J : Finset κι}
    {P : κι → ℝ × ℕ} {ζ : κι → ℝ} {C σ : ℝ} {γ : Fin d.n → ℝ} {b ε κ μ H : ℝ} {lo top : ℕ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) (hg : c.T ≤ d.g)
    (hz : ∀ᶠ x in 𝓝[>] 0, |Z x ⟨q.1, hi⟩ - ∑ j ∈ J, ζ j * term (P j) x| ≤ C * x ^ σ)
    (hμ : μ = d.k - d.r - d.p - ((top : ℝ) - lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : σ ≤ μ + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : σ ≤ c.T + ((lo : ℝ) - d.h) / 2 - 2 * d.theta) (ha : ((exEq d q).1 : ℝ) < σ)
    (hγ : ∀ i, |(d.mS 1 *ᵥ Z 1) i - γ i| ≤ d.rw' i * ε) (hb : ∀ i, |γ i| ≤ d.rw' i * b)
    (hb₀ : 0 ≤ b) (hε : 0 ≤ ε)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (b + ε) / μ ≤ κ) :
    |∑ j ∈ J with P j = (((exEq d q).1 : ℝ), (exEq d q).2), ζ j -
        (∑ j : Fin d.n, (d.eqz c q j : ℝ) * γ j) / facQ d c q| ≤
      (∑ j : Fin d.n, |(d.eqz c q j : ℝ)| * d.rw' j) / facQ d c q * (ε + κ) := by
  obtain ⟨E, ep, hep₀, hQ, hep⟩ := split_U h c.T
  obtain ⟨he, he'⟩ := ex_bounds hf
  have p₁ := rate_le hμ₀ hH hH'
  have hH₀ : 0 ≤ H := (rate_nonneg h).trans hH
  have hμ' : μ = d.k - d.r - d.p - (((top : ℝ) - d.h) / 2 - ((lo : ℝ) - d.h) / 2) -
      2 * d.theta := by rw [hμ]; ring
  have hF : (0 : ℝ) < facQ d c q := by
    have hM := (mL_eq h.nil fun i hi => (good (h.row i hi)).kap).1
    have hN := (pow_facts h').1
    have hf := q.2.2.factorial_pos
    rw [facQ]; push_cast; positivity
  have eq (j : Fin d.n) : (d.eqz c q j : ℝ) = facQ d c q * (Normal.equation (exZ d) (powQ d c)
      c.T (2 ^ d.sq) (coefQ d) ⟨q.1, hi⟩ (exEq d q) j : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (equation_eq h h' hq hi j)
    push_cast at this
    exact this
  have key := h.normal.leading_value (exZ_eq h') (powQ_eq h h') (T := c.T) (q := coefQ d)
    (E := fun x => E x ⟨q.1, hi⟩) (i₀ := ⟨q.1, hi⟩) (a := exEq d q) (J := J) (P := P) (ζ := ζ)
    (κ := κ) hZ he he' hμ' hμ₀ hg (fun x hx => hQ x hx _) hep₀ (fun x hx => hep x hx _) hz h₁ h₂ ha
    hγ hb (le_trans (by positivity) hκ) (by
      refine le_trans (div_le_div_of_nonneg_right ?_ hμ₀.le) hκ
      calc _ ≤ H * ((b + ε) * 3) := mul_le_mul hH (mul_le_mul_of_nonneg_left p₁ (by positivity))
            (by positivity) hH₀
        _ = _ := by ring)
  have e₁ : (∑ j : Fin d.n, (d.eqz c q j : ℝ) * γ j) / facQ d c q = ∑ j, (Normal.equation (exZ d)
      (powQ d c) c.T (2 ^ d.sq) (coefQ d) ⟨q.1, hi⟩ (exEq d q) j : ℝ) * γ j := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [eq]; field_simp
  have e₂ : (∑ j : Fin d.n, |(d.eqz c q j : ℝ)| * d.rw' j) / facQ d c q =
      ∑ j, |(Normal.equation (exZ d)
      (powQ d c) c.T (2 ^ d.sq) (coefQ d) ⟨q.1, hi⟩ (exEq d q) j : ℝ)| * d.rw' j := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [eq, abs_mul, abs_of_pos hF]; field_simp
  rw [e₁, e₂]
  exact key

/-- **The solution at `x = 1` from the coordinates.** The hypothesis `hP` compares the approximate
values `P` with `γ`. -/
theorem value_near (h : Passed d) {z P γ : Fin d.n → ℝ} {ε ε' : ℝ}
    (h₁ : ∀ i, |(d.mS 1 *ᵥ z) i - γ i| ≤ d.rw' i * ε)
    (hP : ∀ i, |(d.mS 1 *ᵥ P) i - γ i| ≤ d.rw' i * ε') (i : Fin d.n) :
    |z i - P i| ≤ d.rv i * ((1 - 1 / 2 ^ d.tG)⁻¹ * (ε + ε')) := by
  simpa only [one_mul] using h.normal.value h₁ hP i

/-- **The coordinates at `x = 1` from the solution.** -/
theorem coordinate_near {z P γ : Fin d.n → ℝ} {v w : Fin d.n → ℝ} {ε ε' η : ℝ}
    (hz : ∀ i, |z i - P i| ≤ v i * ε) (hP : ∀ i, |(d.mS 1 *ᵥ P) i - γ i| ≤ w i * ε')
    (hS : ∀ i, (∑ j, |d.mS 1 i j| * v j) * ε ≤ w i * η) (i : Fin d.n) :
    |(d.mS 1 *ᵥ z) i - γ i| ≤ w i * (η + ε') := by
  have h₁ : (d.mS 1 *ᵥ z) i - (d.mS 1 *ᵥ P) i = ∑ j, d.mS 1 i j * (z j - P j) := by
    simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, mul_sub]
  have h₂ := row_le (u := d.mS 1 i) hz
  rw [← h₁] at h₂
  have := abs_sub_le ((d.mS 1 *ᵥ z) i) ((d.mS 1 *ᵥ P) i) (γ i)
  linarith [hP i, hS i]

end
end Data
end QED.Quadrature.RegularEnd.Check
end
