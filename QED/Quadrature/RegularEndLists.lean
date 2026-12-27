/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndIntegral
public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The data at a regular singular end point and a given system

A linear system with polynomial coefficients is given by lists of integers. The tests `testSystem`
and `testList` compare the packed data at a singular end point with such lists. The lists `flip`
and `shift` are those for the variables `x = T / t` and `x = m t - A`.
-/

@[expose] public section
namespace QED.Quadrature.Residual
noncomputable section

/-- The first list is `u / g` times the second one. Missing entries are zero. -/
def same (g : ℕ) (u : ℤ) (l' l : List ℤ) : Bool :=
  (List.range (max l'.length l.length)).all fun i =>
    Int.beq' (Int.mul (Int.ofNat g) (l'.getD i 0)) (Int.mul u (l.getD i 0))

theorem lval_range (X : ℝ) : ∀ (l : List ℤ) (n : ℕ), l.length ≤ n →
    lval l X = ∑ i ∈ Finset.range n, (l.getD i 0 : ℝ) * X ^ i
  | [], n, _ => by simp
  | c :: l, 0, h => by simp at h
  | c :: l, n + 1, h => by
    rw [Finset.sum_range_succ', lval_cons, lval_range X l n (by simpa using h), Finset.mul_sum,
      add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem same_sound {g : ℕ} {u : ℤ} {l' l : List ℤ} (h : same g u l' l = true) (X : ℝ) :
    g * lval l' X = u * lval l X := by
  rw [lval_range X l' _ (le_max_left _ l.length), lval_range X l _ (le_max_right l'.length _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h₁ : (g : ℤ) * l'.getD i 0 = u * l.getD i 0 := by
    simpa using List.all_eq_true.mp h i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have h₂ : (g : ℝ) * l'.getD i 0 = u * l.getD i 0 := by exact_mod_cast h₁
  rw [← mul_assoc, h₂, mul_assoc]

/-- The list `l` with `c` times every entry. -/
def scaled (c : ℤ) (l : List ℤ) : List ℤ := l.map fun a => Int.mul c a

theorem lval_scaled (c : ℤ) (X : ℝ) (l : List ℤ) : lval (scaled c l) X = c * lval l X := by
  induction l with
  | nil => simp [scaled]
  | cons a l ih =>
    have h : scaled c (a :: l) = (c * a) :: scaled c l := rfl
    rw [h, lval_cons, ih, lval_cons]; push_cast; ring

theorem lval_append' (X : ℝ) (l' : List ℤ) : ∀ l : List ℤ,
    lval (l ++ l') X = lval l X + X ^ l.length * lval l' X
  | [] => by simp
  | a :: l => by
    rw [List.cons_append, lval_cons, lval_append' X l' l, lval_cons, List.length_cons, pow_succ]
    ring

/-- The sum of two lists. The shorter one is continued by zeros. -/
def plus (l : List ℤ) : List ℤ → List ℤ :=
  List.rec (fun l' => l') (fun a l ih l' =>
    List.rec (a :: l) (fun c l' _ => Int.add a c :: ih l') l') l

theorem lval_plus (X : ℝ) : ∀ l l' : List ℤ, lval (plus l l') X = lval l X + lval l' X
  | [], l' => by simp [plus]
  | a :: l, [] => by simp [plus]
  | a :: l, c :: l' => by
    have h : plus (a :: l) (c :: l') = (a + c) :: plus l l' := rfl
    rw [h, lval_cons, lval_plus X l l', lval_cons, lval_cons]; push_cast; ring

/-- The product of two lists as polynomials. -/
def times (l l' : List ℤ) : List ℤ :=
  List.rec [] (fun c _ ih => plus (scaled c l') (0 :: ih)) l

theorem lval_times (X : ℝ) (l l' : List ℤ) : lval (times l l') X = lval l X * lval l' X := by
  induction l with
  | nil => simp [times]
  | cons c l ih =>
    have h : times (c :: l) l' = plus (scaled c l') (0 :: times l l') := rfl
    rw [h, lval_plus, lval_scaled, lval_cons, ih, lval_cons]; push_cast; ring

/-- Two quotients of lists agree up to the factor `u`. -/
theorem quotient_sound {u : ℤ} {n D m L : List ℤ}
    (h : same 1 u (times n L) (times m D) = true) {X : ℝ} (hD : lval D X ≠ 0)
    (hL : lval L X ≠ 0) : lval n X / lval D X = u * (lval m X / lval L X) := by
  have h₁ := same_sound h X
  rw [lval_times, lval_times] at h₁
  rw [mul_div_assoc', div_eq_div_iff hD hL]
  push_cast at h₁
  linear_combination h₁

/-- The coefficients of `x ^ (n - 1) p (T / x)`, for the list of the `n` coefficients of `p`. -/
def flip (T : ℤ) (l : List ℤ) : List ℤ :=
  List.rec [] (fun c _ ih => scaled T ih ++ [c]) l

theorem flip_length (T : ℤ) (l : List ℤ) : (flip T l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h : flip T (c :: l) = scaled T (flip T l) ++ [c] := rfl
    rw [h, List.length_append, scaled, List.length_map, ih]; rfl

theorem lval_flip (T : ℤ) {x : ℝ} (hx : x ≠ 0) (l : List ℤ) :
    x * lval (flip T l) x = x ^ l.length * lval l (T / x) := by
  induction l with
  | nil => simp [flip]
  | cons c l ih =>
    have h : flip T (c :: l) = scaled T (flip T l) ++ [c] := rfl
    rw [h, lval_append', lval_scaled, scaled, List.length_map, flip_length, lval_cons, lval_cons,
      lval_nil, List.length_cons, pow_succ]
    have e : x * (T * lval (flip T l) x + x ^ l.length * (c + x * 0)) =
        T * (x * lval (flip T l) x) + x * x ^ l.length * c := by ring
    rw [e, ih]
    field_simp
    ring

/-- The list with `k` zeros in front. -/
def raised (k : ℕ) (l : List ℤ) : List ℤ := List.replicate k 0 ++ l

theorem lval_raised (k : ℕ) (X : ℝ) (l : List ℤ) : lval (raised k l) X = X ^ k * lval l X := by
  have h : lval (List.replicate k 0) X = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, lval_cons, ih]; simp
  rw [raised, lval_append', h, List.length_replicate, zero_add]

end
end QED.Quadrature.Residual

namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
namespace Data
noncomputable section

variable {d : Data} {ρ : RowData}

variable (d) in
/-- The system of the data is `x ^ (-r)` times the numerators `M` over the denominator `L`. -/
def testSystem (L : List ℤ) (M : ℕ → ℕ → List ℤ) : Bool :=
  (List.range d.n).all fun i => (List.range d.n).all fun j =>
    same 1 1 (times (coefs d.b (nth nil (nth [] d.N j) i).code (nth nil (nth [] d.N j) i).len 0) L)
      (times (M i j) (coefs d.b d.D.code d.D.len 0))

variable (d ρ) in
/-- The row of the data is the numerators `M` over the denominator `L`. -/
def testList (L : List ℤ) (M : ℕ → List ℤ) : Bool :=
  and (and (Nat.beq ρ.K 1) (Nat.beq ρ.C 1))
    ((List.range d.n).all fun i =>
      same 1 (Int.ofNat ρ.sig) (times (coefs ρ.a (nth nil (nth [] ρ.R 0) i).code
        (nth nil (nth [] ρ.R 0) i).len 0) L) (times (M i) (coefs ρ.a ρ.D.code ρ.D.len 0)))

theorem aeval_lval (a : ℕ) (c : Code) (x : ℝ) :
    aeval x (poly a c) = lval (coefs a c.code c.len 0) x := by
  rw [← val_eq_lval, Residual.val]; simp

/-- **The matrix of the data is the given one.** -/
theorem system_eq (hd : Passed d) {L : List ℤ} {M : ℕ → ℕ → List ℤ}
    (h : d.testSystem L M = true) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hL : lval L x ≠ 0)
    (i j : Fin d.n) : d.mA x i j = lval (M i j) x / (x ^ d.r * lval L x) := by
  have e₁ := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr i.2)) j
    (List.mem_range.mpr j.2)
  have e₂ : d.den x ≠ 0 := abs_pos.mp (hd.normal.de_pos.trans_le (hd.normal.bound_D x hx))
  rw [den, aeval_lval] at e₂
  have e₃ := quotient_sound e₁ e₂ hL
  rw [mA, Matrix.smul_apply, smul_eq_mul, mN, of_apply, den, aeval_lval, aeval_lval, mul_inv,
    mul_right_comm, ← div_eq_inv_mul, e₃, mul_comm (x ^ d.r), ← div_div]
  push_cast; ring

/-- **The row of the data is the given one.** -/
theorem list_eq (hd : Passed d) (hr : PassedRow d ρ) {L : List ℤ} {M : ℕ → List ℤ}
    (h : d.testList ρ L M = true) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hL : lval L x ≠ 0)
    (i : Fin d.n) : total ρ.rho ρ.K (d.fullR ρ (fun _ => 1) fun _ _ => 0) x i =
      x ^ (-(ρ.rho : ℝ)) * (lval (M i) x / lval L x) := by
  obtain ⟨hD, hD₀, hσ, -⟩ := norm_facts hr hd.width
  simp only [testList, Bool.and_eq_true] at h
  obtain ⟨⟨hK, hC⟩, h₄⟩ := h
  have hK : ρ.K = 1 := Nat.eq_of_beq_eq_true hK
  have hC : ρ.C = 1 := Nat.eq_of_beq_eq_true hC
  have hσ' : (ρ.sig : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have e₂ : denR ρ x ≠ 0 := (hD₀.trans_le (hD x hx)).ne'
  rw [denR, aeval_lval] at e₂
  have e₃ := quotient_sound (List.all_eq_true.mp h₄ i (List.mem_range.mpr i.2)) e₂ hL
  have e₆ : total ρ.rho ρ.K (d.fullR ρ (fun _ => 1) fun _ _ => 0) x i =
      x ^ (-(ρ.rho : ℝ)) * d.mR ρ 0 x i := by
    simp [total, fullR, hK, hC]
  have e₇ : ((Int.ofNat ρ.sig : ℤ) : ℝ) = ρ.sig := by simp
  rw [e₇] at e₃
  rw [e₆, mR, denR, aeval_lval, aeval_lval, mul_comm (ρ.sig : ℝ), ← div_div, e₃,
    mul_div_cancel_left₀ _ hσ']

end
end Data
end QED.Quadrature.RegularEnd.Check
end
