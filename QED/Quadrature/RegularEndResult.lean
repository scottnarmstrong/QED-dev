/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite tests for the integrand at a regular singular end point

The rows of the integrand are given by packed polynomials with a common denominator. The tests
bound the remainder of the row in the coordinates of the normal form and give the order of its
pole.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix

/-- The integrand `x ^ (-rho) ∑ k, (log x) ^ k ∑ i, r k i Z i / (sig den)`. Each row `r k` is a
combination of `C` polynomial rows with real factors, which are not part of the data. The row with
the number `k` for the factor with the number `a` has the index `a K + k` in the lists. -/
structure RowData where
  /-- the power of `1 / x` in front -/
  rho : ℕ
  /-- twice the order of the pole of the row in the coordinates -/
  pole : ℕ
  /-- the number of powers of the logarithm -/
  K : ℕ
  /-- the number of real factors -/
  C : ℕ
  /-- the number of coefficients of the leading part -/
  T : ℕ
  /-- the order of the remainder -/
  g : ℕ
  /-- the width of the rows and of the denominator -/
  a : ℕ
  /-- the width of the leading part -/
  b : ℕ
  R : List (List Code)
  /-- the denominator, its first coefficient and the bound of the others -/
  D : Code
  d : ℕ
  nD : ℕ
  eD : ℕ
  /-- the common scale -/
  sig : ℕ
  /-- the leading part and the table of the bounds -/
  q : List (List Code)
  eQ : List (List ℕ)
  /-- the number of coefficients and the table of the bounds of the remainder -/
  nE : ℕ
  eE : List (List ℕ)
  /-- the leading part has the norm at most `2 ^ tQ`, the remainder at most `2 ^ (-tE)` -/
  tQ : ℕ
  tE : ℕ

namespace Data
noncomputable section

variable (d : Data) (ρ : RowData)

/-- The lowest index of a coefficient of the leading part. -/
def low (j : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 2 ρ.rho) d.h) 1) (Nat.add ρ.pole (nth 0 d.f j))) 2

/-- An entry of the leading part. -/
def lead (k j : ℕ) : Code := nth nil (nth [] ρ.q k) j

/-- The remainder of the row. -/
def four (k j : ℕ) : Num :=
  add (dot (ofCode ρ.a d.w) (ofCode d.u d.w) (nth [] ρ.R k) (nth [] d.U j))
    (neg (mul (ofCode ρ.a d.w ρ.D) (ofCode ρ.b d.w (lead ρ k j))))

/-- The test of the row for one entry. -/
def testFour (k j : ℕ) : Bool :=
  and (entry d.w ρ.g ρ.nE (e ρ.eE k j) (d.four ρ k j))
    (and (entry d.w (d.low ρ j) ρ.T (e ρ.eQ k j) (ofCode ρ.b d.w (lead ρ k j)))
      (Nat.ble (lead ρ k j).len ρ.T))

/-- The test of the constants of the row. -/
def testNorm : Bool :=
  and (and (entry d.w 1 ρ.nD ρ.eD (add (ofCode ρ.a d.w ρ.D) (neg (ofMono d.w ⟨0, ρ.d, 0⟩))))
      (and (Nat.ble (Nat.add (bound ρ.nD ρ.eD) 1) ρ.d) (Nat.ble 1 ρ.sig)))
    (all (fun k => and (Nat.ble (nth [] ρ.R k).length d.n)
      (and (Nat.ble (natSum (fun j => Nat.mul (bound ρ.T (e ρ.eQ k j)) (nth 0 d.wt j)) d.n)
          (Nat.mul (Nat.pow 2 ρ.tQ) ρ.sig))
        (Nat.ble (Nat.mul (Nat.pow 2 ρ.tE)
            (natSum (fun j => Nat.mul (bound ρ.nE (e ρ.eE k j)) (nth 0 d.wt j)) d.n))
          (Nat.mul ρ.sig (Nat.sub ρ.d (bound ρ.nD ρ.eD)))))) 0 (Nat.mul ρ.C ρ.K))

/-- The denominator of the row. -/
def denR (x : ℝ) : ℝ := aeval x (poly ρ.a ρ.D)
/-- The rows of the integrand. -/
def mR (k : ℕ) (x : ℝ) : Fin d.n → ℝ :=
  fun i => aeval x (poly ρ.a (nth nil (nth [] ρ.R k) i)) / (ρ.sig * denR ρ x)
/-- The coefficients of the leading part. -/
def mQ (k t : ℕ) : Fin d.n → ℝ := fun j =>
  ((poly ρ.b (lead ρ k j)).coeff t : ℝ) / (ρ.sig * (nth 0 d.tau j : ℕ))

/-- The polynomial of the remainder of the row. -/
def pFour (k j : ℕ) : ℤ[X] :=
  ∑ l ∈ range d.n, poly ρ.a (nth nil (nth [] ρ.R k) l) * poly d.u (nth nil (nth [] d.U j) l) +
    -(poly ρ.a ρ.D * poly ρ.b (lead ρ k j))

/-- The remainder of the row. -/
def mE (k : ℕ) (x : ℝ) : Fin d.n → ℝ := fun j =>
  (x ^ ρ.g)⁻¹ * (aeval x (d.pFour ρ k j) / (ρ.sig * denR ρ x * (nth 0 d.tau j : ℕ)))

/-- All tests of the row. -/
structure PassedRow (d : Data) (ρ : RowData) : Prop where
  four : ∀ k < ρ.C * ρ.K, ∀ j < d.n, d.testFour ρ k j = true
  norm : d.testNorm ρ = true

variable {d ρ}

theorem is_four (hw : 0 < d.w) {k j : ℕ} (h : (nth [] ρ.R k).length ≤ d.n) :
    Is d.w (d.four ρ k j) (d.pFour ρ k j) :=
  (is_dot (z := nil) (z' := nil) (code_nil _ _) (code_nil _ _) d.n _ _ _ _ h
    (fun _ _ => is_code hw ρ.a _) (fun _ _ => is_code hw d.u _)).add
      ((is_code hw _ _).mul (is_code hw _ _)).neg

theorem sum_coeff (a : ℕ) (c : Code) {T : ℕ} (h : c.len ≤ T) (x : ℝ) :
    ∑ t ∈ range T, ((poly a c).coeff t : ℝ) * x ^ t = aeval x (poly a c) := by
  have hd : (poly a c).natDegree < T + 1 := Nat.lt_succ_of_le
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_poly, ite_eq_right (by omega)])
  rw [aeval_eq_sum_range' hd, sum_range_succ, coeff_poly, ite_eq_right (by omega), zero_smul,
    add_zero]
  exact sum_congr rfl fun t _ => (zsmul_eq_mul _ _).symm

/-- The facts of `testNorm`. -/
theorem norm_facts (h : PassedRow d ρ) (hw : 0 < d.w) :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, (ρ.d - bound ρ.nD ρ.eD : ℝ) ≤ denR ρ x) ∧
      0 < (ρ.d - bound ρ.nD ρ.eD : ℝ) ∧ 0 < ρ.sig ∧ ∀ k < ρ.C * ρ.K, (nth [] ρ.R k).length ≤ d.n ∧
        ∑ j ∈ range d.n, bound ρ.T (e ρ.eQ k j) * nth 0 d.wt j ≤ 2 ^ ρ.tQ * ρ.sig ∧
          (2 : ℝ) ^ ρ.tE * (∑ j ∈ range d.n, bound ρ.nE (e ρ.eE k j) * nth 0 d.wt j : ℕ) ≤
            ρ.sig * (ρ.d - bound ρ.nD ρ.eD : ℝ) := by
  have h₀ := h.norm
  rw [testNorm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h₀
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := h₀
  have h₅ : bound ρ.nD ρ.eD + 1 ≤ ρ.d := Nat.le_of_ble_eq_true h₂
  have h₆ : (bound ρ.nD ρ.eD : ℝ) + 1 ≤ ρ.d := by exact_mod_cast h₅
  refine ⟨fun x hx => ?_, by linarith, Nat.le_of_ble_eq_true h₃, fun k hk => ?_⟩
  · have hx' : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have h₇ := entry_le (((is_code hw ρ.a ρ.D)).add (is_mono ⟨0, ρ.d, 0⟩).neg) h₁ hx'
    simp only [map_add, map_neg, aeval_C, pow_zero, mul_one, pow_one, Mono.c] at h₇
    have h₈ : |denR ρ x - ρ.d| ≤ bound ρ.nD ρ.eD := by
      refine le_trans (le_of_eq ?_) (h₇.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hx'))
      simp [denR, sub_eq_add_neg]
    linarith [(abs_le.mp h₈).1]
  · have h₇ := all_sound h₄ (Nat.zero_le k) (by simpa using hk)
    simp only [Bool.and_eq_true, natSum_eq] at h₇
    refine ⟨Nat.le_of_ble_eq_true h₇.1, Nat.le_of_ble_eq_true h₇.2.1, ?_⟩
    have h₈ : 2 ^ ρ.tE * ∑ j ∈ range d.n, bound ρ.nE (e ρ.eE k j) * nth 0 d.wt j ≤
        ρ.sig * (ρ.d - bound ρ.nD ρ.eD) := Nat.le_of_ble_eq_true h₇.2.2
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast h₈

theorem low_spec {j t : ℕ} (h : d.low ρ j ≤ t) :
    2 * ρ.rho + d.h ≤ 2 * t + ρ.pole + nth 0 d.f j := by
  have h₁ : (2 * ρ.rho + d.h + 1 - (ρ.pole + nth 0 d.f j)) / 2 ≤ t := h
  omega

end
end Data
end QED.Quadrature.RegularEnd.Check
end
