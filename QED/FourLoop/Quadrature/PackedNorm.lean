/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.IntSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute coefficient mass and its behaviour under integer convolution
-/

@[expose] public section
namespace QFT.IntSeries.Packed
section

def mass : List ℤ → ℤ
  | [] => 0
  | a::p => |a| + mass p

theorem nonneg (p : List ℤ) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [mass]; positivity

theorem subadditive (p q : List ℤ) : mass (plus p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [plus,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,mass]
    | cons b q =>
      rw [plus,mass,mass,mass]
      linarith [abs_add_le a b, ih q]

theorem homogeneous (a : ℤ) (p : List ℤ) : mass (p.map (a * ·)) = |a| * mass p := by
  induction p with
  | nil => simp [mass]
  | cons b p ih =>
    simp only [List.map_cons,mass,ih,abs_mul]
    ring

theorem submultiplicative (p q : List ℤ) : mass (times p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [times,mass]
  | cons a p ih =>
    rw [times,mass,add_mul]
    refine (subadditive _ _).trans ?_
    rw [homogeneous,mass,abs_zero,zero_add]
    exact add_le_add le_rfl ih

theorem mass_power (p : List ℤ) (j : ℕ) : mass (power p j) ≤ mass p ^ j := by
  induction j with
  | zero => simp [mass,power]
  | succ j ih =>
    rw [power,pow_succ']
    exact (submultiplicative _ _).trans (mul_le_mul_of_nonneg_left ih (nonneg _))

def bound (p q : List ℤ) (n : ℕ) := max (mass p) (mass q) ^ n

theorem mass_bound (p q : List ℤ) {n j : ℕ} (hj : j ≤ n) :
    mass (times (power p (n-j)) (power q j)) ≤ bound p q n := by
  refine (submultiplicative _ _).trans ?_
  have hp := (mass_power p (n-j)).trans (pow_le_pow_left₀
    (nonneg _) (le_max_left _ (mass q)) (n-j))
  have hq := (mass_power q j).trans (pow_le_pow_left₀ (nonneg _) (le_max_right (mass p) _) j)
  refine (mul_le_mul hp hq (nonneg _) ((nonneg _).trans hp)).trans_eq ?_
  rw [←pow_add,Nat.sub_add_cancel hj,bound]

end
end QFT.IntSeries.Packed
end
