/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.IntSeries
public import QED.FourLoop.Quadrature.BesselTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact integration of integer polynomials against powers of the logarithm -/

@[expose] public section
open MeasureTheory Set Real
namespace QFT.IntSeries

/-- The common denominator is chosen once for the desired degrees. -/
def common (M K : ℕ) : ℤ := (M.factorial:ℤ) ^ (K+1)

def weighted (D : ℤ) (k : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, a::p => a * (D / ((j+1:ℕ):ℤ)^(k+1)) + weighted D k (j+1) p

noncomputable def term (p : List ℤ) (k j : ℕ) (s : ℝ) :=
  s^k * exp (-(((j:ℝ)+1)*s)) * ev p (exp (-s))

theorem term_cons (p : List ℤ) (a : ℤ) (k j : ℕ) :
    term (a::p) k j =
    (fun s => (a:ℝ) * (s^k * exp (-(((j:ℝ)+1)*s))) + term p k (j+1) s) := by
  funext s
  simp only [term,ev,Nat.cast_add,Nat.cast_one]
  rw [show -(((j:ℝ)+1+1)*s) = -(((j:ℝ)+1)*s) + -s by ring,exp_add]
  ring

theorem term_int (p : List ℤ) (k j : ℕ) : IntegrableOn (term p k j) (Ioi 0) := by
  induction p generalizing j with
  | nil => unfold term; simp [ev]
  | cons a p ih =>
    rw [term_cons]
    exact ((FiveMass.gamma_finite k (by positivity : (0:ℝ) < j+1)).const_mul _).add (ih (j+1))

theorem common_pos (M K : ℕ) : 0 < (common M K:ℝ) := by rw [common]; positivity

theorem exact_factor {M K j k : ℕ} (hj : j+1 ≤ M) (hk : k ≤ K) :
    ((common M K / ((j+1:ℕ):ℤ)^(k+1):ℤ):ℝ) = (common M K:ℝ) / ((j:ℝ)+1)^(k+1) := by
  have h : ((j+1:ℕ):ℤ)^(k+1) ∣ common M K := by
    refine dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (by positivity) hj)) (k+1)) ?_
    exact pow_dvd_pow _ (Nat.add_le_add_right hk 1)
  rw [eq_div_iff (by positivity)]
  have he := congrArg (Int.cast (R := ℝ)) (Int.ediv_mul_cancel h)
  push_cast at he ⊢
  exact he

theorem term_exact {M K k j : ℕ} (p : List ℤ) (hj : j+p.length ≤ M) (hk : k ≤ K) :
    (∫ s in Ioi (0:ℝ), term p k j s) =
      (k.factorial:ℝ) * weighted (common M K) k j p / common M K := by
  induction p generalizing j with
  | nil => simp [term,ev,weighted]
  | cons a p ih =>
    have ht : 0 < (j:ℝ)+1 := by positivity
    rw [List.length_cons] at hj
    have h0 := common_pos M K
    rw [term_cons,integral_add ((FiveMass.gamma_finite k ht).const_mul _) (term_int _ _ _),
      integral_const_mul,FiveMass.gamma_power k ht,ih (j := j+1) (by omega),
      weighted,Int.cast_add,Int.cast_mul,exact_factor (by omega) hk]
    field_simp

end QFT.IntSeries
end
