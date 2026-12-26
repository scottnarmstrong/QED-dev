/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smaller common denominator for moments through degree 319
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

/-- It suffices to verify divisibility. Minimality is irrelevant. -/
def L : ℤ := 85399328107677691294708007846681129019458037832075373899027306021179027537042822352038761526755772257061185320906491084795169236814806048000

def M : ℤ := L^3
theorem Mpos : 0 < (M:ℝ) := by rw [M,Int.cast_pow];exact pow_pos (by norm_num [L]) _

def allDiv : ℕ → Bool
  | 0 => true
  | j+1 => allDiv j && decide (((j+1:ℕ):ℤ) ∣ L)

theorem divisors : allDiv 320 = true := by decide +kernel

theorem checkDiv {n : ℕ} (h : allDiv n = true) {i : ℕ} (hi : i+1 ≤ n) :
    ((i+1:ℕ):ℤ) ∣ L := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allDiv,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hc : i = n
    · exact hc ▸ h.2
    exact ih h.1 (by omega)

theorem ratio {j k : ℕ} (hj : j+1 ≤ 320) (hk : k ≤ 2) :
    ((M / ((j+1:ℕ):ℤ)^(k+1):ℤ):ℝ) = (M:ℝ) / ((j:ℝ)+1)^(k+1) := by
  have h : ((j+1:ℕ):ℤ)^(k+1) ∣ M :=
    dvd_trans (pow_dvd_pow_of_dvd (checkDiv divisors hj) (k+1))
      (pow_dvd_pow L (by omega : k+1 ≤ 3))
  rw [eq_div_iff (by positivity)]
  have he := congrArg (Int.cast (R := ℝ)) (Int.ediv_mul_cancel h)
  push_cast at he ⊢
  exact he

theorem divided {k j : ℕ} (p : List ℤ) (hj : j+p.length ≤ 320) (hk : k ≤ 2) :
    (∫ s in Ioi (0:ℝ), term p k j s) = (k.factorial:ℝ) * weighted M k j p / M := by
  induction p generalizing j with
  | nil => simp [term,ev,weighted]
  | cons a p ih =>
    have ht : 0 < (j:ℝ)+1 := by positivity
    rw [List.length_cons] at hj
    have h0 := Mpos
    rw [term_cons,integral_add ((FiveMass.gamma_finite k ht).const_mul _) (term_int _ _ _),
      integral_const_mul,FiveMass.gamma_power k ht,ih (j := j+1) (by omega),
      weighted,Int.cast_add,Int.cast_mul,ratio (by omega) hk]
    field_simp

end
end QFT.Corner
end
