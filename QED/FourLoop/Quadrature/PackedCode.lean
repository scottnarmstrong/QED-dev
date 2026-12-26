/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PackedNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker substitution with balanced signed digits
-/

@[expose] public section
namespace QFT.IntSeries.Packed
section

def base (c : ℤ) := 2*c+1
def pack (c : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + base c * pack c p

theorem pack_plus (c : ℤ) (p q : List ℤ) : pack c (plus p q) = pack c p + pack c q := by
  induction p generalizing q with
  | nil => simp [plus,pack]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,pack]
    | cons b q =>
      rw [plus,pack,pack,pack,ih]
      ring

theorem pack_scale (c a : ℤ) (p : List ℤ) : pack c (p.map (a * ·)) = a * pack c p := by
  induction p with
  | nil => simp [pack]
  | cons b p ih =>
    simp only [List.map_cons,pack,ih]
    ring

theorem pack_times (c : ℤ) (p q : List ℤ) : pack c (times p q) = pack c p * pack c q := by
  induction p with
  | nil => simp [times,pack]
  | cons a p ih =>
    rw [times,pack_plus,pack_scale,pack,ih,pack]
    ring

theorem pack_power (c : ℤ) (p : List ℤ) (j : ℕ) : pack c (power p j) = pack c p ^ j := by
  induction j with
  | zero => simp [power,pack]
  | succ j ih => rw [power,pack_times,ih,pow_succ']

def first (c z : ℤ) := (z+c) % base c - c
def rest (c z : ℤ) := (z+c) / base c

theorem read {a c z : ℤ} (h : |a| ≤ c) :
    first c (a + base c * z) = a ∧ rest c (a + base c * z) = z := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hp : 0 ≤ a+c := by omega
  have hq : a+c < base c := by unfold base; omega
  have hc : base c ≠ 0 := by omega
  rw [first,rest,show a+base c*z+c = a+c+base c*z by ring, Int.add_mul_emod_self_left,
    Int.add_mul_ediv_left _ _ hc,Int.emod_eq_of_lt hp hq,Int.ediv_eq_zero_of_lt hp hq]
  simp

end
end QFT.IntSeries.Packed
end
