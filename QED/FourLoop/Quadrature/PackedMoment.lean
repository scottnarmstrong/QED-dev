/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PackedCode
public import QED.FourLoop.Quadrature.IntMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact weighted moments by unpacking only as far as needed
-/

@[expose] public section
namespace QFT.IntSeries.Packed
section

def dot (c d : ℤ) (k : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | t+1, j, z => first c z * (d / ((j+1:ℕ):ℤ)^(k+1)) +
      dot c d k t (j+1) (rest c z)

theorem decode {p : List ℤ} {c d : ℤ} {t : ℕ} (j k : ℕ)
    (hm : mass p ≤ c) (hl : p.length ≤ t) :
    dot c d k t j (pack c p) = weighted d k j p := by
  induction t generalizing j p with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    rfl
  | succ t ih =>
    cases p with
    | nil =>
      have hr := read (a := 0) (c := c) (z := 0) (by simpa only [abs_zero,mass] using hm)
      simp only [mul_zero,add_zero] at hr
      rw [dot,pack,hr.1,hr.2,zero_mul,zero_add]
      exact ih (j+1) hm (by simp)
    | cons a p =>
      rw [mass] at hm
      rw [List.length_cons] at hl
      have hp := nonneg p
      obtain ⟨ha,hb⟩ := read (a := a) (c := c) (z := pack c p) (by omega)
      rw [dot,pack,ha,hb,weighted,ih (j+1) (by linarith [abs_nonneg a]) (by omega)]

def product (p q : List ℤ) (n k t j : ℕ) (d : ℤ) : ℤ :=
  let c := bound p q n
  dot c d k t j (pack c p ^ (n-k) * pack c q ^ k)

theorem exact_product (p q : List ℤ) {n k t : ℕ} (j : ℕ) (d : ℤ) (hk : k ≤ n)
    (hl : (times (power p (n-k)) (power q k)).length ≤ t) :
    product p q n k t j d = weighted d k j (times (power p (n-k)) (power q k)) := by
  have h := decode (d := d) j k (mass_bound p q hk) hl
  rw [pack_times,pack_power,pack_power] at h
  exact h

end
end QFT.IntSeries.Packed
end
