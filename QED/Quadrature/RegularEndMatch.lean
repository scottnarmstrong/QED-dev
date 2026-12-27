/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndNum
public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed polynomials in the scaled variable and lists of integers

The data at a regular singular end point are polynomials in `y = 2 ^ s u`, a system is given by
lists of integer coefficients in `u`. `agree` compares a packed polynomial with a list, coefficient
by coefficient, up to a common factor; `agree_eval` is the equality of the values.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open QED.Quadrature.Residual Polynomial Finset

noncomputable section

/-- The coefficients with indices `k, k + 1, ...` of the packed polynomial `⟨n, X⟩`, multiplied by
`g 2 ^ (s k)`, are the entries of the list multiplied by `v`. -/
def agreeFrom (a g v s X n : ℕ) (l : List ℤ) : ℕ → Bool :=
  List.rec (fun k => Nat.ble n k) (fun z _ ih k => and
    (Nat.rec (Nat.beq z.natAbs 0) (fun _ _ => Nat.beq
      (Nat.add (Nat.mul (Nat.mul g (digit a X k)) (Nat.pow 2 (Nat.mul s k)))
        (Nat.mul v (Int.toNat (Int.neg z))))
      (Nat.add (Nat.mul (Nat.mul g (half a)) (Nat.pow 2 (Nat.mul s k)))
        (Nat.mul v (Int.toNat z)))) (Nat.sub n k))
    (ih (Nat.succ k))) l

/-- The first `q` entries of the list vanish, and the others agree with the packed polynomial. -/
def agree (a g v s : ℕ) (c : Code) (l : List ℤ) (q : ℕ) : Bool :=
  and ((l.take q).all fun z => Nat.beq z.natAbs 0) (agreeFrom a g v s c.code c.len (l.drop q) 0)

theorem agreeFrom_eval {a g v s : ℕ} {c : Code} {u y : ℝ} (hy : y = 2 ^ s * u) :
    ∀ (l : List ℤ) (k : ℕ), agreeFrom a g v s c.code c.len l k = true →
      (v : ℝ) * (u ^ k * lval l u) = g * ∑ i ∈ Ico k c.len, (coef a c i : ℝ) * y ^ i
  | [], k, h => by
    have h' : c.len ≤ k := Nat.le_of_ble_eq_true h
    rw [Ico_eq_empty_of_le h']; simp
  | z :: l, k, h => by
    have h₀ : (Nat.rec (Nat.beq z.natAbs 0) (fun _ _ => Nat.beq
      (Nat.add (Nat.mul (Nat.mul g (digit a c.code k)) (Nat.pow 2 (Nat.mul s k)))
        (Nat.mul v (Int.toNat (Int.neg z))))
      (Nat.add (Nat.mul (Nat.mul g (half a)) (Nat.pow 2 (Nat.mul s k)))
        (Nat.mul v (Int.toNat z)))) (Nat.sub c.len k) : Bool) = true ∧
        agreeFrom a g v s c.code c.len l (k + 1) = true := by
      rw [← Bool.and_eq_true]; exact h
    have ih := agreeFrom_eval hy l (k + 1) h₀.2
    rw [lval_cons]
    rcases Nat.lt_or_ge k c.len with hk | hk
    · obtain ⟨m, hm⟩ : ∃ m, Nat.sub c.len k = m + 1 :=
        ⟨c.len - k - 1, by change c.len - k = _; omega⟩
      have h₁ := h₀.1
      rw [hm] at h₁
      have h₂ : g * digit a c.code k * 2 ^ (s * k) + v * (-z).toNat =
          g * half a * 2 ^ (s * k) + v * z.toNat := Nat.eq_of_beq_eq_true h₁
      have h₃ : (g : ℝ) * digit a c.code k * 2 ^ (s * k) + v * ((-z).toNat : ℕ) =
          g * half a * 2 ^ (s * k) + v * (z.toNat : ℕ) := by exact_mod_cast h₂
      have h₄ : (z : ℝ) = (z.toNat : ℕ) - ((-z).toNat : ℕ) := by
        exact_mod_cast (Int.toNat_sub_toNat_neg z).symm
      have h₅ : (coef a c k : ℝ) = (digit a c.code k : ℕ) - (half a : ℕ) := by
        rw [coef]; push_cast; rfl
      have h₆ : y ^ k = 2 ^ (s * k) * u ^ k := by rw [hy, mul_pow, ← pow_mul]
      rw [sum_eq_sum_Ico_succ_bot hk, h₅, h₆, h₄]
      rw [pow_succ] at ih
      linear_combination ih - u ^ k * h₃
    · have h₁ : Nat.sub c.len k = 0 := Nat.sub_eq_zero_of_le hk
      have h₂ := h₀.1
      rw [h₁] at h₂
      have h₃ : z = 0 := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h₂)
      rw [Ico_eq_empty_of_le hk]
      rw [Ico_eq_empty_of_le (by omega)] at ih
      rw [h₃, sum_empty, mul_zero]
      rw [sum_empty, mul_zero] at ih
      push_cast
      linear_combination ih

/-- **Equal values from equal coefficients.** -/
theorem agree_eval {a g v s : ℕ} {c : Code} {l : List ℤ} {q : ℕ}
    (h : agree a g v s c l q = true) {u y : ℝ} (hy : y = 2 ^ s * u) :
    (v : ℝ) * lval l u = g * (u ^ q * aeval y (poly a c)) := by
  rw [agree, Bool.and_eq_true] at h
  have h₁ := agreeFrom_eval hy _ 0 h.2
  have h₂ : ∀ (l : List ℤ) (q : ℕ), ((l.take q).all fun z => Nat.beq z.natAbs 0) = true →
      lval l u = u ^ q * lval (l.drop q) u := by
    intro l
    induction l with
    | nil => intro q _; simp
    | cons z l ih =>
      intro q h
      cases q with
      | zero => simp
      | succ q =>
        rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
        have h₃ : z = 0 := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h.1)
        rw [lval_cons, List.drop_succ_cons, ih q h.2, h₃, pow_succ]
        push_cast; ring
  have h₃ : aeval y (poly a c) = ∑ i ∈ Ico 0 c.len, (coef a c i : ℝ) * y ^ i := by
    rw [poly, map_sum, Nat.Ico_zero_eq_range]
    exact sum_congr rfl fun i _ => by simp
  rw [h₂ l q h.1, h₃]
  rw [pow_zero, one_mul] at h₁
  linear_combination (u ^ q) * h₁

end
end QED.Quadrature.RegularEnd.Check
end
