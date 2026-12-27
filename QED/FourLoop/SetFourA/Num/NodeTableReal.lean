/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeForm
public import QED.FourLoop.SetFourA.Num.NodeTableData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polynomials of the table, grouped by the powers of `h`

`lanePoly k` is the polynomial with the number `k = 25 i + 5 j + e < 150` of the table: the row `i`,
the column `j`, and the power `t ^ e` of the scale; it is empty if this power does not occur.
`lanePoly_eq` writes its value as the difference of two sums with nonnegative terms,
`positivePart` and `negativePart`, whose coefficients are the numbers of `NodeTableData`.
That these numbers belong to the table is one test in the kernel (`coefficients_test`).
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeTable
open Finset NodeForm

/-- The polynomials of the table in the order of rows, columns and powers of the scale. -/
def lanePolys : List Terms :=
  (List.finRange 6).flatMap fun i => (List.finRange 5).flatMap fun j =>
    (List.range 5).map fun e => if e ≤ topPower i j then (table i j).getD (topPower i j - e) []
      else []

/-- The polynomial with the number `k`. -/
def lanePoly (k : ℕ) : Terms := lanePolys.getD k []

/-- The terms with the power `h ^ b`, split by the sign of the coefficient. -/
def splitTerms (p : Terms) (b : ℕ) : Split :=
  ((p.filter fun t => t.2.1 = b ∧ 0 ≤ t.2.2).map fun t => (t.1, t.2.2.toNat),
    (p.filter fun t => t.2.1 = b ∧ t.2.2 < 0).map fun t => (t.1, (-t.2.2).toNat))

/-- The coefficients of `h ^ b` in the polynomial with the number `k`. -/
def split (b k : ℕ) : Split := (coefficients.getD b []).getD (149 - k) ([], [])

/-- The sum of the coefficients. -/
def size (l : List (ℕ × ℕ)) : ℕ := (l.map fun t => t.2).sum

/-- The test of one polynomial and one power of `h`. -/
def entryOk (k b : ℕ) : Bool :=
  decide (splitTerms (lanePoly k) b = split b k) &&
    ((split b k).1.all (fun t => Nat.blt t.1 17) &&
      ((split b k).2.all (fun t => Nat.blt t.1 17) &&
        Nat.ble (size (split b k).1 + size (split b k).2) (2 ^ 21)))

/-- The test of one polynomial. -/
def polyOk (k : ℕ) : Bool :=
  (lanePoly k).all (fun t => Nat.blt t.2.1 12) && (List.range 12).all (entryOk k)

/-- The lengths are right, and all polynomials pass. -/
theorem coefficients_test : (Nat.beq lanePolys.length 150 && (Nat.beq coefficients.length 12 &&
    (coefficients.all (fun l => Nat.beq l.length 150) && (List.range 150).all polyOk))) = true := by
  decide +kernel

/-- **The coefficients are those of the table**, and they have a common bound. -/
theorem entry_ok {k b : ℕ} (hk : k < 150) (hb : b < 12) : splitTerms (lanePoly k) b = split b k ∧
    (∀ t ∈ (split b k).1, t.1 < 17) ∧ (∀ t ∈ (split b k).2, t.1 < 17) ∧
      size (split b k).1 + size (split b k).2 ≤ 2 ^ 21 := by
  have h := coefficients_test
  simp only [Bool.and_eq_true] at h
  have h₁ := List.all_eq_true.mp h.2.2.2 k (List.mem_range.mpr hk)
  rw [polyOk, Bool.and_eq_true] at h₁
  have h₂ := List.all_eq_true.mp h₁.2 b (List.mem_range.mpr hb)
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₂
  exact ⟨h₂.1, fun t ht => Nat.le_of_ble_eq_true (h₂.2.1 t ht),
    fun t ht => Nat.le_of_ble_eq_true (h₂.2.2.1 t ht), Nat.le_of_ble_eq_true h₂.2.2.2⟩

/-- The powers of `h` are below `12`. -/
theorem power_lt {k : ℕ} (hk : k < 150) : ∀ t ∈ lanePoly k, t.2.1 < 12 := by
  have h := coefficients_test
  simp only [Bool.and_eq_true] at h
  have h₁ := List.all_eq_true.mp h.2.2.2 k (List.mem_range.mpr hk)
  rw [polyOk, Bool.and_eq_true] at h₁
  exact fun t ht => Nat.le_of_ble_eq_true (List.all_eq_true.mp h₁.1 t ht)

/-- The value of a list of terms. -/
noncomputable def value (l : List (ℕ × ℕ)) (r : ℝ) : ℝ := (l.map fun t => (t.2 : ℝ) * r ^ t.1).sum

/-- The terms with positive coefficients. -/
noncomputable def positivePart (k : ℕ) (r h : ℝ) : ℝ :=
  ∑ b ∈ range 12, h ^ b * value (split b k).1 r

/-- The terms with negative coefficients, with the opposite sign. -/
noncomputable def negativePart (k : ℕ) (r h : ℝ) : ℝ :=
  ∑ b ∈ range 12, h ^ b * value (split b k).2 r

theorem evalTerms_split (r h : ℝ) : ∀ p : Terms, (∀ t ∈ p, t.2.1 < 12) → evalTerms p r h =
    ∑ b ∈ range 12, h ^ b * (value (splitTerms p b).1 r - value (splitTerms p b).2 r)
  | [], _ => by simp [evalTerms, splitTerms, value]
  | t :: p, hp => by
    have ih := evalTerms_split r h p fun s hs => hp s (List.mem_cons_of_mem t hs)
    have ht := hp t List.mem_cons_self
    have e : evalTerms (t :: p) r h = t.2.2 * r ^ t.1 * h ^ t.2.1 + evalTerms p r h := by
      rw [evalTerms, List.map_cons, List.sum_cons]; rfl
    have key (b : ℕ) : value (splitTerms (t :: p) b).1 r - value (splitTerms (t :: p) b).2 r =
        (if b = t.2.1 then (t.2.2 : ℝ) * r ^ t.1 else 0) +
          (value (splitTerms p b).1 r - value (splitTerms p b).2 r) := by
      by_cases hb : b = t.2.1
      · subst hb
        rcases le_or_gt 0 t.2.2 with hc | hc
        · have hc' : ¬ t.2.2 < 0 := not_lt.mpr hc
          have hn : ((t.2.2.toNat : ℕ) : ℝ) = t.2.2 := by exact_mod_cast Int.toNat_of_nonneg hc
          simp [splitTerms, value, hc, hc', hn]
          ring
        · have hc' : ¬ 0 ≤ t.2.2 := not_le.mpr hc
          have hn : (((-t.2.2).toNat : ℕ) : ℝ) = -t.2.2 := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -t.2.2)
          simp [splitTerms, value, hc, hc', hn]
          ring
      · have hb' : ¬ t.2.1 = b := fun h => hb h.symm
        simp [splitTerms, value, hb, hb']
    simp only [key, mul_add, sum_add_distrib]
    rw [e, ih, add_left_inj, sum_eq_single_of_mem t.2.1 (mem_range.mpr ht) fun b _ hb => by
      rw [ite_eq_right hb, mul_zero], ite_eq_left rfl]
    ring

/-- **The polynomials of the table** as differences of sums with nonnegative terms. -/
theorem lanePoly_eq {k : ℕ} (hk : k < 150) (r h : ℝ) :
    evalTerms (lanePoly k) r h = positivePart k r h - negativePart k r h := by
  rw [evalTerms_split r h _ (power_lt hk), positivePart, negativePart, ← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [(entry_ok hk (mem_range.mp hb)).1, mul_sub]

end QED.FourLoop.SetFourA.Num.NodeTable
end
