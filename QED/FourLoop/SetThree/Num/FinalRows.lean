/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.LimitIndep
public import QED.FourLoop.SetThree.Num.FinalTables

/-!
# The derivatives of the vertex are independent

For the matrix of `FinalA`, the rows of the first `50` derivatives of the function `0` are linearly
independent at `T = 6`: their matrix has an inverse modulo `251`. The determinant of the rows is a
polynomial in `T`, so the system is observable at a point of every interval (`independent`).
-/

@[expose] public section

open QED.Quadrature.ObservableMod (stepTest)
open QED.FourLoop.QuenchedLoop.Num.Red (subE leE mon mon_sub mon_nil pv_cons pv_nil)
open QED.Quadrature.ListPoly (ev_nil ev_cons)

namespace QED.FourLoop.SetThree.Num.Final

theorem table_den :
    entryTest 251 6 14 fac 38346545160 [3, 5, 0, 3, 1] [1] eN = true := by decide +kernel

/-- The test of the row `i` of the table. -/
def TableRow (i : ℕ) : Prop := ∀ j < 50,
  entryTest 251 6 14 fac (38346545160 / ak.getD i 0) (subE [3, 5, 0, 3, 1] (ae.getD i []))
    ((am.getD i []).getD j []) ((tab.getD j []).getD i 0) = true

noncomputable instance (i : ℕ) : Decidable (TableRow i) := by unfold TableRow; infer_instance

theorem table0 : ∀ i < 10, TableRow (0 + i) := by decide +kernel
theorem table1 : ∀ i < 10, TableRow (10 + i) := by decide +kernel
theorem table2 : ∀ i < 10, TableRow (20 + i) := by decide +kernel
theorem table3 : ∀ i < 10, TableRow (30 + i) := by decide +kernel
theorem table4 : ∀ i < 10, TableRow (40 + i) := by decide +kernel

theorem table (i : ℕ) (hi : i < 50) : TableRow i := by
  have h : i = 10 * (i / 10) + i % 10 := (Nat.div_add_mod i 10).symm
  have h1 : i % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h2 : i / 10 < 5 := by omega
  rw [h]
  generalize i / 10 = a at h2 ⊢
  interval_cases a
  · exact table0 _ h1
  · exact table1 _ h1
  · exact table2 _ h1
  · exact table3 _ h1
  · exact table4 _ h1

/-- The test of the step from the derivative `k` to the next one. -/
def Step (k : ℕ) : Prop :=
  stepTest 50 251 0x10000000000 14 (49 - k) k eN tab (rows.getD k []) (rows.getD (k + 1) []) = true

noncomputable instance (k : ℕ) : Decidable (Step k) := by unfold Step; infer_instance

theorem step0 : ∀ i < 7, Step (0 + i) := by decide +kernel
theorem step1 : ∀ i < 7, Step (7 + i) := by decide +kernel
theorem step2 : ∀ i < 7, Step (14 + i) := by decide +kernel
theorem step3 : ∀ i < 7, Step (21 + i) := by decide +kernel
theorem step4 : ∀ i < 7, Step (28 + i) := by decide +kernel
theorem step5 : ∀ i < 7, Step (35 + i) := by decide +kernel
theorem step6 : ∀ i < 7, Step (42 + i) := by decide +kernel

theorem step (k : ℕ) (hk : k < 49) : Step k := by
  have h : k = 7 * (k / 7) + k % 7 := (Nat.div_add_mod k 7).symm
  have h1 : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have h2 : k / 7 < 7 := by omega
  rw [h]
  generalize k / 7 = a at h2 ⊢
  interval_cases a
  · exact step0 _ h1
  · exact step1 _ h1
  · exact step2 _ h1
  · exact step3 _ h1
  · exact step4 _ h1
  · exact step5 _ h1
  · exact step6 _ h1

theorem inverse : ∀ k < 50, ∀ l < 50,
    (∑ j ∈ Finset.range 50, (rows.getD k []).getD j 0 % 256 * (inv.getD l []).getD j 0) % 251 =
      if k = l then 1 else 0 := by decide +kernel

theorem first : ∀ j < 50, (rows.getD 0 []).getD j 0 = if j = 0 then 1 else 0 := by
  decide +kernel

/-- **The checks for the rows of the derivatives.** -/
theorem rowChecks {S : SysData} (h : IsFinal S) :
    S.RowChecks 251 6 38346545160 [3, 5, 0, 3, 1] 0x10000000000 14 eN tab rows inv where
  one_lt := by norm_num
  pos := by norm_num
  regular := by rw [h.sing]; norm_num
  den_ne T h0 h1 := by
    rw [h.sing] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 : S.den 38346545160 [3, 5, 0, 3, 1] 4 T =
        38346545160 * (T ^ 3 * (T - 1) ^ 5 * (T - 4) ^ 3 * (T - 16)) := by
      simp only [SysData.den, h.F, fac, mon, pv_cons, pv_nil, ev_cons, ev_nil]
      push_cast
      ring
    rw [h4]
    have h5 := sub_ne_zero.2 h1
    have h6 := sub_ne_zero.2 h2
    have h7 := sub_ne_zero.2 h3
    have h8 := h0.ne'
    positivity
  common := by rw [h.n, h.ak, h.ae]; decide +kernel
  table_den := by rw [h.F]; exact table_den
  table := by
    rw [h.n, h.F, h.ak, h.ae]
    intro i hi j hj
    rw [h.am i hi j hj]
    exact table i hi j hj
  first j hj := by rw [h.i₀]; exact first j (h.n ▸ hj)
  step := by rw [h.n]; exact step
  inverse := by rw [h.n]; exact inverse

/-- **The vertex is observable at `T = 6`.** -/
theorem observable {S : SysData} (h : IsFinal S) :
    QED.Quadrature.LimitSystem.Observable S.reduction.A S.reduction.i₀ 6 := by
  exact_mod_cast (rowChecks h).observable

/-- **The rows are independent** at a point of each interval between the singular points. -/
theorem independent {S : SysData} (h : IsFinal S) (hs : S.sing ⊆ S.bad) :
    S.reduction.Independent := (rowChecks h).independent hs

/-- The denominators of the matrix have no zeros `T > 0` outside `1`, `4` and `16`. -/
theorem limit_ne {S : SysData} (h : IsFinal S) : ∀ i < S.n, ∀ T, 0 < T → T ∉ S.sing →
    S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T ≠ 0 := by
  intro i hi T h0 h1
  obtain ⟨h2, h3⟩ := (rowChecks h).common i hi
  have h4 := (rowChecks h).den_ne T h0 h1
  rw [SysData.den, ← mon_sub _ _ _ _ _ h3, ← h2] at h4
  push_cast at h4
  rw [SysData.den]
  exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h4))
    (left_ne_zero_of_mul (right_ne_zero_of_mul h4))

end QED.FourLoop.SetThree.Num.Final
end
