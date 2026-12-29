/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.LaurentExpansionCheck
public import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# Laurent polynomials in `d - 4`, and the sum of a target and its tables

The coefficients of the tables are expanded in `d - 4` from the order `-12` to the order `4`. If
every table is a relation that tends to zero, the target tends to the sum of the final integrals
with their coefficients.
-/

open Finset Filter Topology Asymptotics
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV

/-! ### Laurent polynomials in `d - 4`, orders `-12` to `4` -/

/-- Near dimension four the dimension is not four. -/
theorem eventually_sub_four_ne_zero : ∀ᶠ d : ℝ in toFour, (d : ℂ) - 4 ≠ 0 := by
  filter_upwards [toFour_irr_real] with d hd h
  exact hd 4 (by have := sub_eq_zero.1 h; norm_num; exact_mod_cast this)

/-- The distance to dimension four tends to zero. -/
theorem tendsto_sub_four : Tendsto (fun d : ℝ => (d : ℂ) - 4) toFour (𝓝 0) := by
  have h := ((Complex.continuous_ofReal.tendsto 4).comp (f := fun d : ℝ => d)
      (x := toFour) toFour_nhds).sub_const (4 : ℂ)
  simpa [Function.comp_def] using h

/-- The Laurent polynomial with the coefficient `o n` in the order `n`, `-12 ≤ n ≤ 4`. -/
noncomputable def laurent (o : ℤ → ℚ) (e : ℂ) : ℂ :=
  ∑ k ∈ range 17, (o ((k : ℤ) - 12) : ℂ) * e ^ ((k : ℤ) - 12)

/-- The orders of a table whose 16 digits are the orders `-11` to `4`. -/
def tableOrder (Den : ℤ) (g : List ℤ) (n : ℤ) : ℚ :=
  if n = -12 then 0 else (g.getD (n + 11).toNat 0 : ℚ) / Den

/-- The Laurent polynomial with the orders of a table. -/
theorem laurent_tableOrder (Den : ℤ) (g : List ℤ) (e : ℂ) :
    laurent (tableOrder Den g) e = (∑ k ∈ range 16, (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - 11)) / Den :=
        by
  rw [laurent, sum_range_succ', sum_div]
  have h0 : tableOrder Den g (((0 : ℕ) : ℤ) - 12) = 0 := by simp [tableOrder]
  rw [h0, Rat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h1 : (((k + 1 : ℕ) : ℤ) - 12) = (k : ℤ) - 11 := by push_cast; ring
  have h2 : ((k : ℤ) - 11) ≠ -12 := by omega
  have h3 : ((k : ℤ) - 11 + 11).toNat = k := by omega
  rw [h1, tableOrder, ite_eq_right h2, h3]
  push_cast; ring

/-- Without negative orders the limit is the coefficient of the order `0`. -/
theorem tendsto_laurent {o : ℤ → ℚ} (h : ∀ k : ℕ, k < 12 → o ((k : ℤ) - 12) = 0) :
    Tendsto (fun d : ℝ => laurent o ((d : ℂ) - 4)) toFour (𝓝 (o 0 : ℂ)) := by
  have h1 (e : ℂ) : laurent o e = ∑ k ∈ range 5, (o k : ℂ) * e ^ k := by
    rw [laurent, show (17 : ℕ) = 12 + 5 from rfl, sum_range_add,
      sum_eq_zero fun k hk => by rw [h k (mem_range.1 hk), Rat.cast_zero, zero_mul], zero_add]
    refine sum_congr rfl fun k _ => ?_
    have h2 : (((12 + k : ℕ) : ℤ) - 12) = (k : ℤ) := by push_cast; ring
    rw [h2, zpow_natCast]
  have h2 : Continuous fun e : ℂ => ∑ k ∈ range 5, (o k : ℂ) * e ^ k := by fun_prop
  have h3 := (h2.tendsto 0).comp tendsto_sub_four
  simp only [h1]
  refine h3.trans_eq ?_
  simp [sum_range_succ]

/-- **An expansion of a rational function**, as the tables use it. -/
theorem sub_laurent_isBigO {T : ℝ → ℂ} {Den : ℤ} (hD : Den ≠ 0) {g : List ℤ}
    (h : (fun d : ℝ => (Den : ℂ) * T d -
      ∑ k ∈ range 16, (g.getD k 0 : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 11)) =O[toFour]
        fun d => ((d : ℂ) - 4) ^ 5) :
    (fun d : ℝ => T d - laurent (tableOrder Den g) ((d : ℂ) - 4)) =O[toFour] fun d =>
        ((d : ℂ) - 4) ^ 5 := by
  refine (h.const_mul_left ((Den : ℂ)⁻¹)).congr_left fun d => ?_
  have : (Den : ℂ) ≠ 0 := by exact_mod_cast hD
  rw [laurent_tableOrder]
  field_simp

/-! ### The target and the tables -/

/-- An error of the order five in `d - 4` times a function with a pole of order at most four tends
to zero. -/
theorem tendsto_mul_zero_of_isBigO {f g : ℝ → ℂ} (hf : f =O[toFour] fun d : ℝ => ((d : ℂ) - 4) ^ 5)
    (hg : g =O[toFour] fun d : ℝ => ((d : ℂ) - 4) ^ (-4 : ℤ)) :
    Tendsto (fun d => f d * g d) toFour (𝓝 0) := by
  refine ((hf.mul hg).congr' EventuallyEq.rfl ?_).trans_tendsto tendsto_sub_four
  filter_upwards [eventually_sub_four_ne_zero] with d hd
  rw [← zpow_natCast, ← zpow_add₀ hd]; norm_num

/-- **The tables together.** `T y` is the coefficient of the label `y` in the target, `oT y` its
orders. The table `j` shows that the combination with the orders `o j` tends to zero. The final
integral `i` is the combination `q i` of labels, its coefficient has the orders `cof i`. The test
`hs` compares numbers. Final integrals whose coefficient vanishes at `d = 4` need only be bounded.
-/
theorem tendsto_target_of_tables {J : Type} [Fintype J] {val : ℝ → ℕ → ℂ} {K : Finset ℕ}
    {Z : ℕ → Prop}
    (hZ : ∀ y ∈ K, Z y → ∀ᶠ d in toFour, val d y = 0)
    (hP : ∀ y ∈ K, (fun d => val d y) =O[toFour] fun d : ℝ => ((d : ℂ) - 4) ^ (-4 : ℤ))
    {T : ℕ → ℝ → ℂ} {oT : ℕ → ℤ → ℚ}
    (hT : ∀ y ∈ K, ¬ Z y → (fun d : ℝ => T y d - laurent (oT y) ((d : ℂ) - 4)) =O[toFour]
      fun d => ((d : ℂ) - 4) ^ 5)
    {o : J → ℕ → ℤ → ℚ}
    (hA : ∀ j, Tendsto (fun d : ℝ => ∑ y ∈ K, laurent (o j y) ((d : ℂ) - 4) * val d y) toFour (𝓝 0))
    {I : Finset ℕ} {cof : ℕ → ℤ → ℚ} {q : ℕ → ℕ → ℚ} {x : ℕ → ℂ}
    (hs : ∀ y ∈ K, ¬ Z y → ∀ k : ℕ, k < 17 → oT y ((k : ℤ) - 12) =
      ∑ j, o j y ((k : ℤ) - 12) + ∑ i ∈ I, cof i ((k : ℤ) - 12) * q i y)
    (hneg : ∀ i ∈ I, ∀ k : ℕ, k < 12 → cof i ((k : ℤ) - 12) = 0)
    (hx : ∀ i ∈ I, cof i 0 ≠ 0 →
      Tendsto (fun d => ∑ y ∈ K, (q i y : ℂ) * val d y) toFour (𝓝 (x i)))
    (hb : ∀ i ∈ I, cof i 0 = 0 →
      (fun d => ∑ y ∈ K, (q i y : ℂ) * val d y) =O[toFour] fun _ => (1 : ℂ)) :
    Tendsto (fun d => ∑ y ∈ K, T y d * val d y) toFour (𝓝 (∑ i ∈ I, (cof i 0 : ℂ) * x i)) := by
  have h1 : Tendsto (fun d : ℝ => ∑ y ∈ K, (T y d - laurent (oT y) ((d : ℂ) - 4)) * val d y) toFour
      (𝓝 0) := by
    rw [← sum_const_zero (s := K)]
    refine tendsto_finsetSum K fun y hy => ?_
    by_cases hz : Z y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hZ y hy hz] with d hd
      rw [hd, mul_zero]
    · exact tendsto_mul_zero_of_isBigO (hT y hy hz) (hP y hy)
  have h2 : Tendsto (fun d : ℝ => ∑ j, ∑ y ∈ K, laurent (o j y) ((d : ℂ) - 4) * val d y) toFour
      (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun j _ => hA j
  have h3 : Tendsto (fun d : ℝ => ∑ i ∈ I, laurent (cof i) ((d : ℂ) - 4) *
      ∑ y ∈ K, (q i y : ℂ) * val d y) toFour (𝓝 (∑ i ∈ I, (cof i 0 : ℂ) * x i)) := by
    refine tendsto_finsetSum I fun i hi => ?_
    have h4 := tendsto_laurent (hneg i hi)
    by_cases h0 : cof i 0 = 0
    · rw [h0, Rat.cast_zero] at h4 ⊢
      rw [zero_mul]
      have h5 := ((isLittleO_one_iff ℂ).2 h4).mul_isBigO (hb i hi h0)
      simpa using (isLittleO_one_iff ℂ).1 (by simpa using h5)
    · exact h4.mul (hx i hi h0)
  have h4 := (h1.add h2).add h3
  rw [zero_add, zero_add] at h4
  refine h4.congr' ?_
  have h5 : ∀ᶠ d in toFour, ∀ y ∈ K, Z y → val d y = 0 := by
    refine (eventually_all_finset K).2 fun y hy => ?_
    by_cases hz : Z y
    · exact (hZ y hy hz).mono fun d hd _ => hd
    · exact .of_forall fun d h => absurd h hz
  filter_upwards [h5] with d hd
  have h6 : ∀ y ∈ K, laurent (oT y) ((d : ℂ) - 4) * val d y =
      (∑ j, laurent (o j y) ((d : ℂ) - 4) * val d y) +
        ∑ i ∈ I, laurent (cof i) ((d : ℂ) - 4) * ((q i y : ℂ) * val d y) := by
    intro y hy
    by_cases hz : Z y
    · simp [hd y hy hz]
    · have h7 : laurent (oT y) ((d : ℂ) - 4) = (∑ j, laurent (o j y) ((d : ℂ) - 4)) +
          ∑ i ∈ I, laurent (cof i) ((d : ℂ) - 4) * (q i y : ℂ) := by
        simp only [laurent]
        rw [sum_comm]
        simp only [sum_mul]
        rw [sum_comm (s := I), ← sum_add_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [hs y hy hz k (mem_range.1 hk)]
        push_cast
        rw [add_mul, sum_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun i _ => by ring
      rw [h7, add_mul, sum_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
  have h7 : ∑ j, ∑ y ∈ K, laurent (o j y) ((d : ℂ) - 4) * val d y =
      ∑ y ∈ K, ∑ j, laurent (o j y) ((d : ℂ) - 4) * val d y := sum_comm
  have h8 : ∑ i ∈ I, laurent (cof i) ((d : ℂ) - 4) * ∑ y ∈ K, (q i y : ℂ) * val d y =
      ∑ y ∈ K, ∑ i ∈ I, laurent (cof i) ((d : ℂ) - 4) * ((q i y : ℂ) * val d y) := by
    simp only [mul_sum]; exact sum_comm
  rw [h7, h8, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [add_assoc, ← h6 y hy]; ring

end QED.FourLoop.GroupV
