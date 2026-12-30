/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TableSum

/-!
# Laurent sums with a variable first order
-/

open Finset Filter Topology Asymptotics
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV

/-- The Laurent polynomial with the coefficient `o n` in the order `n`, `-N ≤ n ≤ 4`. -/
noncomputable def laurentFrom (N : ℕ) (o : ℤ → ℚ) (e : ℂ) : ℂ :=
  ∑ k ∈ range (N + 5), (o ((k : ℤ) - N) : ℂ) * e ^ ((k : ℤ) - N)

/-- `laurent` begins at the order `-12`. -/
theorem laurent_eq_laurentFrom (o : ℤ → ℚ) (e : ℂ) : laurent o e = laurentFrom 12 o e := rfl

/-- Orders without coefficients may be added at the lower end. -/
theorem laurentFrom_of_le {M N : ℕ} (hMN : M ≤ N) {o : ℤ → ℚ} (h : ∀ n : ℤ, n < -M → o n = 0)
    (e : ℂ) : laurentFrom N o e = laurentFrom M o e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [laurentFrom, show M + m + 5 = m + (M + 5) by ring, sum_range_add,
    sum_eq_zero fun k hk => ?_, zero_add, laurentFrom]
  · refine sum_congr rfl fun k _ => ?_
    have h1 : (((m + k : ℕ) : ℤ) - ((M + m : ℕ) : ℤ)) = (k : ℤ) - M := by push_cast; ring
    rw [h1]
  · have := mem_range.1 hk
    rw [h _ (by push_cast; omega), Rat.cast_zero, zero_mul]

/-- Without negative orders the limit is the coefficient of the order `0`. -/
theorem tendsto_laurentFrom {N : ℕ} {o : ℤ → ℚ} (h : ∀ k : ℕ, k < N → o ((k : ℤ) - N) = 0) :
    Tendsto (fun d : ℝ => laurentFrom N o ((d : ℂ) - 4)) toFour (𝓝 (o 0 : ℂ)) := by
  have h1 (e : ℂ) : laurentFrom N o e = ∑ k ∈ range 5, (o k : ℂ) * e ^ k := by
    rw [laurentFrom, sum_range_add,
      sum_eq_zero fun k hk => by rw [h k (mem_range.1 hk), Rat.cast_zero, zero_mul], zero_add]
    refine sum_congr rfl fun k _ => ?_
    have h2 : (((N + k : ℕ) : ℤ) - N) = (k : ℤ) := by push_cast; ring
    rw [h2, zpow_natCast]
  have h2 : Continuous fun e : ℂ => ∑ k ∈ range 5, (o k : ℂ) * e ^ k := by fun_prop
  have h3 := (h2.tendsto 0).comp tendsto_sub_four
  simp only [h1]
  refine h3.trans_eq ?_
  simp [sum_range_succ]

/-- **The tables together.** `T y` is the coefficient of the label `y` in the target, `oT y` its
orders, from `-N` to `4`. The table `j` shows that the combination with the orders `o j` tends to
zero. The final integral `i` is the combination `q i` of labels, its coefficient has the orders
`cof i`. The test `hs` compares numbers. Final integrals whose coefficient vanishes at `d = 4` need
only be bounded. -/
theorem tendsto_target_of_tablesFrom (N : ℕ) {J : Type} [Fintype J] {val : ℝ → ℕ → ℂ} {K : Finset ℕ}
    {Z : ℕ → Prop}
    (hZ : ∀ y ∈ K, Z y → ∀ᶠ d in toFour, val d y = 0)
    (hP : ∀ y ∈ K, (fun d => val d y) =O[toFour] fun d : ℝ => ((d : ℂ) - 4) ^ (-4 : ℤ))
    {T : ℕ → ℝ → ℂ} {oT : ℕ → ℤ → ℚ}
    (hT : ∀ y ∈ K, ¬ Z y → (fun d : ℝ => T y d - laurentFrom N (oT y) ((d : ℂ) - 4)) =O[toFour]
      fun d => ((d : ℂ) - 4) ^ 5)
    {o : J → ℕ → ℤ → ℚ}
    (hA : ∀ j, Tendsto (fun d : ℝ => ∑ y ∈ K, laurentFrom N (o j y) ((d : ℂ) - 4) * val d y) toFour
      (𝓝 0))
    {I : Finset ℕ} {cof : ℕ → ℤ → ℚ} {q : ℕ → ℕ → ℚ} {x : ℕ → ℂ}
    (hs : ∀ y ∈ K, ¬ Z y → ∀ k : ℕ, k < N + 5 → oT y ((k : ℤ) - N) =
      ∑ j, o j y ((k : ℤ) - N) + ∑ i ∈ I, cof i ((k : ℤ) - N) * q i y)
    (hneg : ∀ i ∈ I, ∀ k : ℕ, k < N → cof i ((k : ℤ) - N) = 0)
    (hx : ∀ i ∈ I, cof i 0 ≠ 0 →
      Tendsto (fun d => ∑ y ∈ K, (q i y : ℂ) * val d y) toFour (𝓝 (x i)))
    (hb : ∀ i ∈ I, cof i 0 = 0 →
      (fun d => ∑ y ∈ K, (q i y : ℂ) * val d y) =O[toFour] fun _ => (1 : ℂ)) :
    Tendsto (fun d => ∑ y ∈ K, T y d * val d y) toFour (𝓝 (∑ i ∈ I, (cof i 0 : ℂ) * x i)) := by
  have h1 : Tendsto (fun d : ℝ =>
      ∑ y ∈ K, (T y d - laurentFrom N (oT y) ((d : ℂ) - 4)) * val d y) toFour (𝓝 0) := by
    rw [← sum_const_zero (s := K)]
    refine tendsto_finsetSum K fun y hy => ?_
    by_cases hz : Z y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hZ y hy hz] with d hd
      rw [hd, mul_zero]
    · exact tendsto_mul_zero_of_isBigO (hT y hy hz) (hP y hy)
  have h2 : Tendsto (fun d : ℝ =>
      ∑ j, ∑ y ∈ K, laurentFrom N (o j y) ((d : ℂ) - 4) * val d y) toFour (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun j _ => hA j
  have h3 : Tendsto (fun d : ℝ => ∑ i ∈ I, laurentFrom N (cof i) ((d : ℂ) - 4) *
      ∑ y ∈ K, (q i y : ℂ) * val d y) toFour (𝓝 (∑ i ∈ I, (cof i 0 : ℂ) * x i)) := by
    refine tendsto_finsetSum I fun i hi => ?_
    have h4 := tendsto_laurentFrom (hneg i hi)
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
  have h6 : ∀ y ∈ K, laurentFrom N (oT y) ((d : ℂ) - 4) * val d y =
      (∑ j, laurentFrom N (o j y) ((d : ℂ) - 4) * val d y) +
        ∑ i ∈ I, laurentFrom N (cof i) ((d : ℂ) - 4) * ((q i y : ℂ) * val d y) := by
    intro y hy
    by_cases hz : Z y
    · simp [hd y hy hz]
    · have h7 : laurentFrom N (oT y) ((d : ℂ) - 4) = (∑ j, laurentFrom N (o j y) ((d : ℂ) - 4)) +
          ∑ i ∈ I, laurentFrom N (cof i) ((d : ℂ) - 4) * (q i y : ℂ) := by
        simp only [laurentFrom]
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
  have h7 : ∑ j, ∑ y ∈ K, laurentFrom N (o j y) ((d : ℂ) - 4) * val d y =
      ∑ y ∈ K, ∑ j, laurentFrom N (o j y) ((d : ℂ) - 4) * val d y := sum_comm
  have h8 : ∑ i ∈ I, laurentFrom N (cof i) ((d : ℂ) - 4) * ∑ y ∈ K, (q i y : ℂ) * val d y =
      ∑ y ∈ K, ∑ i ∈ I, laurentFrom N (cof i) ((d : ℂ) - 4) * ((q i y : ℂ) * val d y) := by
    simp only [mul_sum]; exact sum_comm
  rw [h7, h8, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [add_assoc, ← h6 y hy]; ring

end QED.FourLoop.GroupV
