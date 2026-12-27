/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopOuter
public import QED.FourLoop.SetFour.LoopInnerB

/-!
# The bound of a tensor that is an integral over the loop momentum

`tensor_bound`: let a tensor be the integral over the loop momentum of the sum over the orders of
the photons and the places of the derivative, with an integrand that has the majorant `K * maj`
together with its differences. Let it satisfy the Ward identity of the first photon. Then it is at
most a constant times

`K * min 1 (‖k₁‖ + ‖k₃‖) ^ (1 / 96) * (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-1 / 96)`.

The decay at hard photons comes from the two lines next to a photon. The factor at soft photons
follows from the value zero at zero momenta, which the Ward identity gives, and the differences.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- The smallest of the three photon momenta. -/
noncomputable def least (k₁ k₃ : E4) : ℝ := min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)

theorem least_nonneg (k₁ k₃ : E4) : 0 ≤ least k₁ k₃ :=
  le_min (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))

private theorem least_le_out (k₁ k₃ : E4) (r : Fin 3) : least k₁ k₃ ≤ ‖outMom k₁ k₃ r‖ := by
  fin_cases r
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (norm_neg k₃).symm

private theorem out_le (k₁ k₃ : E4) (r : Fin 3) : ‖outMom k₁ k₃ r‖ ≤ ‖k₁‖ + ‖k₃‖ := by
  have h1 := norm_nonneg k₁
  have h3 := norm_nonneg k₃
  fin_cases r
  · exact le_add_of_nonneg_right h3
  · exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  · exact (norm_neg k₃).trans_le (le_add_of_nonneg_left h1)

/-- In every loop there is a site at which the momentum of a photon leaves. -/
private theorem exists_site (i : Fin 6) (t : Fin 4) : ∃ m : Fin 5, ∀ k₁ k₃,
    wordMom i t k₁ k₃ m - wordMom i t k₁ k₃ (m - 1) = outMom k₁ k₃ (source i 0) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨2, fun k₁ k₃ => ?_⟩
    have h2 : (0 : Fin 4).predAbove (2 : Fin 5) = 1 := by decide
    have h1 : (0 : Fin 4).predAbove (2 - 1 : Fin 5) = 0 := by decide
    rw [wordMom, wordMom, h1, h2]
    simp [baseMom, Fin.sum_univ_three]
  · refine ⟨1, fun k₁ k₃ => ?_⟩
    have h2 : t.predAbove (1 : Fin 5) = 1 := (by decide : ∀ t : Fin 4, t ≠ 0 →
      t.predAbove (1 : Fin 5) = 1) t ht
    have h1 : t.predAbove (1 - 1 : Fin 5) = 0 := (by decide : ∀ t : Fin 4, t ≠ 0 →
      t.predAbove (1 - 1 : Fin 5) = 0) t ht
    rw [wordMom, wordMom, h1, h2]
    simp [baseMom, Fin.sum_univ_three]

private theorem norm_wordMom_le (i : Fin 6) (t : Fin 4) (k₁ k₃ : E4) (j : Fin 5) :
    ‖wordMom i t k₁ k₃ j‖ ≤ 3 * (‖k₁‖ + ‖k₃‖) := by
  rw [wordMom, baseMom, norm_neg]
  calc _ ≤ ∑ _r : Fin 3, (‖k₁‖ + ‖k₃‖) := norm_sum_le_of_le _ fun r _ => by
        split_ifs
        · exact out_le k₁ k₃ _
        · rw [norm_zero]; positivity
    _ = _ := by simp; ring

private theorem wordMom_zero (i : Fin 6) (t : Fin 4) (j : Fin 5) : wordMom i t 0 0 j = 0 := by
  have := norm_wordMom_le i t 0 0 j
  simpa using this

private theorem norm_coeff_le (i : Fin 6) (t : Fin 4) : ‖wordCoeff i t‖ ≤ 1 := by
  unfold wordCoeff
  split_ifs <;> simp

/-- The sum over the orders of the photons and the places of the derivative, for a loop with five
sites `F`. -/
noncomputable def wordSum (F : (Fin 5 → Fin 4) → (Fin 5 → E4) → ℂ) (k₁ k₃ L : E4) : SoftTensor :=
  fun a u ρ => ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
    F (wordSite i t a u ρ) fun j => L + wordMom i t k₁ k₃ j

/-- The bound of a loop with five sites and of its differences. -/
structure LoopBounds (K : ℝ) (F : (Fin 5 → Fin 4) → (Fin 5 → E4) → ℂ) : Prop where
  meas : ∀ m, Measurable (F m)
  near : ∀ m P P' η, 0 ≤ η → η ≤ 1 → (∀ i, ‖P i - P' i‖ ≤ η) →
    Near (η ^ (1 / 2 : ℝ)) (K * maj P) (F m P) (F m P')

namespace LoopBounds

variable {K : ℝ} {F : (Fin 5 → Fin 4) → (Fin 5 → E4) → ℂ}

theorem size (h : LoopBounds K F) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    ‖F m P‖ ≤ K * maj P :=
  (h.near m P P 0 le_rfl zero_le_one fun i => by simp).1

theorem integrable (h : LoopBounds K F) (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    Integrable fun L : E4 => F m fun j => L + q j := by
  obtain ⟨C, _, hi⟩ := integral_maj
  refine ((hi q).1.const_mul K).mono' ?_ (.of_forall fun L => h.size m _)
  have hq : Measurable fun (L : E4) (j : Fin 5) => L + q j := by fun_prop
  exact ((h.meas m).comp hq).aestronglyMeasurable

theorem integrable_wordSum (h : LoopBounds K F) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun L => wordSum F k₁ k₃ L a u ρ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (h.integrable _ _).const_mul _

theorem integral_wordSum (h : LoopBounds K F) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∫ L, wordSum F k₁ k₃ L a u ρ = ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
      ∫ L, F (wordSite i t a u ρ) fun j => L + wordMom i t k₁ k₃ j := by
  unfold wordSum
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
    (h.integrable _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun t _ => (h.integrable _ _).const_mul _]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

end LoopBounds

private theorem norm_sum_words_le {c : ℝ} {x : Fin 6 → Fin 4 → ℂ} (h : ∀ i t, ‖x i t‖ ≤ c) :
    ‖∑ i, ∑ t, wordCoeff i t * x i t‖ ≤ 24 * c := by
  calc _ ≤ ∑ _i : Fin 6, ∑ _t : Fin 4, c := norm_sum_le_of_le _ fun i _ =>
        norm_sum_le_of_le _ fun t _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le i t)).trans (h i t)
    _ = 24 * c := by simp; ring

/-- The decay at hard photons. -/
private theorem hard_bound : ∃ C, 0 ≤ C ∧ ∀ {K F}, 0 ≤ K → LoopBounds K F → ∀ k₁ k₃ a u ρ,
    ‖∫ L, wordSum F k₁ k₃ L a u ρ‖ ≤ C * K * (1 + least k₁ k₃) ^ (-(1 / 96) : ℝ) := by
  obtain ⟨C, hC, hi⟩ := integral_maj
  refine ⟨24 * C, by positivity, fun {K F} hK h k₁ k₃ a u ρ => ?_⟩
  rw [h.integral_wordSum]
  refine (norm_sum_words_le (c := K * (C * (1 + least k₁ k₃) ^ (-(1 / 96) : ℝ)))
    fun i t => ?_).trans_eq (by ring)
  obtain ⟨m, hm⟩ := exists_site i t
  have h1 := norm_integral_le_of_norm_le ((hi (wordMom i t k₁ k₃)).1.const_mul K)
    (.of_forall fun L => h.size (wordSite i t a u ρ) _)
  rw [integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (((hi _).2 m).trans
    (mul_le_mul_of_nonneg_left ?_ hC)) hK)
  have hl := least_nonneg k₁ k₃
  rw [hm, wt_eq, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
    (by linarith [least_le_out k₁ k₃ (source i 0)]) (by norm_num))

/-- The difference from the value at zero momenta. -/
private theorem soft_diff : ∃ C, 0 ≤ C ∧ ∀ {K F}, 0 ≤ K → LoopBounds K F → ∀ k₁ k₃ a u ρ,
    3 * (‖k₁‖ + ‖k₃‖) ≤ 1 →
    ‖(∫ L, wordSum F 0 0 L a u ρ) - ∫ L, wordSum F k₁ k₃ L a u ρ‖ ≤
      C * K * (‖k₁‖ + ‖k₃‖) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hi⟩ := integral_maj
  refine ⟨48 * C, by positivity, fun {K F} hK h k₁ k₃ a u ρ hk => ?_⟩
  set r := ‖k₁‖ + ‖k₃‖ with hr
  have hr0 : 0 ≤ r := by positivity
  rw [h.integral_wordSum, h.integral_wordSum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_words_le (c := (3 * r) ^ (1 / 2 : ℝ) * (K * C)) fun i t => ?_).trans ?_
  · rw [← integral_sub (h.integrable _ _) (h.integrable _ _)]
    have h1 := norm_integral_le_of_norm_le
      (((hi (wordMom i t 0 0)).1.const_mul K).const_mul ((3 * r) ^ (1 / 2 : ℝ)))
      (.of_forall fun L => (h.near (wordSite i t a u ρ) (fun j => L + wordMom i t 0 0 j)
        (fun j => L + wordMom i t k₁ k₃ j) (3 * r) (by positivity) hk fun j => by
          rw [add_sub_add_left_eq_sub, wordMom_zero, zero_sub, norm_neg]
          exact norm_wordMom_le i t k₁ k₃ j).2.2)
    rw [integral_const_mul, integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (((hi _).2 0).trans ?_) hK) (by positivity))
    exact mul_le_of_le_one_right hC (wt_rpow_le_one _ (by norm_num))
  · have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    rw [Real.mul_rpow (by norm_num) hr0]
    calc 24 * (3 ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) * (K * C))
        = 3 ^ (1 / 2 : ℝ) * (24 * (r ^ (1 / 2 : ℝ) * (K * C))) := by ring
      _ ≤ 2 * (24 * (r ^ (1 / 2 : ℝ) * (K * C))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- **The bound of a tensor** that is an integral over the loop momentum and satisfies the Ward
identity of the first photon. -/
theorem tensor_bound : ∃ C, 0 ≤ C ∧ ∀ {K F}, 0 ≤ K → LoopBounds K F →
    (∀ k₁ k₃ a u ρ, ∑ μ, (k₁ μ : ℂ) *
      ∫ L, wordSum F k₁ k₃ L (Function.update a 0 μ) u ρ = 0) → ∀ k₁ k₃ a u ρ,
    ‖∫ L, wordSum F k₁ k₃ L a u ρ‖ ≤ C * K * (min 1 (‖k₁‖ + ‖k₃‖) ^ (1 / 96 : ℝ) *
      (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-(1 / 96) : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := hard_bound
  obtain ⟨B, hB, hb⟩ := soft_diff
  refine ⟨3 * A + 2 * B, by positivity, fun {K F} hK h hw k₁ k₃ a u ρ => ?_⟩
  -- the value at zero momenta
  have zero : ∫ L, wordSum F 0 0 L a u ρ = 0 := by
    have key (x : ℝ) (hx : 0 < x) (hx3 : 3 * x ≤ 1) :
        ‖∫ L, wordSum F 0 0 L a u ρ‖ ≤ B * K * x ^ (1 / 2 : ℝ) := by
      set k : E4 := Pi.single (a 0) x with hk
      have e : ∫ L, wordSum F k 0 L a u ρ = 0 := by
        have := hw k 0 a u ρ
        rw [Finset.sum_eq_single (a 0) (fun μ _ hμ => by
          rw [hk, Pi.single_eq_of_ne hμ]; simp) (by simp), Function.update_eq_self, hk,
          Pi.single_eq_same] at this
        exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hx.ne')
      have n : ‖k‖ + ‖(0 : E4)‖ = x := by
        rw [hk, Pi.norm_single, norm_zero, add_zero, Real.norm_of_nonneg hx.le]
      have := hb hK h k 0 a u ρ (by rw [n]; exact hx3)
      rwa [e, sub_zero, n] at this
    have lim : Tendsto (fun x : ℝ => B * K * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul
        (B * K)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (by norm_num), mul_zero] at this
    refine norm_le_zero_iff.1 (ge_of_tendsto lim ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with x hx
    exact key x hx.1 (by linarith [hx.2])
  change _ ≤ (3 * A + 2 * B) * K * (min 1 (‖k₁‖ + ‖k₃‖) ^ (1 / 96 : ℝ) *
    (1 + least k₁ k₃) ^ (-(1 / 96) : ℝ))
  set r := ‖k₁‖ + ‖k₃‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hl := least_nonneg k₁ k₃
  set D := (1 + least k₁ k₃) ^ (-(1 / 96) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  rcases le_total (3 * r) 1 with h3 | h3
  · have h1 := hb hK h k₁ k₃ a u ρ h3
    rw [zero, zero_sub, norm_neg] at h1
    have hr1 : r ≤ 1 := by linarith
    have p1 : r ^ (1 / 2 : ℝ) ≤ min 1 r ^ (1 / 96 : ℝ) := by
      rw [min_eq_right hr1]
      exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by norm_num) (by norm_num)
    have p2 : 1 ≤ 2 * D := by
      have hl1 : 1 + least k₁ k₃ ≤ 2 := by
        have : least k₁ k₃ ≤ ‖k₁‖ := min_le_left _ _
        linarith [norm_nonneg k₃]
      have : (1 + least k₁ k₃) ^ (1 / 96 : ℝ) ≤ 2 := by
        calc _ ≤ (2 : ℝ) ^ (1 / 96 : ℝ) := Real.rpow_le_rpow (by positivity) hl1 (by norm_num)
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [hD, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact this
    have hm : 0 ≤ min 1 r ^ (1 / 96 : ℝ) := by positivity
    calc _ ≤ B * K * r ^ (1 / 2 : ℝ) := h1
      _ ≤ B * K * (min 1 r ^ (1 / 96 : ℝ) * (2 * D)) :=
          mul_le_mul_of_nonneg_left (p1.trans (le_mul_of_one_le_right hm p2)) (by positivity)
      _ = 2 * B * K * (min 1 r ^ (1 / 96 : ℝ) * D) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) (by positivity)
          linarith
  · have p1 : 1 ≤ 3 * min 1 r ^ (1 / 96 : ℝ) := by
      have hm : (1 / 3 : ℝ) ≤ min 1 r := le_min (by norm_num) (by linarith)
      have : (1 / 3 : ℝ) ≤ min 1 r ^ (1 / 96 : ℝ) := by
        calc (1 / 3 : ℝ) = (1 / 3) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 3) ^ (1 / 96 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hm (by norm_num)
      linarith
    calc _ ≤ A * K * D := ha hK h k₁ k₃ a u ρ
      _ ≤ A * K * D * (3 * min 1 r ^ (1 / 96 : ℝ)) := le_mul_of_one_le_right (by positivity) p1
      _ = 3 * A * K * (min 1 r ^ (1 / 96 : ℝ) * D) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) (by positivity)
          linarith

end QED.FourLoop.LoopB

end
