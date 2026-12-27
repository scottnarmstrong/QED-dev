/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundRegular
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bound of the integrand in one domain

`norm_weightedC_domain` combines the electron estimates, the loop functions and the vacuum
polarizations for a domain in which the estimates hold with given constants. The number
`kernelTotal` is evaluated for the constants of the four domains.
-/

@[expose] public section

open Complex Equiv

namespace QED.FourLoop.SetFourA.Num.Bound

/-- One plus the positive part of the logarithm of the modulus of the scale. -/
noncomputable def growth (M : ℂ) : ℝ := 1 + max 0 (Real.log ‖M‖)

theorem one_le_growth (M : ℂ) : 1 ≤ growth M := by
  rw [growth]
  linarith [le_max_left 0 (Real.log ‖M‖)]

/-- The constant of the bound of the vacuum polarizations. -/
noncomputable def photonConst : ℝ := 11

theorem log_seventeen_le : Real.log 17 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  calc (17 : ℝ) ≤ 2.7 ^ 3 := by norm_num
    _ ≤ _ := by gcongr; linarith

/-- **The bound of the vacuum polarizations.** -/
theorem norm_photonSumC_le {M r w : ℂ} (hM : M ≠ 0) {κ S : ℝ} (hκ : 1 / 17 ≤ κ) (hκ₁ : κ ≤ 1)
    (hS : S ≤ 10) (hS' : S ≤ 165 * κ) (hp : ∀ k, PhotonSide κ (sideC M r w k ^ 2))
    (hs : ∑ k, ‖sideC M r w k ^ 2‖ ≤ S * ‖M‖ ^ 2) :
    ‖photonSumC M r w‖ ≤ photonConst * growth M * min 1 ‖M‖ ^ 2 := by
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM
  have hκ₀ : 0 < κ := by linarith
  have hH := one_le_growth M
  rcases le_total ‖M‖ 1 with h | h
  · rw [min_eq_right h, photonSumC, photonConst]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
      norm_photonC_le_small hκ₀ (hp k)).trans ?_)
    rw [← Finset.sum_div]
    calc _ ≤ 165 * κ * ‖M‖ ^ 2 / (15 * κ) := by
          gcongr
          exact hs.trans (by gcongr)
      _ = 11 * 1 * ‖M‖ ^ 2 := by
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have hl : 0 ≤ Real.log ‖M‖ := Real.log_nonneg h
    rw [min_eq_left h, photonSumC, photonConst, one_pow, mul_one]
    have one : ∀ k, ‖photonC (sideC M r w k ^ 2)‖ ≤
        (Real.pi + 3 + (5 / 2 + 2 * Real.log ‖M‖)) / 3 := by
      intro k
      refine (norm_photonC_le_large hκ₀ hκ₁ (hp k)).trans ?_
      have l₁ : -Real.log κ ≤ 3 := by
        rw [← Real.log_inv]
        refine (Real.log_le_log (by positivity) ?_).trans log_seventeen_le
        rw [inv_le_comm₀ hκ₀ (by norm_num)]
        linarith
      have l₂ : Real.log (1 + ‖sideC M r w k ^ 2‖ / 4) ≤ 5 / 2 + 2 * Real.log ‖M‖ := by
        have a : ‖sideC M r w k ^ 2‖ ≤ 10 * ‖M‖ ^ 2 :=
          (Finset.single_le_sum (f := fun k ↦ ‖sideC M r w k ^ 2‖) (fun i _ ↦ norm_nonneg _)
            (Finset.mem_univ k)).trans (hs.trans (by gcongr))
        have b : 1 ≤ ‖M‖ ^ 2 := one_le_pow₀ h
        have c : 1 + ‖sideC M r w k ^ 2‖ / 4 ≤ 7 / 2 * ‖M‖ ^ 2 := by linarith
        refine (Real.log_le_log (by positivity) c).trans ?_
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 2 by norm_num)
        push_cast
        linarith
      linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ one k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, growth, max_eq_right hl]
    have := Real.pi_lt_d2
    push_cast
    linarith

/-- The lower bound of the arguments of the logarithms from that of the loop denominators. -/
theorem LoopDomain.photonSide {κ U q S : ℝ} {M r w : ℂ}
    (h : LoopDomain κ U q S (lengthSquares M r w)) (hr : Regular M r w) (k : Fin 3) :
    PhotonSide κ (sideC M r w k ^ 2) := by
  refine ⟨hr.side k, fun v hv ↦ ?_⟩
  have z : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hκ := h.factor_pos.le
  rw [← lengthSquares_eq, mul_comm (v : ℂ)]
  fin_cases k
  · refine le_trans ?_ ((h.sides.lower v 0 0 hv z z).trans_eq (by simp))
    exact le_mul_of_one_le_right hκ (by linarith [mul_nonneg (sq_nonneg q) hv.1])
  · refine le_trans ?_ ((h.sides.lower 0 v 0 z hv z).trans_eq (by simp))
    exact le_mul_of_one_le_right hκ (by linarith [mul_nonneg (sq_nonneg U) hv.1])
  · refine le_trans ?_ ((h.sides.lower 0 0 v z z hv).trans_eq (by simp))
    exact le_mul_of_one_le_right hκ (by linarith [mul_nonneg (sq_nonneg U) hv.1])

/-- The bound of a loop function with the weights of the combination. -/
theorem norm_loopOrderC_le {κ U q : ℝ} {S f : ℚ} {M r w : ℂ} (hM : M ≠ 0)
    (h : LoopDomain κ U q S (lengthSquares M r w)) (hU : ‖M‖ ^ 2 = f * U ^ 2)
    (σ : Perm (Fin 3)) (i : Fin 12) : ‖loopOrderC M r w σ i‖ ≤
      κ⁻¹ ^ 3 * loopIntegralBound U q * ((loopWeight S f i : ℚ) / ‖M‖ ^ (scalePower i - 2)) := by
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM
  have hU₀ := h.long_pos
  have k := h.norm_le σ i
  simp only [lengthSquares_eq] at k
  refine k.trans_eq ?_
  have e : loopCoeff S U i = (loopWeight S f i : ℚ) / ‖M‖ ^ (scalePower i - 2) := by
    have hf : ∀ n : ℝ, n / U ^ 2 = n * f / ‖M‖ ^ 2 := by
      intro n
      have : (f : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hU
        exact (pow_pos hMn 2).ne' hU
      rw [hU]
      field_simp
    fin_cases i <;> simp [loopCoeff, loopWeight, scalePower, hf]
  rw [e]
  ring

/-- **The bound of the integrand in a domain.** -/
theorem norm_weightedC_domain {M r w s : ℂ} {κ ζ κ' U q R l G : ℝ} {S f T Ω N : ℚ} (hM : M ≠ 0)
    (hζ : 0 ≤ ζ) (hT : 0 ≤ T) (hΩ : 0 ≤ Ω) (he : ElectronBound M r w κ ζ T Ω)
    (hreg : Regular M r w) (hR : 1 ≤ R) (hr : ‖r‖ ≤ R) (hl : 1 ≤ l) (hL : ‖longRatio r w‖ ≤ l)
    (hL' : l⁻¹ ≤ ‖longRatio r w‖) (hs : ‖s‖ ≤ 2 * G)
    (hd : LoopDomain κ' U q S (lengthSquares M r w)) (hU : ‖M‖ ^ 2 = f * U ^ 2) (hf : 0 < f)
    (hκ' : 1 / 17 ≤ κ') (hS : (S : ℝ) / f ≤ 10) (hS' : (S : ℝ) / f ≤ 165 * κ')
    (hN : kernelTotal S f T Ω ≤ N) :
    ‖weightedC M r w s‖ ≤ 2 * G * (R ^ 4 * l ^ 2) * N * κ'⁻¹ ^ 3 / 25 * photonConst *
      (growth M * min 1 ‖M‖ ^ 2 * (‖M‖ ^ 2 * loopIntegralBound U q)) := by
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM
  have hU₀ := hd.long_pos
  have hκ₀ := hd.factor_pos
  have hf' : (0 : ℝ) < f := Rat.cast_pos.2 hf
  have hpi := Real.pi_gt_d2
  have hG : 0 ≤ 2 * G := (norm_nonneg s).trans hs
  have hJ : 0 ≤ loopIntegralBound U q := by
    rw [loopIntegralBound]
    refine le_min (by norm_num) ?_
    have := le_max_left 0 (Real.log U)
    positivity
  have sum : ∑ k, ‖sideC M r w k ^ 2‖ ≤ (S : ℝ) / f * ‖M‖ ^ 2 := by
    have := hd.sum_le
    simp only [lengthSquares_eq] at this
    rw [Fin.sum_univ_three, hU]
    refine this.trans_eq ?_
    field_simp
  have P := norm_photonSumC_le hM hκ' hd.factor_le hS hS' (hd.photonSide hreg) sum
  have k := norm_weightedC_le hM hζ hT hΩ he hR hr hl hL hL' hs
    (norm_loopOrderC_le hM hd hU) P
  have hH := one_le_growth M
  have hN' : ((kernelTotal S f T Ω : ℚ) : ℝ) ≤ N := Rat.cast_le.2 hN
  have hP₀ : 0 ≤ photonConst * growth M * min 1 ‖M‖ ^ 2 := by
    rw [photonConst]
    positivity
  have hS₀ : 0 ≤ (S : ℝ) := by
    have : 0 ≤ (S : ℝ) * U ^ 2 := le_trans (by positivity) hd.sum_le
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hS₀' : 0 ≤ S := Rat.cast_nonneg.1 hS₀
  have hN₀ : 0 ≤ ((kernelTotal S f T Ω : ℚ) : ℝ) := by
    refine Rat.cast_nonneg.2 (Finset.sum_nonneg fun i _ ↦ mul_nonneg (rowSize_nonneg hT hΩ i) ?_)
    fin_cases i <;> simp [loopWeight] <;> positivity
  have hN₁ := hN₀.trans hN'
  refine k.trans ?_
  calc _ ≤ 2 * G / 25 * (R ^ 4 * l ^ 2 * N * (κ'⁻¹ ^ 3 * loopIntegralBound U q) * ‖M‖ ^ 2) *
        (photonConst * growth M * min 1 ‖M‖ ^ 2) := by
        gcongr
        linarith
    _ = _ := by ring

theorem loopIntegralBound_nonneg (U q : ℝ) : 0 ≤ loopIntegralBound U q := by
  rw [loopIntegralBound]
  refine le_min (by norm_num) ?_
  have := le_max_left 0 (Real.log U)
  positivity

/-- The integral of the inverse squares for a long weight `β |M|`. -/
theorem sq_mul_loopIntegralBound_le {M : ℂ} (hM : M ≠ 0) {f U q : ℝ} (hf : 1 ≤ f) (hU₀ : 0 < U)
    (hU : ‖M‖ ^ 2 = f * U ^ 2) :
    ‖M‖ ^ 2 * loopIntegralBound U q ≤ ‖M‖ ^ 2 / 2 ∧
      ‖M‖ ^ 2 * loopIntegralBound U q ≤ 64 * f * growth M / (1 + q ^ 2) := by
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM
  constructor
  · calc _ ≤ ‖M‖ ^ 2 * (1 / 2) := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  · have hle : U ≤ ‖M‖ := by
      refine le_of_sq_le_sq ?_ hMn.le
      rw [hU]
      exact le_mul_of_one_le_left (sq_nonneg U) hf
    have hg : 1 + max 0 (Real.log U) ≤ growth M := by
      rw [growth]
      gcongr
    calc _ ≤ ‖M‖ ^ 2 * (64 * growth M / (U ^ 2 * (1 + q ^ 2))) := by
          gcongr
          refine (min_le_right _ _).trans ?_
          gcongr
      _ = _ := by
          rw [hU]
          field_simp

/-! ### The numbers of the four domains -/

theorem kernelTotal_scale : kernelTotal 6 1 1 140 ≤ 52629600 := by decide +kernel

theorem kernelTotal_ratio : kernelTotal (93 / 10) 1 (21 / 10) 5000 ≤ 5931712774 := by
  decide +kernel

theorem kernelTotal_core : kernelTotal 29 4 2 10000 ≤ 40857402104 := by decide +kernel

theorem kernelTotal_edge : kernelTotal 38 4 6 20000 ≤ 847793157048 := by decide +kernel

end QED.FourLoop.SetFourA.Num.Bound
