/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerConverge

/-!
# Group IV(d): the integrand as a function of the mass of the loop

The mass `M` of the loop enters as the factor `s = 1 / M` of the momenta of the light-by-light
tensor. The integrand is compared at two factors `0 ≤ s ≤ t ≤ 1`; the factor `0` is a loop of
infinite mass.

* `kernelAt`, `leadAt`: the integrand without photon regulators, and its leading part;
* `massTail`: a function below the majorant, which vanishes with `t`;
* `kernelAt_sub_le`: the change of the integrand without its leading part is at most a constant
  times `(t² - s²) / t²` times `massTail t`.
-/

@[expose] public section

open Complex Filter MeasureTheory
open QED.TotalProof.Lbl (castE)
open scoped Topology

namespace QED.FourLoop.InnerLight

/-- The integrand without photon regulators; `s` is the inverse mass of the loop. -/
noncomputable def kernelAt (s : ℝ) (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ j, (sqC (photon z j))⁻¹) *
    ∑ ν : Fin 4 → Fin 4, lineProj z ν * box ((s : ℂ) • photon z) ν

/-- The leading part of the integrand without photon regulators. -/
noncomputable def leadAt (s : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹) *
    ∑ ν : Fin 4 → Fin 4, leadProj a ν * box ((s : ℂ) • photon fun j => castE (a j)) ν

/-- A function below the majorant which vanishes with `t`. -/
noncomputable def massTail (t : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  size a * min (soft a * gain a) (√t * (1 + √‖a 0‖))

theorem size_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ size a := by unfold size; positivity

theorem massTail_nonneg (t : ℝ) (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ massTail t a :=
  mul_nonneg (size_nonneg a)
    (le_min (mul_nonneg (soft_nonneg a) (gain_nonneg a)) (by positivity))

theorem massTail_le_majorant (t : ℝ) (a : Fin 3 → Fin 4 → ℝ) : massTail t a ≤ majorant a := by
  rw [majorant, mul_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (size_nonneg a)

theorem tendsto_massTail (a : Fin 3 → Fin 4 → ℝ) :
    Tendsto (fun t => massTail t a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => size a * (√t * (1 + √‖a 0‖))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    simpa using (h1.mul_const (1 + √‖a 0‖)).const_mul (size a)
  exact squeeze_zero (fun t => massTail_nonneg t a)
    (fun t => mul_le_mul_of_nonneg_left (min_le_right _ _) (size_nonneg a)) h

theorem measurable_massTail (t : ℝ) : Measurable (massTail t) := by
  unfold massTail size soft gain
  fun_prop

/-! ### The product with a general tensor -/

private theorem photons_unregulated : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin 3 → Fin 4 → ℝ,
    (∀ i, form i a ≠ 0) →
      ‖∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹‖ ≤ C * photonProd a ∧
      ‖∏ j, (sqC (photon (fun j => path (a j)) j))⁻¹ -
        ∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹‖ ≤ C * (photonProd a * gain a) := by
  obtain ⟨C, hC, h⟩ := photons_on_path
  have hl (z : Fin 3 → Fin 4 → ℂ) : Tendsto (fun Λ : ℝ => ∏ j, photonReg 0 Λ (sqC (photon z j)))
      atTop (𝓝 (∏ j, (sqC (photon z j))⁻¹)) :=
    tendsto_finsetProd _ fun j _ => tendsto_photonReg _
  refine ⟨C, hC, fun a ha => ⟨le_of_tendsto (hl _).norm ?_,
    le_of_tendsto ((hl _).sub (hl _)).norm ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 0] with Λ hΛ using (h 0 Λ le_rfl hΛ a ha).1
  · filter_upwards [eventually_ge_atTop 0] with Λ hΛ using (h 0 Λ le_rfl hΛ a ha).2

/-- The bound for the integrand with any tensor in place of the loop. -/
private theorem tensor_sub_lead : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin 3 → Fin 4 → ℝ,
    (∀ i, form i a ≠ 0) → ∀ (B B' : (Fin 4 → Fin 4) → ℂ) (b b' : ℝ), (∀ ν, ‖B ν‖ ≤ b) →
      (∀ ν, ‖B ν - B' ν‖ ≤ b') →
      ‖(∏ j, (sqC (photon (fun j => path (a j)) j))⁻¹) *
          ∑ ν, lineProj (fun j => path (a j)) ν * B ν -
        (∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹) * ∑ ν, leadProj a ν * B' ν‖ ≤
        C * (size a * (b * gain a + b')) := by
  obtain ⟨Cp, hCp, hphot⟩ := photons_unregulated
  obtain ⟨C₁, h₁⟩ := lineProj_bound
  obtain ⟨C₂, h₂⟩ := lineLead_bound
  obtain ⟨C₃, h₃⟩ := lineProj_sub_lead
  refine ⟨256 * (Cp * |C₁| + Cp * |C₃| + Cp * |C₂|), by positivity,
    fun a hf B B' b b' hb hb' => ?_⟩
  obtain ⟨hp, hp'⟩ := hphot a hf
  have ha (j : Fin 3) : a j ≠ 0 := by
    fin_cases j
    exacts [hf 0, hf 1, hf 2]
  set X := (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  have hg0 := gain_nonneg a
  have hP0 : 0 ≤ photonProd a := by unfold photonProd; positivity
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hb0' : 0 ≤ b' := (norm_nonneg _).trans (hb' 0)
  have hl₁ (ν) : ‖lineProj (fun j => path (a j)) ν‖ ≤ |C₁| * X :=
    (h₁ a ha ν).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
  have hl₂ (ν) : ‖leadProj a ν‖ ≤ |C₂| * X :=
    (h₂ a ha ν).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
  have hl₃ (ν) : ‖lineProj (fun j => path (a j)) ν - leadProj a ν‖ ≤ |C₃| * X * gain a :=
    (h₃ a ha ν).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
      (min_sum_inv_le_gain ha) (by positivity) (by positivity))
  have hm : size a = photonProd a * X := by
    rw [size, photonProd, hX]; ring
  rw [hm]
  set P := ∏ j, (sqC (photon (fun j => path (a j)) j))⁻¹
  set P' := ∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹
  set L := lineProj fun j => path (a j)
  set L' := leadProj a
  have hsum {F : (Fin 4 → Fin 4) → ℂ} {r : ℝ} (h : ∀ ν, ‖F ν‖ ≤ r) : ‖∑ ν, F ν‖ ≤ 256 * r :=
    (norm_sum_le_of_le _ fun ν _ => h ν).trans_eq (by simp)
  have hmul {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) : ‖x * y‖ ≤ r * s := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have e : P * ∑ ν, L ν * B ν - P' * ∑ ν, L' ν * B' ν =
      (P - P') * ∑ ν, L ν * B ν + P' * ∑ ν, (L ν - L' ν) * B ν +
        P' * ∑ ν, L' ν * (B ν - B' ν) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (hmul hp' (hsum fun ν => hmul (hl₁ ν) (hb ν))) (hmul hp (hsum fun ν => hmul (hl₃ ν) (hb ν))))
    (hmul hp (hsum fun ν => hmul (hl₂ ν) (hb' ν)))).trans ?_
  have q1 : 0 ≤ Cp * |C₁| * (photonProd a * X * b') := by positivity
  have q2 : 0 ≤ Cp * |C₃| * (photonProd a * X * b') := by positivity
  have q3 : 0 ≤ Cp * |C₂| * (photonProd a * X * (b * gain a)) := by positivity
  linarith

/-! ### The change of the tensor on the path -/

private theorem half_sqrt (x : ℝ) : √x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x

/-- The change of the tensor between the factors `s` and `t` at the momenta of the integrand. -/
private theorem change_on_path : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
    ∀ a : Fin 3 → Fin 4 → ℝ, a 0 ≠ 0 → ∀ ν,
      ‖box ((t : ℂ) • photon fun j => path (a j)) ν -
          box ((s : ℂ) • photon fun j => path (a j)) ν‖ ≤
        C * ((t ^ 2 - s ^ 2) / t ^ 2) * min (soft a) (√t * (1 + √‖a 0‖)) ∧
      ‖(box ((t : ℂ) • photon fun j => path (a j)) ν -
          box ((s : ℂ) • photon fun j => path (a j)) ν) -
        (box ((t : ℂ) • photon fun j => castE (a j)) ν -
          box ((s : ℂ) • photon fun j => castE (a j)) ν)‖ ≤
        C * ((t ^ 2 - s ^ 2) / t ^ 2) * min (soft a * gain a) (√t * (1 + √‖a 0‖)) := by
  obtain ⟨A, hA, hmass⟩ := Wide.box_mass
  obtain ⟨B, hB, hreal⟩ := Wide.box_mass_real
  refine ⟨4 * A + 2 * B, by positivity, fun s t hs hst ht0 ht a ha ν => ?_⟩
  set r := (t ^ 2 - s ^ 2) / t ^ 2 with hr
  have hr0 : 0 ≤ r :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs hst 2)) (by positivity)
  set k := photon fun j => path (a j) with hk
  have hT : Tame k := tame_path a
  have hre : realPart k = photon fun j => castE (a j) := realPart_photon a
  rw [← hre]
  have hR := norm_nonneg a
  have hrat := softRatio_nonneg a
  have hkR : ‖a‖ ≤ 2 * ‖realPart k‖ := by rw [hre]; exact norm_le_photon a
  have hsize (j : Fin 4) : ‖realPart k j‖ = photonSize a j := by rw [hre, norm_photon_castE]
  have hsq2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hq0 := Real.sqrt_nonneg t
  have hu0 := Real.sqrt_nonneg ‖a 0‖
  -- the bounds by the two outer photons, at momenta which are not larger
  have hbox (k' : Fin 4 → Fin 4 → ℂ) (hW : Wide k') (hn : ‖a‖ ≤ 2 * ‖k'‖)
      (h0 : ‖k' 0‖ ≤ 2 * ‖a 0‖) (h3 : ‖k' 3‖ ≤ 2 * ‖a 2‖) :
      ‖box ((t : ℂ) • k') ν - box ((s : ℂ) • k') ν‖ ≤
        A * r * 2 * softRatio a ^ (1 / 4 : ℝ) := by
    have key (j : Fin 4) (x : ℝ) (hx : ‖k' j‖ ≤ 2 * x) (hx0 : 0 ≤ x) :
        ‖box ((t : ℂ) • k') ν - box ((s : ℂ) • k') ν‖ ≤
          A * r * (4 * x / (1 + ‖a‖)) ^ (1 / 2 : ℝ) := by
      refine (hmass k' hW ν j s t hs hst ht0 ht).trans ?_
      rw [← half_sqrt]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg hA hr0)
      refine (scaled_ratio_le ht0 ht (norm_nonneg _) (norm_nonneg _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (k' j), norm_nonneg k']
    have h := box_le_softRatio (mul_nonneg hA hr0) (key 0 _ h0 (norm_nonneg _))
      (key 3 _ h3 (norm_nonneg _)) (norm_nonneg _)
    have e4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← half_sqrt, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [e4, show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num] at h
  have hk0 : ‖k 0‖ ≤ 2 * ‖a 0‖ := (hT.norm_le_real 0).trans_eq (by rw [hsize]; rfl)
  have hb1 := hbox k hT.wide (hkR.trans (by linarith [norm_realPart_le_norm k])) hk0
    ((hT.norm_le_real 3).trans_eq (by rw [hsize]; rfl))
  have hb2 := hbox (realPart k) (tame_real hT).wide hkR
    (by rw [hsize]; change ‖a 0‖ ≤ _; linarith [norm_nonneg (a 0)])
    (by rw [hsize]; change ‖a 2‖ ≤ _; linarith [norm_nonneg (a 2)])
  have hsoft : softRatio a ^ (1 / 4 : ℝ) ≤ soft a :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hrat (softRatio_le_one a) (by norm_num)
      (fun _ h => by norm_num at h)
  have hs0 := soft_nonneg a
  have hBr : 0 ≤ B * r := mul_nonneg hB hr0
  have hAr : 0 ≤ A * r := mul_nonneg hA hr0
  have hdiff : ‖k - realPart k‖ ≤ 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 hT.norm_sub_real_le_two
  -- a square root of a momentum with the factor `t`
  have small {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxc : x ≤ 2 * c) (hc : 0 ≤ c) :
      √(t * x / (1 + t * y)) ≤ √t * (2 * √c) := by
    have h1 : t * x / (1 + t * y) ≤ t * (2 * c) := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ t * (2 * c) * (t * y) := by positivity
      nlinarith
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul ht0.le, Real.sqrt_mul (by norm_num)]
    gcongr
  have hc := hreal k hT.wide ν s t hs hst ht0 ht
  constructor
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · refine hb1.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hsoft (by positivity : 0 ≤ A * r * 2)
      have h2 : 0 ≤ (2 * A + 2 * B) * r * soft a := by positivity
      linarith
    · refine (hmass k hT.wide ν 0 s t hs hst ht0 ht).trans ?_
      have h1 := mul_le_mul_of_nonneg_left
        (small (norm_nonneg (k 0)) (norm_nonneg k) hk0 (norm_nonneg _)) hAr
      have h2 : 0 ≤ (4 * A + 2 * B) * r * √t := by positivity
      have h3 : 0 ≤ (2 * A + 2 * B) * r * (√t * √‖a 0‖) := by positivity
      linarith
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · set K := (4 * A + 2 * B) * r with hK
      have hK0 : 0 ≤ K := by positivity
      have hd1 : ‖(box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν) -
          (box ((t : ℂ) • realPart k) ν - box ((s : ℂ) • realPart k) ν)‖ ≤
          K * softRatio a ^ (1 / 2 / 2 : ℝ) := by
        refine (norm_sub_le_of_le hb1 hb2).trans ?_
        rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num]
        have : 0 ≤ 2 * B * r * softRatio a ^ (1 / 4 : ℝ) := by positivity
        rw [hK]
        linarith
      have hd2 : ‖(box ((t : ℂ) • k) ν - box ((s : ℂ) • k) ν) -
          (box ((t : ℂ) • realPart k) ν - box ((s : ℂ) • realPart k) ν)‖ ≤
          K * (1 + ‖a‖) ^ (-(1 / 2) : ℝ) := by
        refine hc.trans ?_
        have h3 : t * ‖k - realPart k‖ / (1 + t * ‖k‖) ≤ 2 ^ 2 * (1 + ‖a‖)⁻¹ := by
          refine (scaled_ratio_le ht0 ht (norm_nonneg _) (norm_nonneg _)).trans ?_
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg (k - realPart k), norm_realPart_le_norm k, norm_nonneg k]
        have h4 := Real.sqrt_le_sqrt h3
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), half_sqrt (1 + ‖a‖)⁻¹,
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hBr
        have h6 : 0 ≤ 4 * A * r * (1 + ‖a‖) ^ (-(1 / 2) : ℝ) := by positivity
        rw [hK]
        linarith
      have h := interpolate (θ₁ := 1 / 2) (θ₂ := 1 / 2) (by norm_num) (by norm_num) hK0 hK0
        (norm_nonneg _) hrat (by linarith : 1 ≤ 1 + ‖a‖) hd1 hd2
      rw [← Real.rpow_add_of_nonneg hK0 (by norm_num) (by norm_num),
        show (1 / (4 * (1 / 2)) + (1 - 1 / (4 * (1 / 2))) : ℝ) = 1 by norm_num, Real.rpow_one,
        ← soft_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rpow_le_gain ha) hs0) hK0)
    · refine hc.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (small (norm_nonneg (k - realPart k)) (norm_nonneg k)
        (hdiff.trans_eq (mul_one 2).symm) zero_le_one) hBr
      rw [Real.sqrt_one] at h1
      have h2 : 0 ≤ 4 * A * r * √t := by positivity
      have h3 : 0 ≤ (4 * A + 2 * B) * r * (√t * √‖a 0‖) := by positivity
      linarith

/-- **The change of the integrand with the mass of the loop**, without the leading part. -/
theorem kernelAt_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t → t ≤ 1 →
    ∀ a : Fin 3 → Fin 4 → ℝ, (∀ i, form i a ≠ 0) →
      ‖(kernelAt t (fun j => path (a j)) - kernelAt s fun j => path (a j)) -
        (leadAt t a - leadAt s a)‖ ≤ C * ((t ^ 2 - s ^ 2) / t ^ 2) * massTail t a := by
  obtain ⟨C, hC, h⟩ := tensor_sub_lead
  obtain ⟨A, hA, hbox⟩ := change_on_path
  refine ⟨C * (2 * A), by positivity, fun s t hs hst ht0 ht a ha => ?_⟩
  set r := (t ^ 2 - s ^ 2) / t ^ 2
  have hr0 : 0 ≤ r :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs hst 2)) (by positivity)
  have hb (ν) := hbox s t hs hst ht0 ht a (ha 0) ν
  have h1 := h a ha _ _ _ _ (fun ν => (hb ν).1) fun ν => (hb ν).2
  have e : (kernelAt t (fun j => path (a j)) - kernelAt s fun j => path (a j)) -
      (leadAt t a - leadAt s a) =
      (∏ j, (sqC (photon (fun j => path (a j)) j))⁻¹) *
          ∑ ν, lineProj (fun j => path (a j)) ν *
            (box ((t : ℂ) • photon fun j => path (a j)) ν -
              box ((s : ℂ) • photon fun j => path (a j)) ν) -
        (∏ j, (sqC (photon (fun j => castE (a j)) j))⁻¹) * ∑ ν, leadProj a ν *
            (box ((t : ℂ) • photon fun j => castE (a j)) ν -
              box ((s : ℂ) • photon fun j => castE (a j)) ν) := by
    simp only [kernelAt, leadAt, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine h1.trans ?_
  have hg0 := gain_nonneg a
  have hg1 : gain a ≤ 1 := min_le_left _ _
  have h2 : min (soft a) (√t * (1 + √‖a 0‖)) * gain a ≤
      min (soft a * gain a) (√t * (1 + √‖a 0‖)) := by
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hg0) ?_
    exact (mul_le_mul (min_le_right _ _) hg1 hg0 (by positivity)).trans_eq (mul_one _)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hr0)
  rw [mul_assoc C, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3
    (A * r * min (soft a * gain a) (√t * (1 + √‖a 0‖)))) (size_nonneg a)
  rw [massTail]
  linarith

/-- The leading part has mean zero over the four cyclic permutations of the axes. -/
theorem sum_leadAt_turn {s : ℝ} (hs : 0 ≤ s) (a : Fin 3 → Fin 4 → ℝ) :
    ∑ n, leadAt s (turn n a) = 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [leadAt, box_zero]
  have hl (a : Fin 3 → Fin 4 → ℝ) :
      Tendsto (fun Λ : ℝ => leadReg 0 Λ s⁻¹ a) atTop (𝓝 (leadAt s a)) := by
    simp only [leadReg_eq, inv_inv]
    exact (tendsto_finsetProd _ fun j _ => tendsto_photonReg _).mul_const _
  have h := tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) => hl (turn n a)
  simp only [sum_leadReg_turn] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end QED.FourLoop.InnerLight

end
