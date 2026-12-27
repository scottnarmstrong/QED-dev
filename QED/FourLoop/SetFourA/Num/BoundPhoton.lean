/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundEdge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The squares of the lengths: loop denominators and the vacuum polarization

If the squares of the three lengths lie in one sector of opening `θ < π`, every combination
`1 + ∑ c_i s_i` with nonnegative coefficients is at least `cos (θ/2) (1 + ∑ c_i |s_i|)`
(`cos_mul_le_norm_one_add`). This bounds the denominators of the loop integrals and the argument of
the logarithm in the vacuum polarization `photonC`, for which two bounds are proved:
`norm_photonC_le_small` and `norm_photonC_le_large`.
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory

namespace QED.FourLoop.SetFourA.Num.Bound

/-- Reversed triangle inequality in a sector, for one plus three terms. -/
theorem cos_mul_le_norm_one_add {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) {x y z : ℂ} (hx : x ∈ Sector θ) (hy : y ∈ Sector θ)
    (hz : z ∈ Sector θ) :
    Real.cos (θ / 2) * (1 + a * ‖x‖ + b * ‖y‖ + c * ‖z‖) ≤ ‖1 + a * x + b * y + c * z‖ := by
  have p₀ := sector_cos_mul_norm_le h₀ h₁ (by simpa using ofReal_mem_sector θ zero_le_one)
  have p₁ := mul_le_mul_of_nonneg_left (sector_cos_mul_norm_le h₀ h₁ hx) ha
  have p₂ := mul_le_mul_of_nonneg_left (sector_cos_mul_norm_le h₀ h₁ hy) hb
  have p₃ := mul_le_mul_of_nonneg_left (sector_cos_mul_norm_le h₀ h₁ hz) hc
  rw [norm_one] at p₀
  set p := exp (((-(θ / 2) : ℝ) : ℂ) * I)
  have e : (p * (1 + a * x + b * y + c * z)).re =
      (p * 1).re + a * (p * x).re + b * (p * y).re + c * (p * z).re := by
    rw [← re_ofReal_mul, ← re_ofReal_mul, ← re_ofReal_mul, ← add_re, ← add_re, ← add_re]
    congr 1
    ring
  have hn : ‖p * (1 + a * x + b * y + c * z)‖ = ‖1 + a * x + b * y + c * z‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [← hn]
  refine le_trans ?_ (re_le_norm _)
  rw [e]
  linarith

/-- Nonzero elements of a sector of opening below `π` are not negative real. -/
theorem sector_subset_slitPlane {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < Real.pi) {w : ℂ}
    (hw : w ∈ Sector θ) (h : w ≠ 0) : w ∈ slitPlane := by
  obtain ⟨a, b⟩ := (mem_sector_iff h₀ h₁).1 hw
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
  rw [mem_slitPlane_iff]
  by_cases hi : w.im = 0
  · left
    rw [hi, zero_mul] at b
    have hr : 0 ≤ w.re := nonneg_of_mul_nonneg_left b hs
    refine hr.lt_of_ne fun h' ↦ h (Complex.ext h'.symm hi)
  · right
    exact hi

/-- The square of a length is admissible in the vacuum polarization: the argument of the logarithm
avoids the cut and has modulus at least `κ`. -/
structure PhotonSide (κ : ℝ) (s : ℂ) : Prop where
  /-- The argument of the logarithm is not a negative real number or zero. -/
  slit : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), 1 + v * s ∈ slitPlane
  /-- The lower bound of its modulus. -/
  lower : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), κ ≤ ‖1 + v * s‖

theorem photonSide_of_mem_sector {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < Real.pi) {s : ℂ}
    (hs : s ∈ Sector θ) : PhotonSide (Real.cos (θ / 2)) s := by
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have low : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), Real.cos (θ / 2) ≤ ‖1 + v * s‖ := by
    intro v hv
    have := cos_mul_le_norm_one_add h₀.le h₁.le hv.1 le_rfl le_rfl hs hs hs
    simp only [ofReal_zero, zero_mul, add_zero] at this
    refine le_trans ?_ this
    exact le_mul_of_one_le_right hc.le
      (by linarith [mul_nonneg hv.1 (norm_nonneg s)])
  refine ⟨fun v hv ↦ ?_, low⟩
  refine sector_subset_slitPlane h₀ h₁ (sector_add (by simpa using ofReal_mem_sector θ zero_le_one)
    (sector_smul hv.1 hs)) (norm_pos_iff.1 (hc.trans_le (low v hv)))

theorem PhotonSide.mono {κ κ' : ℝ} {s : ℂ} (h : PhotonSide κ s) (hκ : κ' ≤ κ) : PhotonSide κ' s :=
  ⟨h.slit, fun v hv ↦ hκ.trans (h.lower v hv)⟩

theorem PhotonSide.conj {κ : ℝ} {s : ℂ} (h : PhotonSide κ s) : PhotonSide κ (conj s) := by
  have e : ∀ v : ℝ, 1 + v * conj s = conj (1 + v * s) := fun v ↦ by simp
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [e, mem_slitPlane_iff, conj_re, conj_im, neg_ne_zero]
    exact mem_slitPlane_iff.1 (h.slit v hv)
  · rw [e, norm_conj]
    exact h.lower v hv

/-- The continuation of the vacuum polarization `2 ∫₀¹ u (1 - u) log (1 + u (1 - u) s) du`. -/
noncomputable def photonC (s : ℂ) : ℂ :=
  2 * ∫ u in (0 : ℝ)..1, ((u * (1 - u) : ℝ) : ℂ) * log (1 + ((u * (1 - u) : ℝ) : ℂ) * s)

theorem mul_one_sub_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u * (1 - u) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  constructor
  · exact mul_nonneg hu.1 (sub_nonneg.2 hu.2)
  · linarith [sq_nonneg (u - 1 / 2)]

theorem PhotonSide.norm_log_le {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (h : PhotonSide κ s) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 4)) : ‖log (1 + v * s)‖ ≤ v * ‖s‖ / κ := by
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * v ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    intro t ht
    exact ⟨mul_nonneg ht.1 hv.1, (mul_le_of_le_one_left hv.1 ht.2).trans hv.2⟩
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ log (1 + ((t * v : ℝ) : ℂ) * s)) ((v * s) / (1 + ((t * v : ℝ) : ℂ) * s))
      (Set.Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + ((t * v : ℝ) : ℂ) * s) (v * s) t := by
      have h0 : HasDerivAt (fun t : ℝ ↦ ((t * v : ℝ) : ℂ)) (v : ℂ) t := by
        have := ((hasDerivAt_id t).mul_const v).ofReal_comp
        simpa using this
      exact (h0.mul_const s).const_add 1
    exact (h1.clog_real (h.slit _ (hsub t ht))).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(v * s) / (1 + ((t * v : ℝ) : ℂ) * s)‖ ≤ v * ‖s‖ / κ := by
    intro t ht
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hv.1]
    exact div_le_div_of_nonneg_left (mul_nonneg hv.1 (norm_nonneg s)) hκ
      (h.lower _ (hsub t ⟨ht.1, ht.2.le⟩))
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

theorem integral_sq_mul_sq : ∫ u in (0 : ℝ)..1, (u * (1 - u)) ^ 2 = 1 / 30 := by
  have : ∀ u : ℝ, (u * (1 - u)) ^ 2 = u ^ 2 - 2 * u ^ 3 + u ^ 4 := fun u ↦ by ring
  simp_rw [this]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

theorem integral_mul_one_sub : ∫ u in (0 : ℝ)..1, u * (1 - u) = 1 / 6 := by
  have : ∀ u : ℝ, u * (1 - u) = u ^ 1 - u ^ 2 := fun u ↦ by ring
  simp_rw [this]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
  norm_num

/-- The bound for small lengths. -/
theorem norm_photonC_le_small {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (h : PhotonSide κ s) :
    ‖photonC s‖ ≤ ‖s‖ / (15 * κ) := by
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun u : ℝ ↦ ((u * (1 - u) : ℝ) : ℂ) * log (1 + ((u * (1 - u) : ℝ) : ℂ) * s))
    (g := fun u ↦ ‖s‖ / κ * (u * (1 - u)) ^ 2) zero_le_one
    (Filter.Eventually.of_forall fun u hu ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [intervalIntegral.integral_const_mul, integral_sq_mul_sq] at this
    rw [photonC, norm_mul, norm_ofNat]
    calc _ ≤ 2 * (‖s‖ / κ * (1 / 30)) := by gcongr
      _ = _ := by field_simp; ring
  · have hm := mul_one_sub_mem ⟨hu.1.le, hu.2⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg hm.1]
    have := mul_le_mul_of_nonneg_left (h.norm_log_le hκ hm) hm.1
    refine this.trans_eq ?_
    ring

/-- The bound for large lengths. -/
theorem norm_photonC_le_large {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {s : ℂ} (h : PhotonSide κ s) :
    ‖photonC s‖ ≤ (Real.pi - Real.log κ + Real.log (1 + ‖s‖ / 4)) / 3 := by
  set C := Real.pi - Real.log κ + Real.log (1 + ‖s‖ / 4) with hC
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun u : ℝ ↦ ((u * (1 - u) : ℝ) : ℂ) * log (1 + ((u * (1 - u) : ℝ) : ℂ) * s))
    (g := fun u ↦ C * (u * (1 - u))) zero_le_one
    (Filter.Eventually.of_forall fun u hu ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [intervalIntegral.integral_const_mul, integral_mul_one_sub] at this
    rw [photonC, norm_mul, norm_ofNat]
    linarith
  · have hm := mul_one_sub_mem ⟨hu.1.le, hu.2⟩
    set v := u * (1 - u)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hm.1, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hm.1
    have hlow := h.lower v hm
    have hpos := hκ.trans_le hlow
    have hup : ‖1 + (v : ℂ) * s‖ ≤ 1 + ‖s‖ / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hm.1]
      have := mul_le_mul_of_nonneg_right hm.2 (norm_nonneg s)
      linarith
    have l₁ := Real.log_le_log hκ hlow
    have l₂ := Real.log_le_log hpos hup
    have l₃ := Real.log_nonpos hκ.le hκ₁
    have l₄ : 0 ≤ Real.log (1 + ‖s‖ / 4) := Real.log_nonneg (by linarith [norm_nonneg s])
    have a := abs_arg_le_pi (1 + (v : ℂ) * s)
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    have : |Real.log ‖1 + (v : ℂ) * s‖| ≤ -Real.log κ + Real.log (1 + ‖s‖ / 4) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith

end QED.FourLoop.SetFourA.Num.Bound
