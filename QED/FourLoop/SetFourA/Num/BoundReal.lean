/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundIntegrand
public import QED.FourLoop.SetFourA.Num.BoundSmooth
public import QED.FourLoop.SetFourA.Num.Statement
public import QED.TotalProof.LblRemVars

/-!
# The complex integrand extends the real one

For a real scale and ratios in the open unit interval `weightedC`, with the square root of the area
factor, is the integrand `weighted` (`weightedC_ofReal`).
-/

@[expose] public section

open Complex Equiv Set
open QED.TotalProof.Lbl (root shrink angleZ angleRem angleTerm kernel loopFun thirdSq)

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### The electron factors -/

/-- The real value of the decay factor. -/
noncomputable def realDecay (Q : ℝ) : ℝ := √(1 + Q ^ 2 / 4) - Q / 2

theorem decay_ofReal (Q : ℝ) : decay Q = (realDecay Q : ℂ) := by
  rw [decay, realDecay, Real.sqrt_eq_rpow, ofReal_sub, ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem realDecay_mul (Q : ℝ) : realDecay Q * (√(1 + Q ^ 2 / 4) + Q / 2) = 1 := by
  have := Real.sq_sqrt (show 0 ≤ 1 + Q ^ 2 / 4 by positivity)
  rw [realDecay]
  linear_combination this

theorem realDecay_pos {Q : ℝ} (hQ : 0 < Q) : 0 < realDecay Q := by
  have h := realDecay_mul Q
  have : 0 < √(1 + Q ^ 2 / 4) + Q / 2 := by positivity
  exact pos_of_mul_pos_left (by rw [h]; exact one_pos) this.le

theorem one_sub_realDecay_sq (Q : ℝ) : 1 - realDecay Q ^ 2 = Q * realDecay Q := by
  have := realDecay_mul Q
  have e : realDecay Q = √(1 + Q ^ 2 / 4) - Q / 2 := rfl
  linear_combination -this - realDecay Q * e

theorem root_one_eq {Q : ℝ} (hQ : 0 < Q) : root Q 1 = 2 * √(1 + Q ^ 2 / 4) / Q := by
  have h : 1 + 4 * 1 ^ 2 / Q ^ 2 = (2 * √(1 + Q ^ 2 / 4) / Q) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [root, h, Real.sqrt_sq (by positivity)]

theorem shrink_one_eq {Q : ℝ} (hQ : 0 < Q) : shrink Q 1 = 1 - realDecay Q ^ 2 := by
  have h := realDecay_mul Q
  have hp : 0 < √(1 + Q ^ 2 / 4) + Q / 2 := by positivity
  rw [shrink, root_one_eq hQ, one_sub_realDecay_sq, div_eq_iff (by positivity)]
  generalize √(1 + Q ^ 2 / 4) = c at *
  field_simp
  linear_combination -2 * h

theorem angleZ_one_eq {Q₁ Q₂ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    angleZ Q₁ Q₂ 1 = realDecay Q₁ * realDecay Q₂ := by
  rw [QED.TotalProof.Lbl.angleZ_eq h₁ h₂ one_pos, shrink_one_eq h₁, shrink_one_eq h₂,
    one_sub_realDecay_sq, one_sub_realDecay_sq]
  field_simp

/-- The angle remainder as an integral. -/
theorem angleRem_eq_integral {Q₁ Q₂ t : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (ht : t ^ 2 < 1) :
    angleRem Q₁ Q₂ t 1 = shrink Q₁ 1 * shrink Q₂ 1 * ∫ v in (0 : ℝ)..1,
      v ^ 2 * (4 * t ^ 2 - 1 - 2 * t * angleZ Q₁ Q₂ 1 * v) /
        (1 - 2 * t * angleZ Q₁ Q₂ 1 * v + angleZ Q₁ Q₂ 1 ^ 2 * v ^ 2) := by
  have z₀ := QED.TotalProof.Lbl.angleZ_pos h₁ h₂ one_pos
  have z₁ := QED.TotalProof.Lbl.angleZ_lt_one h₁ h₂ one_pos
  rw [angleRem, angleTerm]
  generalize angleZ Q₁ Q₂ 1 = z at *
  generalize shrink Q₁ 1 * shrink Q₂ 1 = K
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have den : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 1 - 2 * t * z * v + z ^ 2 * v ^ 2 := by
    intro v hv
    have a : 0 ≤ z * v := mul_nonneg z₀.le hv.1
    have b : (z * v) ^ 2 * t ^ 2 ≤ (z * v) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ht.le
    have c : z * v < 1 := (mul_le_of_le_one_right z₀.le hv.2).trans_lt z₁
    have d : t ≤ 1 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one t).1 ht)).2.le
    have e := mul_le_mul_of_nonneg_left d a
    have f : 0 < (1 - z * v) ^ 2 := pow_pos (by linarith) 2
    linarith
  have key : ∫ v in (0 : ℝ)..1, z ^ 3 * (v ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v) /
      (1 - 2 * t * z * v + z ^ 2 * v ^ 2)) =
      Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / √(1 - t ^ 2) - z - t * z ^ 2 := by
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun v ↦ Real.arctan (z * v * √(1 - t ^ 2) / (1 - z * v * t)) / √(1 - t ^ 2) - z * v -
          t * (z * v) ^ 2)
        (z ^ 3 * (v ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v) /
          (1 - 2 * t * z * v + z ^ 2 * v ^ 2))) v := by
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      have c : z * v < 1 := (mul_le_of_le_one_right z₀.le hv.2).trans_lt z₁
      have i : HasDerivAt (fun v : ℝ ↦ z * v) z v := by
        simpa using (hasDerivAt_id v).const_mul z
      have a₁ := (QED.TotalProof.Lbl.hasDerivAt_angle ht (mul_nonneg z₀.le hv.1) c).comp v i
      have a₂ : HasDerivAt (fun v : ℝ ↦ t * (z * v) ^ 2) (t * (2 * (z * v) * z)) v := by
        simpa using (i.fun_pow 2).const_mul t
      refine ((a₁.sub i).sub a₂).congr_deriv ?_
      have := (den v hv).ne'
      have e : 1 - 2 * (z * v) * t + (z * v) ^ 2 = 1 - 2 * t * z * v + z ^ 2 * v ^ 2 := by ring
      rw [e]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ (den v hv).ne')
  rw [intervalIntegral.integral_const_mul] at key
  have e : Q₁ * Q₂ * (Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / (Q₁ * Q₂ * √(1 - t ^ 2))) =
      Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / √(1 - t ^ 2) := by
    field_simp
  rw [e, ← key]
  generalize ∫ v in (0 : ℝ)..1, v ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v) /
    (1 - 2 * t * z * v + z ^ 2 * v ^ 2) = J
  field_simp

theorem angleRemainder_ofReal {Q₁ Q₂ t : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (ht : t ^ 2 < 1) :
    angleRemainder ((1 - decay Q₁ ^ 2) * (1 - decay Q₂ ^ 2)) (decay Q₁ * decay Q₂) t =
      (angleRem Q₁ Q₂ t 1 : ℂ) := by
  rw [angleRem_eq_integral h₁ h₂ ht, angleRemainder, decay_ofReal, decay_ofReal, ofReal_mul,
    ← intervalIntegral.integral_ofReal, shrink_one_eq h₁, shrink_one_eq h₂, angleZ_one_eq h₁ h₂]
  push_cast
  rfl

/-! ### The powers of the lengths -/

theorem sideExponent_apply (σ : Perm (Fin 3)) (d e j : ℕ) (k : Fin 3) :
    sideExponent σ d e j (σ k) = (![(d : ℤ) - 3, (e : ℤ) - 3, -(j : ℤ)] : Fin 3 → ℤ) k := by
  rw [sideExponent, symm_apply_apply]

/-- The powers of the lengths with those of the measure. -/
theorem lengthFactor_eq {M r L : ℝ} (hM : 0 < M) (hr : 0 < r) (hL : 0 < L) (σ : Perm (Fin 3))
    {d e j p : ℕ} (hd : d ≤ 4) (he : e ≤ 4) (hj : j ≤ 2) (hp : d + e + 2 = j + p) (Q : Fin 3 → ℝ)
    (hQ : Q = ![r * M, M, L * M]) :
    (M : ℂ) ^ p * lengthFactor r L σ d e j = ((r ^ 3 * M ^ 8 * L *
      (Q (σ 0) ^ d * Q (σ 1) ^ e / (Q (σ 0) ^ 3 * Q (σ 1) ^ 3 * Q (σ 2) ^ j)) : ℝ) : ℂ) := by
  have pos : ∀ k, 0 < Q k := by
    intro k
    rw [hQ]
    fin_cases k <;> simp <;> positivity
  have a : Q (σ 0) ^ d * Q (σ 1) ^ e / (Q (σ 0) ^ 3 * Q (σ 1) ^ 3 * Q (σ 2) ^ j) =
      ∏ k, Q k ^ sideExponent σ d e j k := by
    rw [← Equiv.prod_comp σ, Fin.prod_univ_three]
    simp only [sideExponent_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [zpow_sub₀ (pos _).ne', zpow_sub₀ (pos _).ne', zpow_neg]
    have := (pos (σ 0)).ne'
    have := (pos (σ 1)).ne'
    have := (pos (σ 2)).ne'
    norm_cast
    field_simp
  have s : ∑ k, sideExponent σ d e j k = (p : ℤ) - 8 := by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    simp only [sideExponent_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  have h₀ := (sideExponent_mem σ hd he hj 0).1
  rw [a, lengthFactor, Fin.prod_univ_three, hQ]
  rw [Fin.sum_univ_three] at s
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize sideExponent σ d e j 0 = n₀ at *
  generalize sideExponent σ d e j 1 = n₁ at *
  generalize sideExponent σ d e j 2 = n₂ at *
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n₀ + 3 by omega)
  have hM' := hM.ne'
  have e₁ : M ^ p * (r ^ (n₀ + 3).toNat * L ^ (n₂ + 1)) =
      r ^ 3 * M ^ 8 * L * ((r * M) ^ n₀ * M ^ n₁ * (L * M) ^ n₂) := by
    have r₁ : r ^ (n₀ + 3).toNat = r ^ n₀ * r ^ 3 := by
      rw [hm, Int.toNat_natCast, ← zpow_natCast r m, ← hm, zpow_add₀ hr.ne']
      norm_cast
    have m₁ : M ^ p = M ^ 8 * (M ^ n₀ * M ^ n₁ * M ^ n₂) := by
      rw [← zpow_add₀ hM', ← zpow_add₀ hM', s, zpow_sub₀ hM']
      norm_cast
      field_simp
    rw [r₁, m₁, zpow_add₀ hL.ne', zpow_one, mul_zpow, mul_zpow]
    ring
  rw [← e₁]
  push_cast
  rfl

/-! ### The three lengths -/

/-- The real lengths. -/
noncomputable def sideR (M r w : ℝ) : Fin 3 → ℝ := ![r * M, M, (1 + r * w) * M]

theorem sideC_ofReal (M r w : ℝ) (k : Fin 3) : sideC M r w k = (sideR M r w k : ℂ) := by
  fin_cases k <;> simp [sideC, sideR, longRatio]

theorem sideR_pos {M r w : ℝ} (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (k : Fin 3) : 0 < sideR M r w k := by
  have := hr.1
  have := hw.1
  fin_cases k <;> simp [sideR] <;> positivity

/-- A property of three different sides, for all assignments. -/
theorem forall_perm {p : Fin 3 → Fin 3 → Fin 3 → Prop} (h₁ : p 0 1 2) (h₂ : p 0 2 1) (h₃ : p 1 0 2)
    (h₄ : p 1 2 0) (h₅ : p 2 0 1) (h₆ : p 2 1 0) (σ : Perm (Fin 3)) : p (σ 0) (σ 1) (σ 2) := by
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → p a b c := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | assumption
  exact key _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

/-- The triangle inequality is strict. -/
theorem sideR_triangle {M r w : ℝ} (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (σ : Perm (Fin 3)) : sideR M r w (σ 0) < sideR M r w (σ 1) + sideR M r w (σ 2) := by
  have a := mul_pos hr.1 hM
  have b := mul_lt_mul_of_pos_right hr.2 hM
  have c := mul_pos a hw.1
  have d := mul_lt_mul_of_pos_left hw.2 a
  refine forall_perm (p := fun a b c ↦ sideR M r w a < sideR M r w b + sideR M r w c)
    ?_ ?_ ?_ ?_ ?_ ?_ σ <;> simp [sideR] <;> linarith

theorem outerCos_sq_lt {Q₁ Q₂ Q₃ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (h₃ : 0 < Q₃)
    (h : Q₃ < Q₁ + Q₂) (h' : Q₁ < Q₂ + Q₃) (h'' : Q₂ < Q₁ + Q₃) : outerCos Q₁ Q₂ Q₃ ^ 2 < 1 := by
  have p : 0 < 2 * Q₁ * Q₂ := by positivity
  rw [sq_lt_one_iff_abs_lt_one, abs_lt, outerCos, lt_div_iff₀ p, div_lt_iff₀ p]
  constructor
  · have := mul_pos (sub_pos.2 h') (sub_pos.2 h'')
    linarith
  · have := mul_pos (sub_pos.2 h) (show 0 < Q₁ + Q₂ + Q₃ by positivity)
    linarith

theorem thirdSq_outerCos {Q₁ Q₂ Q₃ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    thirdSq Q₁ Q₂ (outerCos Q₁ Q₂ Q₃) = Q₃ ^ 2 := by
  rw [thirdSq, outerCos]
  field_simp
  ring

theorem cosineC_ofReal {M r w : ℝ} (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (σ : Perm (Fin 3)) : cosineC r w (σ 2) =
      (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2)) : ℂ) := by
  have hr₀ := hr.1
  have hL : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have hL' : 1 + w * r ≠ 0 := by rw [mul_comm]; exact hL.ne'
  have e₁ : cosShortMiddle r w = ((w - r * (1 - w ^ 2) / 2 : ℝ) : ℂ) := by
    rw [cosShortMiddle]; push_cast; rfl
  have e₂ : cosShortLong r w = ((-w - r * (1 - w ^ 2) / (2 * (1 + r * w)) : ℝ) : ℂ) := by
    rw [cosShortLong, longRatio]; push_cast; rfl
  have e₃ : cosMiddleLong r w = ((-1 + r ^ 2 * (1 - w ^ 2) / (2 * (1 + r * w)) : ℝ) : ℂ) := by
    rw [cosMiddleLong, longRatio]; push_cast; rfl
  refine forall_perm (p := fun a b c ↦ cosineC r w c =
    (outerCos (sideR M r w a) (sideR M r w b) (sideR M r w c) : ℂ)) ?_ ?_ ?_ ?_ ?_ ?_ σ <;>
  simp only [cosineC, sideR, outerCos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    e₁, e₂, e₃] <;>
  · refine congrArg _ ?_
    field_simp
    ring

/-! ### The integrand -/

theorem outerCos_sides_lt {M r w : ℝ} (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (σ : Perm (Fin 3)) :
    outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2)) ^ 2 < 1 := by
  have p := sideR_pos hM hr hw
  have tri : ∀ τ : Perm (Fin 3), _ := sideR_triangle hM hr hw
  refine outerCos_sq_lt (p _) (p _) (p _) ?_ ?_ ?_
  · have := tri (σ * (Equiv.swap 0 2))
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]
      at this
    linarith
  · exact tri σ
  · have := tri (σ * (Equiv.swap 0 1))
    simpa only [Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]
      using this

theorem ofReal_sum_map {ι : Type*} (l : List ι) (f : ι → ℝ) :
    (((l.map f).sum : ℝ) : ℂ) = (l.map fun a ↦ (f a : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- One row of the electron line. -/
theorem electronC_ofReal {M r w : ℝ} (hM : 0 < M) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (σ : Perm (Fin 3)) (i : Fin 12) :
    (M : ℂ) ^ scalePower i * electronC M r w σ i = ((r ^ 3 * M ^ 8 * (1 + r * w) *
      kernel (sideR M r w (σ 0)) (sideR M r w (σ 1))
        (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2))) 1 i : ℝ) : ℂ) := by
  have p := sideR_pos hM hr hw
  have hL : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have ht := outerCos_sides_lt hM hr hw σ
  have hk := QED.TotalProof.Lbl.kernel_eq_numer (p (σ 0)) (p (σ 1)) one_pos ht i
  have hS := thirdSq_outerCos (Q₃ := sideR M r w (σ 2)) (p (σ 0)) (p (σ 1))
  rw [thirdSq] at hS
  have hden : QED.TotalProof.Lbl.denom (sideR M r w (σ 0)) (sideR M r w (σ 1))
      (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2))) i =
      sideR M r w (σ 2) ^ thirdPower i := by
    fin_cases i <;> simp [QED.TotalProof.Lbl.denom, thirdPower, hS]
  rw [hden, one_pow, one_mul] at hk
  have hk' : kernel (sideR M r w (σ 0)) (sideR M r w (σ 1))
      (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2))) 1 i =
      QED.TotalProof.Lbl.numer (shrink (sideR M r w (σ 0)) 1) (shrink (sideR M r w (σ 1)) 1)
        (angleZ (sideR M r w (σ 0)) (sideR M r w (σ 1)) 1)
        (angleRem (sideR M r w (σ 0)) (sideR M r w (σ 1))
          (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2))) 1)
        (outerCos (sideR M r w (σ 0)) (sideR M r w (σ 1)) (sideR M r w (σ 2)))
        (sideR M r w (σ 0)) (sideR M r w (σ 1)) i /
      (sideR M r w (σ 0) ^ 3 * sideR M r w (σ 1) ^ 3 * sideR M r w (σ 2) ^ thirdPower i) := by
    have := (p (σ 0)).ne'
    have := (p (σ 1)).ne'
    rw [eq_div_iff (by have := p (σ 2); positivity)]
    have h2 := (pow_pos (p (σ 2)) (thirdPower i)).ne'
    rw [eq_div_iff h2] at hk
    linear_combination hk
  rw [hk', ← numTerms_eval, electronC]
  simp only [sideC_ofReal, cosineC_ofReal hM hr hw σ, angleRemainder_ofReal (p (σ 0)) (p (σ 1)) ht]
  simp only [decay_ofReal]
  have s : ∀ k, (1 : ℂ) - (realDecay (sideR M r w k) : ℂ) ^ 2 = (shrink (sideR M r w k) 1 : ℝ) := by
    intro k
    rw [shrink_one_eq (p k)]
    push_cast
    rfl
  rw [s, s, ← ofReal_mul, ← angleZ_one_eq (p (σ 0)) (p (σ 1)), ← List.sum_map_mul_left]
  rw [div_eq_mul_inv, ← List.sum_map_mul_right, ← List.sum_map_mul_left, ofReal_sum_map]
  refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
  obtain ⟨hd, he⟩ := numTerms_small i a ha
  have hj : thirdPower i ≤ 2 := by
    rw [thirdPower]
    split_ifs <;> norm_num
  have hdeg : a.d + a.e + 2 = thirdPower i + scalePower i := by
    have := numTerms_degree i a ha
    rw [thirdPower, scalePower]
    split_ifs at this ⊢ <;> omega
  have l := lengthFactor_eq hM hr.1 hL σ hd he hj hdeg _ rfl
  have hr' : longRatio (r : ℂ) w = ((1 + r * w : ℝ) : ℂ) := by rw [longRatio]; push_cast; rfl
  rw [Poly.eval_ofReal, hr', mul_left_comm, l, ← ofReal_mul]
  refine congrArg _ ?_
  rw [div_eq_mul_inv]
  simp only [sideR]
  ring

/-- **The complex integrand extends the real one.** -/
theorem weightedC_ofReal {x r w : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    weightedC (Real.exp x : ℝ) r w (√(areaFactor r w) : ℝ) = (weighted x r w : ℂ) := by
  have hM := Real.exp_pos x
  have hs : sideLen x r w = sideR (Real.exp x) r w := by
    funext k
    fin_cases k <;> simp [sideLen, ratioLen, sideR, mul_comm]
  have p := sideR_pos hM hr hw
  have hph : photonSumC (Real.exp x : ℝ) r w = (photonWeight x r w : ℂ) := by
    rw [photonSumC, photonWeight, ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sideC_ofReal, ← ofReal_pow, photonC_ofReal (sq_nonneg _), hs]
  have hloop : ∀ σ i, loopOrderC (Real.exp x : ℝ) r w σ i =
      (loopFun (sideR (Real.exp x) r w (σ 0)) (sideR (Real.exp x) r w (σ 1))
        (outerCos (sideR (Real.exp x) r w (σ 0)) (sideR (Real.exp x) r w (σ 1))
          (sideR (Real.exp x) r w (σ 2))) i : ℂ) := by
    intro σ i
    rw [← loopFunC_ofReal (p _) (p _) (outerCos_sides_lt hM hr hw σ),
      thirdSq_outerCos (p _) (p _), loopOrderC, sideC_ofReal, sideC_ofReal, sideC_ofReal]
    push_cast
    rfl
  rw [weightedC, hph, weighted, jacobian, sixSum, ofReal_mul]
  congr 1
  simp only [electronC_ofReal hM hr hw, hloop, orderTerm, hs]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end QED.FourLoop.SetFourA.Num.Bound
