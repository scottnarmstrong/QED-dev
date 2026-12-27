/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonPlaces
public import QED.FourLoop.SetFour.OpenSoft
public import QED.FourLoop.SetFour.OpenPhotonSize
public import QED.TotalProof.LblWordDirac

/-!
# Group IV(c): the inner photon around all three vertices

At large `s` this place has the infrared logarithm, `-1/(2s)` times the line without the inner
photon, which cancels against the charge counterterm `waveOne`.

* `sum_gamma_sandwich`: between the two projectors on the mass shell the photon gives `-4`;
* `around_remainder`: the integrand is `-4 / D(l)²` times the line without the inner photon, up to
  a remainder which has one more power of the shift;
* `around_large`: the sum with the counterterm for `s ≥ 1`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl (gammaE numE castE sqE restE pauliE electronDen electronLine slashE)
open QED.TotalProof.Lbl.Word (gammaE_anticomm)

namespace QED.FourLoop.OpenPhoton

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### On the mass shell -/

/-- The projector on the mass shell. -/
noncomputable def shellProj : Mat := numE 1 (restE 1)

theorem shellProj_eq : shellProj = 1 + I • gammaE 0 := by
  simp [shellProj, numE, slashE, restE, Fin.sum_univ_four, sub_eq_add_neg]

private theorem gamma_zero_sq : gammaE 0 * gammaE 0 = -(1 : Mat) := by
  have h := gammaE_anticomm 0 0
  rw [ite_eq_left rfl, ← two_smul ℂ, neg_smul] at h
  have := congrArg (fun M : Mat => (2⁻¹ : ℂ) • M) h
  simpa [smul_smul] using this

private theorem gamma_swap {j : Fin 4} (hj : j ≠ 0) :
    gammaE 0 * gammaE j = -(gammaE j * gammaE 0) := by
  have h := gammaE_anticomm 0 j
  rw [ite_eq_right hj.symm, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem shell_gamma_zero : shellProj * gammaE 0 * shellProj = (-2 * I) • shellProj := by
  have h := gamma_zero_sq
  rw [shellProj_eq]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h, smul_add,
    smul_neg, smul_smul, neg_mul]
  match_scalars
  · linear_combination (1 : ℂ) * I_sq
  · ring

theorem shell_gamma_succ {j : Fin 4} (hj : j ≠ 0) : shellProj * gammaE j * shellProj = 0 := by
  have h := gamma_zero_sq
  have h1 : (1 + I • gammaE 0) * gammaE j = gammaE j * (1 - I • gammaE 0) := by
    rw [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, gamma_swap hj, smul_neg,
      sub_eq_add_neg]
  have h2 : (1 - I • gammaE 0) * (1 + I • gammaE 0) = 0 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, h, I_mul_I,
      neg_smul, one_smul, neg_neg]
    abel
  rw [shellProj_eq, h1, mul_assoc, h2, mul_zero]

/-- **The soft photon between two projectors.** -/
theorem sum_gamma_sandwich (X₁ X₃ : Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ ν, lineWord ![gammaE ν * shellProj, X₁, X₃, shellProj * gammaE ν] a u ρ =
      -4 * lineWord ![1, X₁, X₃, 1] a u ρ := by
  set K := gammaE ρ * gammaE u - gammaE u * gammaE ρ
  set Y := gammaE (a 0) * X₁ * gammaE (a 1) * X₃ * gammaE (a 2) with hY
  have hP : pauliE 1 u ρ = shellProj * K * shellProj := rfl
  have e (ν : Fin 4) : lineWord ![gammaE ν * shellProj, X₁, X₃, shellProj * gammaE ν] a u ρ =
      trace ((shellProj * gammaE ν * shellProj) * Y * (shellProj * gammaE ν * shellProj) * K) := by
    simp only [lineWord, cons_val_zero, cons_val_one, cons_val, hP]
    rw [trace_mul_comm ((shellProj * gammaE ν * shellProj) * Y *
      (shellProj * gammaE ν * shellProj)) K]
    have : gammaE ν * shellProj * gammaE (a 0) * X₁ * gammaE (a 1) * X₃ * gammaE (a 2) *
        (shellProj * gammaE ν) * (shellProj * K * shellProj) =
        (gammaE ν * shellProj * Y * (shellProj * gammaE ν * shellProj)) * (K * shellProj) := by
      simp only [hY, mul_assoc]
    rw [this, trace_mul_comm]
    simp only [mul_assoc]
  have e1 : lineWord ![1, X₁, X₃, 1] a u ρ = trace (shellProj * Y * shellProj * K) := by
    simp only [lineWord, cons_val_zero, cons_val_one, cons_val, hP, one_mul, mul_one]
    have : gammaE (a 0) * X₁ * gammaE (a 1) * X₃ * gammaE (a 2) * (shellProj * K * shellProj) =
        (Y * shellProj * K) * shellProj := by simp only [hY, mul_assoc]
    rw [this, trace_mul_comm]
    simp only [mul_assoc]
  simp only [e, Fin.sum_univ_four, shell_gamma_zero, shell_gamma_succ (by decide : (1 : Fin 4) ≠ 0),
    shell_gamma_succ (by decide : (2 : Fin 4) ≠ 0), shell_gamma_succ (by decide : (3 : Fin 4) ≠ 0)]
  simp only [zero_mul, trace_zero, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_eq_mul, e1]
  linear_combination (4 * trace (shellProj * Y * shellProj * K)) * I_sq

/-- The line without the inner photon as a word. -/
theorem electronLine_word (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine 1 k₁ k₃ a u ρ = lineWord ![1, lineProp k₁, lineProp k₃, 1] a u ρ := by
  simp only [electronLine, lineWord, cons_val_zero, cons_val_one, cons_val, one_mul, mul_one,
    lineProp, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-! ### The remainder -/

theorem norm_shellProj_le : ‖shellProj‖ ≤ 8 * gammaSize := by
  have h := norm_numE_cast_le 0
  have e : restE 1 - castE 0 = restE 1 := by funext μ; simp [castE]
  rw [e, norm_zero, add_zero, mul_one] at h
  exact h

theorem propAt_eq (z : Fin 4 → ℂ) : propAt z = (denAt z)⁻¹ • (shellProj + slashE z) := by
  have := numE_sub 0 z
  rw [zero_add, sub_zero] at this
  rw [propAt, this, shellProj]

theorem propAt_segment (κ : Fin 4 → E4) {r : Fin 4} (h : κ r = 0) (z : Fin 4 → ℂ) :
    propAt (castE (κ r) + z) = propAt z := by
  congr 1; funext μ; simp [castE, h]

/-- The word of the place `(0, 3)`. -/
theorem wordAt_around (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (z : Fin 4 → ℂ) :
    wordAt (0, 3) (segment k₁ k₃) a u ρ z = ∑ ν, lineWord ![gammaE ν * propAt z,
      propAt (castE k₁ + z), propAt (castE k₃ + z), propAt z * gammaE ν] a u ρ := by
  refine Finset.sum_congr rfl fun ν _ => congrArg (fun S => lineWord S a u ρ) ?_
  have h0 := propAt_segment (segment k₁ k₃) (r := 0) rfl z
  have h3 := propAt_segment (segment k₁ k₃) (r := 3) rfl z
  funext r
  fin_cases r
  · simpa [dressedAt, bare] using congrArg (gammaE ν * ·) h0
  · simp [dressedAt, segment]
  · simp [dressedAt, segment]
  · simpa [dressedAt, bare] using congrArg (· * gammaE ν) h3

theorem lineWord_split (Q Q' X₁ X₃ S₁ S₃ : Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineWord ![Q, X₁, X₃, Q'] a u ρ = lineWord ![Q, S₁, S₃, Q'] a u ρ +
      (lineWord ![Q, X₁ - S₁, X₃, Q'] a u ρ + lineWord ![Q, S₁, X₃ - S₃, Q'] a u ρ) := by
  simp only [lineWord, cons_val_zero, cons_val_one, cons_val, mul_sub, sub_mul, trace_sub]
  ring

theorem lineWord_ends (P T G S₁ S₃ : Mat) (d : ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineWord ![G * (d • (P + T)), S₁, S₃, (d • (P + T)) * G] a u ρ =
      d ^ 2 * lineWord ![G * P, S₁, S₃, P * G] a u ρ +
        d ^ 2 * (lineWord ![G * T, S₁, S₃, (P + T) * G] a u ρ +
          lineWord ![G * P, S₁, S₃, T * G] a u ρ) := by
  simp only [lineWord, cons_val_zero, cons_val_one, cons_val, mul_add, add_mul, smul_add,
    mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
  ring

/-- **The integrand without its infrared part**, on the shifted path. -/
theorem around_remainder : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ k₁ k₃ : E4, k₁ ≠ 0 →
    k₃ ≠ 0 → ∀ a u ρ l, ‖wordAt (0, 3) (segment k₁ k₃) a u ρ (lower η l) +
      4 * electronLine 1 k₁ k₃ a u ρ * (denAt (lower η l) ^ 2)⁻¹‖ ≤
        C * (lineRatio k₁ * lineRatio k₃ * (η⁻¹ * ((η + soft k₁)⁻¹ + (η + soft k₃)⁻¹))) *
          (1 + ratio η l) ^ 9 := by
  obtain ⟨C, hC, hw⟩ := norm_lineWord_le
  have hg := one_le_gammaSize
  refine ⟨4 * C * (10 ^ 12 * gammaSize ^ 6), by positivity, fun η h0 h1 k₁ k₃ hk₁ hk₃ a u ρ l => ?_⟩
  set R := 1 + ratio η l with hR
  have R1 : 1 ≤ R := by linarith [ratio_nonneg η l]
  set z := lower η l
  set P₁ := lineRatio k₁
  set P₃ := lineRatio k₃
  have p1 : 0 ≤ P₁ := lineRatio_nonneg k₁
  have p3 : 0 ≤ P₃ := lineRatio_nonneg k₃
  have s1 : 0 ≤ soft k₁ := le_min zero_le_one (norm_nonneg _)
  have s3 : 0 ≤ soft k₃ := le_min zero_le_one (norm_nonneg _)
  have t1 : soft k₁ ≤ 1 := min_le_left _ _
  have m {A B : Mat} {x y : ℝ} (h : ‖A‖ ≤ x) (h' : ‖B‖ ≤ y) : ‖A * B‖ ≤ x * y :=
    (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  -- the sizes of the pieces
  have hd : ‖(denAt z)⁻¹‖ ≤ 10 * R / η := by
    have := denAt_inv_le h0 h1 0 l
    simpa [electronDen, castE, sqE] using this
  have hP := norm_shellProj_le
  have hT : ‖slashE z‖ ≤ 3 * gammaSize * η * R :=
    (norm_slashE_sum_le _).trans ((mul_le_mul_of_nonneg_left (sum_lower_le h0 l)
      (by linarith)).trans (le_of_eq (by ring)))
  have hPT : ‖shellProj + slashE z‖ ≤ 10 * gammaSize * R := by
    refine (norm_add_le _ _).trans ((add_le_add hP hT).trans ?_)
    have : gammaSize * η * R ≤ gammaSize * (1 / 2) * R := by gcongr
    nlinarith
  have hQ : ‖propAt z‖ ≤ 100 * gammaSize * η⁻¹ * R ^ 2 := by
    rw [propAt_eq, norm_smul]
    refine (mul_le_mul hd hPT (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have hS₁ := norm_lineProp_le k₁
  have hS₃ := norm_lineProp_le k₃
  have hD₁ := norm_propAt_sub_le h0 h1 hk₁ l
  have hD₃ := norm_propAt_sub_le h0 h1 hk₃ l
  have hX₃ : ‖propAt (castE k₃ + z)‖ ≤ 160 * gammaSize * P₃ * R ^ 2 := by
    refine (norm_propAt_le h0 h1 k₃ l).trans ?_
    have := softSize_le_lineRatio h0.le hk₃
    gcongr
  -- the algebra
  have e : wordAt (0, 3) (segment k₁ k₃) a u ρ z +
      4 * electronLine 1 k₁ k₃ a u ρ * (denAt z ^ 2)⁻¹ =
      ∑ ν, ((lineWord ![gammaE ν * propAt z, propAt (castE k₁ + z) - lineProp k₁,
          propAt (castE k₃ + z), propAt z * gammaE ν] a u ρ +
        lineWord ![gammaE ν * propAt z, lineProp k₁, propAt (castE k₃ + z) - lineProp k₃,
          propAt z * gammaE ν] a u ρ) +
        (denAt z)⁻¹ ^ 2 * (lineWord ![gammaE ν * slashE z, lineProp k₁, lineProp k₃,
            (shellProj + slashE z) * gammaE ν] a u ρ +
          lineWord ![gammaE ν * shellProj, lineProp k₁, lineProp k₃, slashE z * gammaE ν]
            a u ρ)) := by
    have h := sum_gamma_sandwich (lineProp k₁) (lineProp k₃) a u ρ
    rw [← electronLine_word] at h
    rw [wordAt_around]
    have e1 (ν : Fin 4) := lineWord_split (gammaE ν * propAt z) (propAt z * gammaE ν)
      (propAt (castE k₁ + z)) (propAt (castE k₃ + z)) (lineProp k₁) (lineProp k₃) a u ρ
    have e2 (ν : Fin 4) := lineWord_ends shellProj (slashE z) (gammaE ν) (lineProp k₁)
      (lineProp k₃) (denAt z)⁻¹ a u ρ
    simp only [← propAt_eq] at e2
    simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, h]
    rw [← inv_pow]
    ring
  rw [e]
  have g (ν : Fin 4) := norm_gammaE_size_le ν
  set E := P₁ * P₃ * (η⁻¹ * ((η + soft k₁)⁻¹ + (η + soft k₃)⁻¹)) with hE
  have x1 : η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₁)⁻¹) ≤ E := by
    rw [inv_mul_cancel₀ h0.ne', one_mul, hE]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have x3 : η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₃)⁻¹) ≤ E := by
    rw [inv_mul_cancel₀ h0.ne', one_mul, hE]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have x0 : η⁻¹ * (P₁ * P₃) ≤ 2 * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left x1 (by norm_num))
    rw [inv_mul_cancel₀ h0.ne', one_mul]
    have : 1 ≤ 2 * (η + soft k₁)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    calc η⁻¹ * (P₁ * P₃) = η⁻¹ * (P₁ * P₃) * 1 := by ring
      _ ≤ η⁻¹ * (P₁ * P₃) * (2 * (η + soft k₁)⁻¹) := by gcongr
      _ = _ := by ring
  have E0 : 0 ≤ E := by positivity
  have one (ν : Fin 4) : ‖(lineWord ![gammaE ν * propAt z, propAt (castE k₁ + z) - lineProp k₁,
          propAt (castE k₃ + z), propAt z * gammaE ν] a u ρ +
        lineWord ![gammaE ν * propAt z, lineProp k₁, propAt (castE k₃ + z) - lineProp k₃,
          propAt z * gammaE ν] a u ρ) +
        (denAt z)⁻¹ ^ 2 * (lineWord ![gammaE ν * slashE z, lineProp k₁, lineProp k₃,
            (shellProj + slashE z) * gammaE ν] a u ρ +
          lineWord ![gammaE ν * shellProj, lineProp k₁, lineProp k₃, slashE z * gammaE ν]
            a u ρ)‖ ≤ C * (10 ^ 12 * gammaSize ^ 6) * E * R ^ 9 := by
    have w {A₀ A₁ A₂ A₃ : Mat} {x₀ x₁ x₂ x₃ : ℝ} (b₀ : ‖A₀‖ ≤ x₀) (b₁ : ‖A₁‖ ≤ x₁)
        (b₂ : ‖A₂‖ ≤ x₂) (b₃ : ‖A₃‖ ≤ x₃) :
        ‖lineWord ![A₀, A₁, A₂, A₃] a u ρ‖ ≤ C * (x₀ * x₁ * x₂ * x₃) := by
      have y₀ := (norm_nonneg _).trans b₀
      have y₁ := (norm_nonneg _).trans b₁
      have y₂ := (norm_nonneg _).trans b₂
      refine (hw _ a u ρ).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact mul_le_mul (mul_le_mul (mul_le_mul b₀ b₁ (norm_nonneg _) y₀) b₂ (norm_nonneg _)
        (mul_nonneg y₀ y₁)) b₃ (norm_nonneg _) (mul_nonneg (mul_nonneg y₀ y₁) y₂)
    have w1 := w (m (g ν) hQ) hD₁ hX₃ (m hQ (g ν))
    have w2 := w (m (g ν) hQ) hS₁ hD₃ (m hQ (g ν))
    have w3 := w (m (g ν) hT) hS₁ hS₃ (m hPT (g ν))
    have w4 := w (m (g ν) hP) hS₁ hS₃ (m hT (g ν))
    have hd2 : ‖(denAt z)⁻¹ ^ 2‖ ≤ (10 * R / η) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add w1 w2))
      ((norm_mul_le _ _).trans (mul_le_mul hd2 ((norm_add_le _ _).trans (add_le_add w3 w4))
        (norm_nonneg _) (by positivity)))).trans ?_)
    have r7 : R ^ 7 ≤ R ^ 9 := pow_le_pow_right₀ R1 (by norm_num)
    have r4 : R ^ 4 ≤ R ^ 9 := pow_le_pow_right₀ R1 (by norm_num)
    have r3 : R ^ 3 ≤ R ^ 9 := pow_le_pow_right₀ R1 (by norm_num)
    have q : 0 ≤ C * gammaSize ^ 6 := by positivity
    have v1 : C * gammaSize ^ 6 * ((η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₁)⁻¹)) * R ^ 9) ≤
        C * gammaSize ^ 6 * (E * R ^ 9) := by gcongr
    have v2 : C * gammaSize ^ 6 * ((η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₃)⁻¹)) * R ^ 7) ≤
        C * gammaSize ^ 6 * (E * R ^ 9) := by gcongr
    have v3 : C * gammaSize ^ 6 * (η⁻¹ * (P₁ * P₃) * R ^ 4) ≤
        C * gammaSize ^ 6 * (2 * E * R ^ 9) := by gcongr
    have v4 : C * gammaSize ^ 6 * (η⁻¹ * (P₁ * P₃) * R ^ 3) ≤
        C * gammaSize ^ 6 * (2 * E * R ^ 9) := by gcongr
    have E9 : 0 ≤ C * gammaSize ^ 6 * (E * R ^ 9) := by positivity
    have id : C * (gammaSize * (100 * gammaSize * η⁻¹ * R ^ 2) *
          (10000 * gammaSize * (η / (η + soft k₁)) * lineRatio k₁ * R ^ 3) *
          (160 * gammaSize * P₃ * R ^ 2) * (100 * gammaSize * η⁻¹ * R ^ 2 * gammaSize)) +
        C * (gammaSize * (100 * gammaSize * η⁻¹ * R ^ 2) * (8 * gammaSize * lineRatio k₁) *
          (10000 * gammaSize * (η / (η + soft k₃)) * lineRatio k₃ * R ^ 3) *
          (100 * gammaSize * η⁻¹ * R ^ 2 * gammaSize)) +
        (10 * R / η) ^ 2 * (C * (gammaSize * (3 * gammaSize * η * R) *
          (8 * gammaSize * lineRatio k₁) * (8 * gammaSize * lineRatio k₃) *
          (10 * gammaSize * R * gammaSize)) + C * (gammaSize * (8 * gammaSize) *
          (8 * gammaSize * lineRatio k₁) * (8 * gammaSize * lineRatio k₃) *
          (3 * gammaSize * η * R * gammaSize))) =
        16 * 10 ^ 9 * (C * gammaSize ^ 6 *
          ((η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₁)⁻¹)) * R ^ 9)) +
        8 * 10 ^ 8 * (C * gammaSize ^ 6 *
          ((η⁻¹ * η * (P₁ * P₃) * (η⁻¹ * (η + soft k₃)⁻¹)) * R ^ 7)) +
        192000 * (C * gammaSize ^ 6 * (η⁻¹ * (P₁ * P₃) * R ^ 4)) +
        153600 * (C * gammaSize ^ 6 * (η⁻¹ * (P₁ * P₃) * R ^ 3)) := by
      have hn : η ≠ 0 := h0.ne'
      have hn1 : η + soft k₁ ≠ 0 := by positivity
      have hn3 : η + soft k₃ ≠ 0 := by positivity
      simp only [P₁, P₃]
      field_simp
      ring
    rw [id]
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => one ν).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### The bound for `s ≥ 1` -/

theorem soft_mem {k : E4} (hk : k ≠ 0) : soft k ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min one_pos (lt_of_lt_of_le (by positivity) (sq_norm_le k)), min_le_left _ _⟩

/-- The loss of the bounds for `s ≥ 1`. -/
theorem soft_rpow_le {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) :
    1 ≤ (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) ∧
      soft k₁ ^ (-(1 / 8) : ℝ) ≤ (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) ∧
      soft k₃ ^ (-(1 / 8) : ℝ) ≤ (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) := by
  obtain ⟨a0, a1⟩ := soft_mem h₁
  obtain ⟨b0, b1⟩ := soft_mem h₃
  have h : 0 < soft k₁ * soft k₃ := mul_pos a0 b0
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos h
    ((mul_le_of_le_one_right a0.le b1).trans a1) (by norm_num),
    Real.rpow_le_rpow_of_nonpos h ?_ (by norm_num), Real.rpow_le_rpow_of_nonpos h ?_ (by norm_num)⟩
  · exact mul_le_of_le_one_right a0.le b1
  · exact mul_le_of_le_one_left b0.le a1

theorem lineSize_eq (k₁ k₃ : E4) : lineSize k₁ k₃ = lineRatio k₁ * lineRatio k₃ := by
  rw [lineSize, lineRatio, lineRatio, div_mul_div_comm]

theorem norm_electronLine_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ a u ρ,
    ‖electronLine 1 k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ := by
  obtain ⟨C, hC, hw⟩ := norm_lineWord_le
  have hg := one_le_gammaSize
  refine ⟨C * (8 * gammaSize) ^ 2, by positivity, fun k₁ k₃ a u ρ => ?_⟩
  have h1 : ‖(1 : Mat)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    simp [Matrix.one_apply, apply_ite]
  have p1 := lineRatio_nonneg k₁
  have p3 := lineRatio_nonneg k₃
  rw [electronLine_word, lineSize_eq]
  refine (hw _ a u ρ).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine (mul_le_mul (mul_le_mul (mul_le_mul h1 (norm_lineProp_le k₁) (norm_nonneg _) zero_le_one)
    (norm_lineProp_le k₃) (norm_nonneg _) (by positivity)) h1 (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))

/-- **The infrared cancellation**: the photon around all three vertices together with the charge
counterterm, for `s ≥ 1`. -/
theorem around_large : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ, ∀ s : ℝ, 1 ≤ s →
    ‖chordLine s (0, 3) k₁ k₃ a u ρ + waveOne s * electronLine 1 k₁ k₃ a u ρ‖ ≤
      C * lineSize k₁ k₃ * (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := around_remainder
  obtain ⟨C₂, hC₂, h₂⟩ := norm_electronLine_le
  obtain ⟨C₃, h₃⟩ := waveOne_sub_soft
  obtain ⟨C₄, hC₄, h₄⟩ := step_power
  have hm := moment_nonneg 9
  refine ⟨moment 9 * C₁ * (2 * C₄) + C₂ * |C₃|, by positivity,
    fun k₁ k₃ hk₁ hk₃ a u ρ s hs => ?_⟩
  have s0 : 0 < s := by linarith
  have e0 := step_pos hs
  have e1 := step_le hs
  set T := electronLine 1 k₁ k₃ a u ρ with hT
  set L := lineSize k₁ k₃ with hL
  have L0 : 0 ≤ L := by
    rw [hL, lineSize_eq]; exact mul_nonneg (lineRatio_nonneg _) (lineRatio_nonneg _)
  set W := (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) with hW
  obtain ⟨w1, w2, w3⟩ := soft_rpow_le hk₁ hk₃
  rw [← hW] at w1 w2 w3
  have S0 : 0 ≤ s ^ (-(17 / 16) : ℝ) := by positivity
  -- the double pole on the shifted path
  have csq : Continuous fun l : E4 => (denAt (lower (step s) l) ^ 2)⁻¹ := by
    have := continuous_lower (step s)
    have hd : Continuous fun l : E4 => denAt (lower (step s) l) := by unfold denAt; fun_prop
    exact (hd.pow 2).inv₀ fun l => pow_ne_zero 2 (denAt_lower_ne e0 e1 l)
  have bsq (l : E4) : ‖(denAt (lower (step s) l) ^ 2)⁻¹‖ ≤
      (10 / step s) ^ 2 * (1 + ratio (step s) l) ^ 2 := by
    have := denAt_inv_le e0 e1 0 l
    rw [← inv_pow, norm_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (by simpa using this) (le_of_eq ?_)) 2
    simp [electronDen, sqE]; ring
  have isq := (gauss_lower_bound (F := fun z => (denAt z ^ 2)⁻¹) hs 2 csq bsq).1
  obtain ⟨rsq, vsq⟩ := soft_square s0
  have rsq' : Integrable fun l : E4 => gaussAt s (castE l) * (denAt (castE l) ^ 2)⁻¹ := by
    simpa only [gaussAt_cast, denAt_cast] using rsq
  have shift₂ := integral_square_lower s0 e0.le e1 rsq' isq
  simp only [gaussAt_cast, denAt_cast] at shift₂
  -- the remainder on the shifted path
  obtain ⟨iF, bF⟩ := gauss_lower_bound (F := fun z => wordAt (0, 3) (segment k₁ k₃) a u ρ z +
    4 * T * (denAt z ^ 2)⁻¹) hs 9
      ((continuous_wordAt_lower e0 e1 _ _ a u ρ).add (continuous_const.mul csq))
      fun l => h₁ _ e0 e1 k₁ k₃ hk₁ hk₃ a u ρ l
  have iw : Integrable fun l : E4 =>
      chordAt s (0, 3) (segment k₁ k₃) a u ρ (lower (step s) l) := by
    refine (iF.sub (isq.const_mul (4 * T))).congr (.of_forall fun l => ?_)
    simp only [Pi.sub_apply, chordAt_eq]
    ring
  have rw' : Integrable fun l : E4 => chordAt s (0, 3) (segment k₁ k₃) a u ρ (castE l) := by
    simpa only [chordAt, gaussAt_cast, dressedAt_cast] using
      integrable_chord s0 hk₁ hk₃ (c := (0, 3)) (by decide) a u ρ
  have shift₁ := integral_chordAt_lower s0 e0.le e1 (0, 3) (segment k₁ k₃) a u ρ rw' iw
  have split : ∫ l : E4, gaussAt s (lower (step s) l) *
      (wordAt (0, 3) (segment k₁ k₃) a u ρ (lower (step s) l) +
        4 * T * (denAt (lower (step s) l) ^ 2)⁻¹) =
      (∫ l : E4, chordAt s (0, 3) (segment k₁ k₃) a u ρ (castE l)) +
        4 * T * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * (electronDen 1 l ^ 2)⁻¹ := by
    rw [← shift₁, ← shift₂, ← integral_const_mul, ← integral_add iw (isq.const_mul _)]
    refine integral_congr_ae (.of_forall fun l => ?_)
    simp only [chordAt_eq]
    ring
  rw [split] at bF
  set J := ∫ b in Ioi (0 : ℝ), b / (s + b) ^ 2 * Real.exp (-(b ^ 2 / (s + b))) with hJ
  have main : chordLine s (0, 3) k₁ k₃ a u ρ + waveOne s * T =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ((∫ l : E4, chordAt s (0, 3) (segment k₁ k₃) a u ρ (castE l)) +
        4 * T * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * (electronDen 1 l ^ 2)⁻¹) +
          ((waveOne s - J : ℝ) : ℂ) * T := by
    rw [chordLine_eq]
    push_cast at vsq ⊢
    linear_combination (-(4 * T)) * vsq
  have p1 := h₄ s hs _ (soft_mem hk₁)
  have p3 := h₄ s hs _ (soft_mem hk₃)
  have b1 : moment 9 * (C₁ * (lineRatio k₁ * lineRatio k₃ * ((step s)⁻¹ *
      ((step s + soft k₁)⁻¹ + (step s + soft k₃)⁻¹)))) / s ^ 2 ≤
        moment 9 * C₁ * (2 * C₄) * (L * W * s ^ (-(17 / 16) : ℝ)) := by
    rw [← lineSize_eq, ← hL]
    have q1 := p1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w2 hC₄) S0)
    have q3 := p3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w3 hC₄) S0)
    calc _ = moment 9 * C₁ * L * ((s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + soft k₁)⁻¹) +
          (s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + soft k₃)⁻¹)) := by ring
      _ ≤ moment 9 * C₁ * L * (C₄ * W * s ^ (-(17 / 16) : ℝ) + C₄ * W * s ^ (-(17 / 16) : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add q1 q3) (by positivity)
      _ = _ := by ring
  have b2 : ‖((waveOne s - J : ℝ) : ℂ) * T‖ ≤ C₂ * |C₃| * (L * W * s ^ (-(17 / 16) : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a1 : |waveOne s - J| ≤ |C₃| * s ^ (-(17 / 16) : ℝ) := by
      refine (h₃ s hs).trans ?_
      have e : s * √s = s ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' s0.le (by norm_num)]; norm_num
      have : C₃ / (s * √s) = C₃ * s ^ (-(3 / 2) : ℝ) := by
        rw [e, Real.rpow_neg s0.le, div_eq_mul_inv]
      rw [this]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
        (by positivity) (abs_nonneg _)
    have a2 : 0 ≤ C₂ * |C₃| * (L * s ^ (-(17 / 16) : ℝ)) := by positivity
    calc _ ≤ |C₃| * s ^ (-(17 / 16) : ℝ) * (C₂ * L) :=
          mul_le_mul a1 (h₂ k₁ k₃ a u ρ) (norm_nonneg _) (by positivity)
      _ = C₂ * |C₃| * (L * s ^ (-(17 / 16) : ℝ)) * 1 := by ring
      _ ≤ C₂ * |C₃| * (L * s ^ (-(17 / 16) : ℝ)) * W := mul_le_mul_of_nonneg_left w1 a2
      _ = _ := by ring
  rw [main]
  refine (norm_add_le _ _).trans ((add_le_add (bF.trans b1) b2).trans (le_of_eq ?_))
  ring

end QED.FourLoop.OpenPhoton

end
