/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Analytic
import QED.DimReg.BetaPrime
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Photon parameter of the dotted set (e) master

When the dotted parameter is fixed to one, both graph polynomials are affine
in the photon parameter associated to the same loop. A positive fractional
linear substitution gives ordinary and logarithmic integrals on the unit interval.
-/

public section

open MeasureTheory Set Real QED.DimReg

namespace QED.ThreeLoopE

/-- The constant coefficient of the first polynomial in the photon parameter. -/
@[expose] def i6PhotonU0 (a c l n : ℝ) : ℝ := (a + l) * (c + n)

/-- The linear coefficient of the first polynomial in the photon parameter. -/
@[expose] def i6PhotonU1 (a c l n : ℝ) : ℝ :=
  i6PhotonU0 a c l n + a + l + c + n

/-- The constant coefficient of the second polynomial in the photon parameter. -/
@[expose] def i6PhotonF0 (a c l n : ℝ) : ℝ :=
  i6PhotonU0 a c l n + a ^ 2 * (c + n) + c ^ 2 * (a + l)

/-- The linear coefficient of the second polynomial in the photon parameter. -/
@[expose] def i6PhotonF1 (a c l n : ℝ) : ℝ :=
  (a + 1) * ((a + 1) * (c + n) + a + c ^ 2) + l * (c + 1) ^ 2

theorem i6U_photon_affine (a c l m n : ℝ) :
    i6U a 1 c l m n = i6PhotonU0 a c l n + i6PhotonU1 a c l n * m := by
  unfold i6U i6PhotonU1 i6PhotonU0
  ring

theorem i6F_photon_affine (a c l m n : ℝ) :
    i6F a 1 c l m n = i6PhotonF0 a c l n + i6PhotonF1 a c l n * m := by
  unfold i6F i6PhotonF0 i6PhotonF1 i6PhotonU0
  ring

/-- The determinant of the affine coefficients is an exact square. -/
theorem i6_photon_determinant (a c l n : ℝ) :
    i6PhotonU1 a c l n * i6PhotonF0 a c l n -
      i6PhotonU0 a c l n * i6PhotonF1 a c l n = (a * c - l * n) ^ 2 := by
  unfold i6PhotonU1 i6PhotonF0 i6PhotonF1 i6PhotonU0
  ring

private theorem i6_affine_photon_subst_eq {A B C D y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let m := betaPrimeSubst (B / A) y
    let H := (1 - y) * (B * C) + y * (A * D)
    |betaPrimeSubstDeriv (B / A) y| * ((A + B * m) * (C + D * m))⁻¹ = H⁻¹ ∧
      4 * log (A + B * m) - 3 * log (C + D * m) =
        4 * log A + 3 * log B - log (1 - y) - 3 * log H := by
  have hy0 := hy.1
  have hv : 0 < 1 - y := sub_pos.mpr hy.2
  dsimp only
  set H := (1 - y) * (B * C) + y * (A * D)
  have hH : 0 < H := by dsimp [H]; positivity
  have eU : A + B * betaPrimeSubst (B / A) y = A / (1 - y) := by
    unfold betaPrimeSubst
    field_simp
    ring
  have eF : C + D * betaPrimeSubst (B / A) y = H / (B * (1 - y)) := by
    unfold betaPrimeSubst H
    field_simp
  rw [eU, eF]
  constructor
  · rw [betaPrimeSubstDeriv, abs_of_pos (by positivity)]
    field_simp
  · rw [Real.log_div hA.ne' hv.ne', Real.log_div hH.ne' (mul_pos hB hv).ne',
      Real.log_mul hB.ne' hv.ne']
    ring

private theorem i6_photon_pos {a c l n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (hn : 0 < n) :
    0 < i6PhotonU0 a c l n ∧ 0 < i6PhotonU1 a c l n ∧
      0 < i6PhotonF0 a c l n ∧ 0 < i6PhotonF1 a c l n := by
  unfold i6PhotonU1 i6PhotonF0 i6PhotonF1 i6PhotonU0
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- The affine kernel on the unit interval after integrating in the photon chart. -/
@[expose] def i6PhotonH (a c l n y : ℝ) : ℝ :=
  (1 - y) * (i6PhotonU1 a c l n * i6PhotonF0 a c l n) +
    y * (i6PhotonU0 a c l n * i6PhotonF1 a c l n)

/-- The massive and massless bubble parameter becomes a unit-interval integral. -/
theorem i6_integral_photon_zero {a c l n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (hn : 0 < n) :
    (∫ m in Ioi (0 : ℝ), (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹) =
      ∫ y in Ioo (0 : ℝ) 1, (i6PhotonH a c l n y)⁻¹ := by
  obtain ⟨hA, hB, hC, hD⟩ := i6_photon_pos ha hc hl hn
  have hr := div_pos hB hA
  rw [← image_betaPrimeSubst hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hy => hasDerivWithinAt_betaPrimeSubst hr hy) (injOn_betaPrimeSubst hr)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [smul_eq_mul, i6U_photon_affine, i6F_photon_affine]
  exact (i6_affine_photon_subst_eq hA hB hC hD hy).1

/-- The logarithmic bubble moment in the same unit-interval chart. -/
theorem i6_integral_photon_log {a c l n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (hn : 0 < n) :
    (∫ m in Ioi (0 : ℝ), (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹ *
      (4 * log (i6U a 1 c l m n) - 3 * log (i6F a 1 c l m n))) =
      ∫ y in Ioo (0 : ℝ) 1, (i6PhotonH a c l n y)⁻¹ *
        (4 * log (i6PhotonU0 a c l n) + 3 * log (i6PhotonU1 a c l n) -
          log (1 - y) - 3 * log (i6PhotonH a c l n y)) := by
  obtain ⟨hA, hB, hC, hD⟩ := i6_photon_pos ha hc hl hn
  have hr := div_pos hB hA
  rw [← image_betaPrimeSubst hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hy => hasDerivWithinAt_betaPrimeSubst hr hy) (injOn_betaPrimeSubst hr)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  simp only [smul_eq_mul, i6U_photon_affine, i6F_photon_affine, ← mul_assoc]
  obtain ⟨hw, hlog⟩ := i6_affine_photon_subst_eq hA hB hC hD hy
  rw [hw, hlog]
  rfl

private theorem i6_affine_interpolation_pos {p q y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 < q + (p - q) * y := by
  rcases eq_or_lt_of_le hy.2 with he | hlt
  · rw [he]; linarith
  · have h1 := mul_pos hq (sub_pos.mpr hlt)
    have h2 := mul_nonneg hp.le hy.1
    nlinarith only [h1, h2]

private theorem i6_integral_inv_affine_segment {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ y in Ioo (0 : ℝ) 1, ((1 - y) * q + y * p)⁻¹) =
      if q = p then p⁻¹ else (log q - log p) / (q - p) := by
  by_cases h : q = p
  · rw [ite_eq_left h, h]
    calc
      _ = ∫ _y in Ioo (0 : ℝ) 1, p⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro y _
        ring
      _ = _ := by simp
  rw [ite_eq_right h]
  have hi (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => log (q + (p - q) * x) / (p - q))
        (((1 - y) * q + y * p)⁻¹) y := by
    have H := (i6_affine_interpolation_pos hp hq hy).ne'
    have hlin := ((hasDerivAt_id' y).const_mul (p - q)).const_add q
    refine (hlin.log H).div_const (p - q) |>.congr_deriv ?_
    have hneq : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [mul_one, div_right_comm, div_self hneq, one_div]
    congr 1
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by
    rw [uIcc_of_le zero_le_one]
    exact hi) (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
      rw [show (1 - y) * q + y * p = q + (p - q) * y by ring]
      exact (i6_affine_interpolation_pos hp hq hy).ne')]
  simp only [mul_zero, add_zero, mul_one, show q + (p - q) = p by ring]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
  ring

/-- Closed form of the undifferentiated photon integral, including the coincidence locus. -/
theorem i6_integral_photon_zero_eq {a c l n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (hn : 0 < n) :
    let p := i6PhotonU0 a c l n * i6PhotonF1 a c l n
    let q := i6PhotonU1 a c l n * i6PhotonF0 a c l n
    (∫ m in Ioi (0 : ℝ), (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹) =
      if q = p then p⁻¹ else (log q - log p) / (q - p) := by
  obtain ⟨hA, hB, hC, hD⟩ := i6_photon_pos ha hc hl hn
  rw [i6_integral_photon_zero ha hc hl hn]
  exact i6_integral_inv_affine_segment (mul_pos hA hD) (mul_pos hB hC)

/-! ### Four remaining projective parameters -/

private theorem i6_photon_fubini (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg : IntegrableOn (fun w : Fin 5 → ℝ => g (w 0) (w 2) (w 3) (w 4) (w 1))
      {w : Fin 5 → ℝ | ∀ i, 0 < w i}) :
    (∫ w in {w : Fin 5 → ℝ | ∀ i, 0 < w i}, g (w 0) (w 2) (w 3) (w 4) (w 1)) =
      ∫ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i}, ∫ m in Ioi (0 : ℝ),
        g (w 0) (w 2) (w 3) m (w 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) (Fin.last 4)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) (Fin.last 4)).symm e
  have hes (q : ℝ × (Fin 4 → ℝ)) : e.symm q = Fin.snoc q.2 q.1 := by
    exact @Fin.insertNth_last' 4 ℝ q.1 q.2
  let O := {w : Fin 4 → ℝ | ∀ i, 0 < w i}
  have hw : e.symm ⁻¹' {w : Fin 5 → ℝ | ∀ i, 0 < w i} = Ioi (0 : ℝ) ×ˢ O := by
    ext q
    change (∀ i, 0 < e.symm q i) ↔ 0 < q.1 ∧ ∀ i, 0 < q.2 i
    rw [hes]
    constructor
    · intro h
      exact ⟨by simpa only [Fin.snoc_last] using h (Fin.last 4),
        fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc⟩
    · rintro ⟨h0, h1⟩ i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using h0
      | cast i => simpa only [Fin.snoc_castSucc] using h1 i
  have hi := (he.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hg
  rw [hw] at hi
  let G (q : ℝ × (Fin 4 → ℝ)) := g (e.symm q 0) (e.symm q 2) (e.symm q 3)
    (e.symm q 4) (e.symm q 1)
  change IntegrableOn G (Ioi (0 : ℝ) ×ˢ O) (volume.prod volume) at hi
  have his : IntegrableOn (fun q : (Fin 4 → ℝ) × ℝ => G q.swap) (O ×ˢ Ioi (0 : ℝ))
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hi ⊢
    exact hi.swap
  rw [← he.setIntegral_preimage_emb e.symm.measurableEmbedding, hw]
  change (∫ q in Ioi (0 : ℝ) ×ˢ O, G q ∂(volume.prod volume)) = _
  rw [← setIntegral_prod_swap _ _ G, setIntegral_prod _ his]
  simp only [G, Prod.swap_prod_mk, hes,
    show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl,
    show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl,
    show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl,
    show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl,
    show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem i6_outer_measurable : MeasurableSet {w : Fin 4 → ℝ | ∀ i, 0 < w i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The four-dimensional integrand for the value, with its continuous diagonal value. -/
@[expose] noncomputable def i6ReducedZero (a c l n : ℝ) : ℝ :=
  let p := i6PhotonU0 a c l n * i6PhotonF1 a c l n
  let q := i6PhotonU1 a c l n * i6PhotonF0 a c l n
  if q = p then p⁻¹ else (log q - log p) / (q - p)

/-- After the photon integration the constant coefficient is a four-dimensional log integral. -/
theorem setEI6F_zero_eq_reduced :
    setEI6F 0 =
      ((∫ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i}, i6ReducedZero (w 0) (w 2) (w 3) (w 1) : ℝ) : ℂ) := by
  rw [setEI6F_zero_eq_projective]
  congr 1
  rw [i6_photon_fubini (fun a c l m n => (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹)
    integrableOn_i6_zero_projective]
  refine setIntegral_congr_fun i6_outer_measurable fun w hw => ?_
  exact i6_integral_photon_zero_eq (hw 0) (hw 2) (hw 3) (hw 1)

/-- The regulator derivative after the photon parameter has been compactified. -/
theorem deriv_setEI6F_zero_eq_reduced :
    deriv setEI6F 0 = ((∫ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i},
      ∫ y in Ioo (0 : ℝ) 1, (i6PhotonH (w 0) (w 2) (w 3) (w 1) y)⁻¹ *
        (4 * log (i6PhotonU0 (w 0) (w 2) (w 3) (w 1)) +
          3 * log (i6PhotonU1 (w 0) (w 2) (w 3) (w 1)) -
            log (1 - y) - 3 * log (i6PhotonH (w 0) (w 2) (w 3) (w 1) y)) : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_projective]
  congr 1
  rw [i6_photon_fubini (fun a c l m n =>
    (i6U a 1 c l m n * i6F a 1 c l m n)⁻¹ *
      (4 * log (i6U a 1 c l m n) - 3 * log (i6F a 1 c l m n))) integrableOn_i6_log_projective]
  refine setIntegral_congr_fun i6_outer_measurable fun w hw => ?_
  exact i6_integral_photon_log (hw 0) (hw 2) (hw 3) (hw 1)

end QED.ThreeLoopE
