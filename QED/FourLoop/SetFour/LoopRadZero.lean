/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadBound
import QED.TotalProof.LblWordDirac

/-!
# Group IV(b): the inner photon at a fixed parameter, zero momenta

* `vertRen_zero`, `selfRen_zero`: the renormalized pieces vanish at zero momenta, by the symmetry
  of the Gaussian weight under reflections and exchanges of the axes;
* `vertRen_le`, `selfRen_le`, `selfRen_sub`: their bounds, which follow from the differences;
* `measurable_selfRen`, `measurable_vertRen`, `measurable_pairE`: measurability in the parameter
  and the momenta.
-/

public section

open MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Symmetric integrals -/

/-- The reflection of the axis `μ`. -/
private def flip (μ : Fin 4) (l : E4) : E4 := fun κ => if κ = μ then -l κ else l κ

private theorem flip_flip (μ : Fin 4) : Function.Involutive (flip μ) := by
  intro l; funext κ; by_cases h : κ = μ <;> simp [flip, h]

private theorem sqE_flip (μ : Fin 4) (l : E4) : sqE (flip μ l) = sqE l := by
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases h : κ = μ <;> simp [flip, h]

private theorem integral_flip (μ : Fin 4) (f : E4 → ℂ) : ∫ l, f (flip μ l) = ∫ l, f l := by
  have h : MeasurePreserving (flip μ) (volume : Measure E4) volume := by
    refine volume_preserving_pi (f := fun κ (x : ℝ) => if κ = μ then -x else x) fun κ => ?_
    by_cases h : κ = μ
    · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · simp only [h, ite_false]
      exact MeasurePreserving.id (volume : Measure ℝ)
  exact h.integral_comp
    (MeasurableEquiv.ofInvolutive (flip μ) (flip_flip μ) h.measurable).measurableEmbedding f

private theorem integral_swap (μ κ : Fin 4) (f : E4 → ℂ) :
    ∫ l : E4, f (fun i => l (Equiv.swap μ κ i)) = ∫ l, f l := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (Equiv.swap μ κ)
  have e (l : E4) : MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) (Equiv.swap μ κ) l =
      fun i => l (Equiv.swap μ κ i) := by
    funext i
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin 4 => ℝ) (Equiv.swap μ κ) l
      (Equiv.swap μ κ i)
    simpa [MeasurableEquiv.coe_piCongrLeft] using this
  rw [← h.integral_comp' f]
  simp only [e]

private theorem sqE_swap (μ κ : Fin 4) (l : E4) :
    sqE (fun i => l (Equiv.swap μ κ i)) = sqE l :=
  Equiv.sum_comp (Equiv.swap μ κ) fun i => l i ^ 2

private theorem integral_one (h : ℝ → ℂ) (μ : Fin 4) : ∫ l : E4, h (sqE l) * (l μ : ℂ) = 0 := by
  have e := integral_flip μ fun l => h (sqE l) * (l μ : ℂ)
  have : ∀ l : E4, h (sqE (flip μ l)) * ((flip μ l μ : ℝ) : ℂ) = -(h (sqE l) * (l μ : ℂ)) := by
    intro l; rw [sqE_flip]; simp [flip]
  simp only [this, integral_neg] at e
  exact self_eq_neg.1 e.symm

private theorem integral_two (h : ℝ → ℂ) {μ κ : Fin 4} (hne : μ ≠ κ) :
    ∫ l : E4, h (sqE l) * ((l μ : ℂ) * (l κ : ℂ)) = 0 := by
  have e := integral_flip μ fun l => h (sqE l) * ((l μ : ℂ) * (l κ : ℂ))
  have : ∀ l : E4, h (sqE (flip μ l)) * (((flip μ l μ : ℝ) : ℂ) * ((flip μ l κ : ℝ) : ℂ)) =
      -(h (sqE l) * ((l μ : ℂ) * (l κ : ℂ))) := by
    intro l; rw [sqE_flip]; simp [flip, hne.symm]
  simp only [this, integral_neg] at e
  exact self_eq_neg.1 e.symm

private theorem int_cast (f : E4 → ℝ) : ∫ l, (f l : ℂ) = ((∫ l, f l : ℝ) : ℂ) := integral_ofReal

private theorem cast_int {f : E4 → ℝ} (h : Integrable f) : Integrable fun l => (f l : ℂ) :=
  h.ofReal

/-- A Gaussian integrand with a bounded function of the square of the momentum. -/
private theorem integrable_radial {s : ℝ} (hs : 0 < s) {f : E4 → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ l, |f l| ≤ C) : Integrable fun l => gaussE s l * f l :=
  (integrable_gaussE hs).mul_bdd (c := C) hf.aestronglyMeasurable (.of_forall h)

private theorem integral_square {s : ℝ} (hs : 0 < s) (μ : Fin 4) :
    ∫ l : E4, ((gaussE s l * ((sqE l + 1) ^ 2)⁻¹ : ℝ) : ℂ) * ((l μ : ℂ) * (l μ : ℂ)) =
      ((∫ l : E4, gaussE s l * (sqE l / (sqE l + 1) ^ 2) : ℝ) : ℂ) / 4 := by
  set h : ℝ → ℂ := fun q => ((Real.exp (-s * q) * ((q + 1) ^ 2)⁻¹ : ℝ) : ℂ) with hh
  have e (κ : Fin 4) : ∫ l : E4, h (sqE l) * ((l κ : ℂ) * (l κ : ℂ)) =
      ∫ l : E4, h (sqE l) * ((l μ : ℂ) * (l μ : ℂ)) := by
    have := integral_swap μ κ fun l => h (sqE l) * ((l κ : ℂ) * (l κ : ℂ))
    simpa only [sqE_swap, Equiv.swap_apply_right] using this.symm
  have hi (κ : Fin 4) : Integrable fun l : E4 => h (sqE l) * ((l κ : ℂ) * (l κ : ℂ)) := by
    have := cast_int (integrable_radial hs (f := fun l => ((sqE l + 1) ^ 2)⁻¹ * (l κ * l κ))
      (by unfold sqE; fun_prop) (C := 1) fun l => ?_)
    · refine this.congr (.of_forall fun l => ?_)
      simp only [hh, gaussE, Complex.ofReal_mul]
      ring
    · have h0 := sqE_nonneg l
      have h1 : l κ ^ 2 ≤ sqE l :=
        Finset.single_le_sum (f := fun μ => l μ ^ 2) (fun μ _ => sq_nonneg _) (Finset.mem_univ κ)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _)), ← div_eq_inv_mul,
        div_le_one (by positivity)]
      nlinarith
  have t : ∑ κ : Fin 4, ∫ l : E4, h (sqE l) * ((l κ : ℂ) * (l κ : ℂ)) =
      ((∫ l : E4, gaussE s l * (sqE l / (sqE l + 1) ^ 2) : ℝ) : ℂ) := by
    rw [← integral_finsetSum _ fun κ _ => hi κ, ← int_cast]
    refine integral_congr_ae (.of_forall fun l => ?_)
    simp only [← Finset.mul_sum, hh, gaussE]
    have : ∑ κ, ((l κ : ℂ) * (l κ : ℂ)) = (sqE l : ℂ) := by simp [sqE, sq]
    rw [this]
    push_cast
    ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  rw [← t]
  push_cast
  simp only [hh, gaussE]
  push_cast
  ring

/-! ### The pieces at zero momenta -/

private theorem gamma_one : ∑ ν, gammaE ν * (1 : Mat) * gammaE ν = (-4 : ℂ) • (1 : Mat) := by
  have h (ν : Fin 4) : gammaE ν * gammaE ν = (-1 : ℂ) • (1 : Mat) := by
    have := Word.gammaE_anticomm ν ν
    rw [ite_eq_left rfl, ← two_smul ℂ] at this
    have h2 := congrArg (fun A : Mat => (2 : ℂ)⁻¹ • A) this
    simpa [smul_smul] using h2
  simp only [mul_one, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

private theorem gamma_gamma (μ : Fin 4) :
    ∑ ν, gammaE ν * gammaE μ * gammaE ν = (2 : ℂ) • gammaE μ := by
  have h (ν : Fin 4) : gammaE ν * gammaE μ * gammaE ν =
      (if ν = μ then (-2 : ℂ) else 0) • gammaE ν - gammaE μ * (gammaE ν * 1 * gammaE ν) := by
    have := Word.gammaE_anticomm ν μ
    rw [← eq_sub_iff_add_eq] at this
    rw [this, sub_mul, smul_mul_assoc, one_mul, mul_one, Matrix.mul_assoc]
  simp only [h, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, gamma_one]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul_comm,
    mul_one]
  module

private theorem gamma_slash (v : E4) :
    ∑ ν, gammaE ν * slashE (castE v) * gammaE ν = (2 : ℂ) • slashE (castE v) := by
  simp only [slashE, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.smul_sum, gamma_gamma, smul_comm]

private theorem num_eq (l : E4) : numE 1 (castE l) = 1 - slashE (castE l) := by simp [numE]

private theorem selfE_zero (l : E4) : selfE 0 l =
    ((sqE l + 1 : ℝ) : ℂ)⁻¹ • ((-4 : ℂ) • (1 : Mat) - (2 : ℂ) • slashE (castE l)) := by
  simp only [selfE, zero_add, propE, num_eq, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [← gamma_one, ← gamma_slash, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  noncomm_ring

private theorem vertE_zero (μ : Fin 4) (l : E4) : vertE (gammaE μ) 0 0 l =
    ((sqE l + 1 : ℝ) : ℂ)⁻¹ ^ 2 • ((2 * (sqE l + 1 : ℝ) : ℂ) • gammaE μ -
      (8 * (l μ : ℂ)) • (1 : Mat) - (4 * (l μ : ℂ)) • slashE (castE l)) := by
  have hsq : slashE (castE l) * slashE (castE l) = -((sqE l : ℝ) : ℂ) • (1 : Mat) := by
    rw [Word.slashE_sq]; congr 2; simp [castE, sqE]
  have hc : slashE (castE l) * gammaE μ =
      (-2 * (l μ : ℂ)) • (1 : Mat) - gammaE μ * slashE (castE l) :=
    eq_sub_of_add_eq' (Word.gammaE_slashE μ (castE l))
  have key : (1 - slashE (castE l)) * gammaE μ * (1 - slashE (castE l)) =
      ((sqE l + 1 : ℝ) : ℂ) • gammaE μ + (2 * (l μ : ℂ)) • (1 : Mat) -
        (2 * (l μ : ℂ)) • slashE (castE l) := by
    have e1 : (1 - slashE (castE l)) * gammaE μ * (1 - slashE (castE l)) = gammaE μ -
        slashE (castE l) * gammaE μ - gammaE μ * slashE (castE l) +
          slashE (castE l) * gammaE μ * slashE (castE l) := by noncomm_ring
    rw [e1, hc, sub_mul, smul_mul_assoc, one_mul, Matrix.mul_assoc, hsq, mul_smul_comm, mul_one]
    push_cast
    module
  have e (ν : Fin 4) : gammaE ν * propE (0 + l) * gammaE μ * propE (0 + l) * gammaE ν =
      ((sqE l + 1 : ℝ) : ℂ)⁻¹ ^ 2 • (gammaE ν *
        ((1 - slashE (castE l)) * gammaE μ * (1 - slashE (castE l))) * gammaE ν) := by
    simp only [zero_add, propE, num_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq,
      Matrix.mul_assoc]
  simp only [vertE, e, ← Finset.smul_sum, key]
  congr 1
  have e2 (ν : Fin 4) :
      gammaE ν * (((sqE l + 1 : ℝ) : ℂ) • gammaE μ + (2 * (l μ : ℂ)) • (1 : Mat) -
      (2 * (l μ : ℂ)) • slashE (castE l)) * gammaE ν =
      ((sqE l + 1 : ℝ) : ℂ) • (gammaE ν * gammaE μ * gammaE ν) +
        (2 * (l μ : ℂ)) • (gammaE ν * 1 * gammaE ν) -
        (2 * (l μ : ℂ)) • (gammaE ν * slashE (castE l) * gammaE ν) := by
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, gamma_one,
    gamma_gamma, gamma_slash]
  module

/-- **The renormalized vertex correction vanishes at zero momenta.** -/
theorem vertRen_zero {s : ℝ} (hs : 0 < s) (μ : Fin 4) : vertRen s μ 0 0 = 0 := by
  set g : ℝ → ℂ := fun q => ((Real.exp (-s * q) * ((q + 1) ^ 2)⁻¹ : ℝ) : ℂ) with hg
  have hq (l : E4) : (sqE l + 1 : ℝ) ≠ 0 := by have := sqE_nonneg l; positivity
  have hqc (l : E4) : ((sqE l + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq l)
  have small (l : E4) (κ : Fin 4) : l κ ^ 2 ≤ sqE l :=
    Finset.single_le_sum (f := fun μ => l μ ^ 2) (fun μ _ => sq_nonneg _) (Finset.mem_univ κ)
  -- the integrals which occur
  have i0 : Integrable fun l : E4 => ((gaussE s l * (2 * (sqE l + 1)⁻¹) : ℝ) : ℂ) := by
    refine (integrable_radial hs (by unfold sqE; fun_prop) (C := 2) fun l => ?_).ofReal
    have h0 := sqE_nonneg l
    rw [abs_of_nonneg (by positivity)]
    have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ sqE l + 1)
    linarith
  have i1 (κ : Fin 4) : Integrable fun l : E4 => g (sqE l) * (l κ : ℂ) := by
    have := cast_int (integrable_radial hs (f := fun l => ((sqE l + 1) ^ 2)⁻¹ * l κ)
      (by unfold sqE; fun_prop) (C := 1) fun l => ?_)
    · refine this.congr (.of_forall fun l => ?_)
      simp only [hg, gaussE, Complex.ofReal_mul]; ring
    · have h0 := sqE_nonneg l
      have h1 := small l κ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((sqE l + 1) ^ 2)⁻¹), ← div_eq_inv_mul,
        div_le_one (by positivity)]
      nlinarith [sq_abs (l κ), abs_nonneg (l κ), sq_nonneg (|l κ| - 1)]
  have i2 (κ : Fin 4) : Integrable fun l : E4 => g (sqE l) * ((l μ : ℂ) * (l κ : ℂ)) := by
    have := cast_int (integrable_radial hs (f := fun l => ((sqE l + 1) ^ 2)⁻¹ * (l μ * l κ))
      (by unfold sqE; fun_prop) (C := 1) fun l => ?_)
    · refine this.congr (.of_forall fun l => ?_)
      simp only [hg, gaussE, Complex.ofReal_mul]; ring
    · have h0 := sqE_nonneg l
      have h1 := small l κ
      have h2 := small l μ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((sqE l + 1) ^ 2)⁻¹), ← div_eq_inv_mul,
        div_le_one (by positivity), abs_mul]
      nlinarith [sq_abs (l κ), sq_abs (l μ), sq_nonneg (|l κ| - |l μ|)]
  have hsum : ∫ l : E4, gaussE s l * (2 * (sqE l + 1)⁻¹) =
      (∫ l : E4, gaussE s l * ((sqE l + 2) / (sqE l + 1) ^ 2)) +
        ∫ l : E4, gaussE s l * (sqE l / (sqE l + 1) ^ 2) := by
    rw [← integral_add]
    · refine integral_congr_ae (.of_forall fun l => ?_)
      have := hq l
      simp only
      field_simp
      ring
    · refine integrable_radial hs (by unfold sqE; fun_prop) (C := 2) fun l => ?_
      have h0 := sqE_nonneg l
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    · refine integrable_radial hs (by unfold sqE; fun_prop) (C := 1) fun l => ?_
      have h0 := sqE_nonneg l
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
  ext i j
  have e (l : E4) : (gaussE s l : ℂ) * vertE (gammaE μ) 0 0 l i j =
      ((gaussE s l * (2 * (sqE l + 1)⁻¹) : ℝ) : ℂ) * gammaE μ i j -
        g (sqE l) * (l μ : ℂ) * (8 * (1 : Mat) i j) -
        ∑ κ, g (sqE l) * ((l μ : ℂ) * (l κ : ℂ)) * (4 * gammaE κ i j) := by
    have h1 := hqc l
    have hs' : ∑ κ, g (sqE l) * ((l μ : ℂ) * (l κ : ℂ)) * (4 * gammaE κ i j) =
        g (sqE l) * (4 * (l μ : ℂ) * ∑ κ, (l κ : ℂ) * gammaE κ i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ => by ring
    rw [vertE_zero, hs']
    simp only [Matrix.smul_apply, Matrix.sub_apply, slashE, castE, Matrix.sum_apply, smul_eq_mul,
      hg, gaussE]
    push_cast at h1 ⊢
    field_simp
  simp only [vertRen, innerMean, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, e]
  have i3 : Integrable fun l : E4 => ((gaussE s l * (2 * (sqE l + 1)⁻¹) : ℝ) : ℂ) * gammaE μ i j -
      g (sqE l) * (l μ : ℂ) * (8 * (1 : Mat) i j) := (i0.mul_const _).sub ((i1 μ).mul_const _)
  rw [integral_sub i3
      (integrable_finsetSum _ fun κ _ => (i2 κ).mul_const _),
    integral_sub (i0.mul_const _) ((i1 μ).mul_const _),
    integral_finsetSum _ fun κ _ => (i2 κ).mul_const _]
  simp only [integral_mul_const]
  rw [integral_one g μ, Finset.sum_eq_single μ
    (fun κ _ hκ => by rw [integral_two g hκ.symm, zero_mul]) (by simp)]
  have sq := integral_square hs μ
  simp only [hg, gaussE] at sq ⊢
  rw [sq, int_cast fun l => Real.exp (-s * sqE l) * (2 * (sqE l + 1)⁻¹), fieldLoop]
  simp only [gaussE] at hsum ⊢
  rw [hsum]
  push_cast
  ring

/-- **The renormalized self-energy vanishes at zero momentum.** -/
theorem selfRen_zero {s : ℝ} (hs : 0 < s) : selfRen s 0 = 0 := by
  set g : ℝ → ℂ := fun q => ((Real.exp (-s * q) * (q + 1)⁻¹ : ℝ) : ℂ) with hg
  have hq (l : E4) : (sqE l + 1 : ℝ) ≠ 0 := by have := sqE_nonneg l; positivity
  have small (l : E4) (κ : Fin 4) : l κ ^ 2 ≤ sqE l :=
    Finset.single_le_sum (f := fun μ => l μ ^ 2) (fun μ _ => sq_nonneg _) (Finset.mem_univ κ)
  have i0 : Integrable fun l : E4 => ((gaussE s l * (sqE l + 1)⁻¹ : ℝ) : ℂ) := by
    refine (integrable_radial hs (by unfold sqE; fun_prop) (C := 1) fun l => ?_).ofReal
    have h0 := sqE_nonneg l
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have i1 (κ : Fin 4) : Integrable fun l : E4 => g (sqE l) * (l κ : ℂ) := by
    have := cast_int (integrable_radial hs (f := fun l => (sqE l + 1)⁻¹ * l κ)
      (by unfold sqE; fun_prop) (C := 1) fun l => ?_)
    · refine this.congr (.of_forall fun l => ?_)
      simp only [hg, gaussE, Complex.ofReal_mul]; ring
    · have h0 := sqE_nonneg l
      have h1 := small l κ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (sqE l + 1)⁻¹), ← div_eq_inv_mul,
        div_le_one (by positivity)]
      nlinarith [sq_abs (l κ), sq_nonneg (|l κ| - 1)]
  have hsum : 4 * ∫ l : E4, gaussE s l * (sqE l + 1)⁻¹ =
      (∫ l : E4, gaussE s l * ((sqE l + 2) / (sqE l + 1) ^ 2)) +
        ∫ l : E4, gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2) := by
    rw [← integral_add, ← integral_const_mul]
    · refine integral_congr_ae (.of_forall fun l => ?_)
      have := hq l
      simp only
      field_simp
      ring
    · refine integrable_radial hs (by unfold sqE; fun_prop) (C := 2) fun l => ?_
      have h0 := sqE_nonneg l
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    · refine integrable_radial hs (by unfold sqE; fun_prop) (C := 3) fun l => ?_
      have h0 := sqE_nonneg l
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
  ext i j
  have e (l : E4) : (gaussE s l : ℂ) * selfE 0 l i j =
      ((gaussE s l * (sqE l + 1)⁻¹ : ℝ) : ℂ) * (-4 * (1 : Mat) i j) -
        ∑ κ, g (sqE l) * (l κ : ℂ) * (2 * gammaE κ i j) := by
    have hs' : ∑ κ, g (sqE l) * (l κ : ℂ) * (2 * gammaE κ i j) =
        g (sqE l) * (2 * ∑ κ, (l κ : ℂ) * gammaE κ i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ => by ring
    rw [selfE_zero, hs']
    simp only [Matrix.smul_apply, Matrix.sub_apply, slashE, castE, Matrix.sum_apply, smul_eq_mul,
      hg, gaussE]
    push_cast
    ring
  have hz : slashE (castE (0 : E4)) = 0 := by simp [slashE, castE]
  simp only [selfRen, innerMean, hz, add_zero, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, e]
  rw [integral_sub (i0.mul_const _) (integrable_finsetSum _ fun κ _ => (i1 κ).mul_const _),
    integral_finsetSum _ fun κ _ => (i1 κ).mul_const _]
  simp only [integral_mul_const, integral_one g, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [int_cast fun l => gaussE s l * (sqE l + 1)⁻¹, fieldLoop, massLoop]
  have hs2 := congrArg (fun x : ℝ => (x : ℂ)) hsum
  push_cast at hs2 ⊢
  linear_combination (-(4 * (Real.pi : ℂ) ^ 2)⁻¹ * (1 : Mat) i j) * hs2

/-! ### The bounds -/

section Bounds

open scoped Matrix.Norms.Operator

private theorem half_le {p : E4} : ‖p‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖p‖) ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow (norm_nonneg p) (by linarith) (by norm_num)

/-- **The bound of the renormalized vertex correction.** -/
theorem vertRen_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ (μ : Fin 4) (p q : E4),
    ‖vertRen s μ p q‖ ≤
      C * radWeight s * ((1 + ‖p‖) ^ (1 / 2 : ℝ) + (1 + ‖q‖) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := vertRen_sub
  refine ⟨C, hC, fun s hs μ p q => ?_⟩
  have := h s hs μ p q 0 0
  rw [vertRen_zero hs, sub_zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add half_le half_le)
    (mul_nonneg hC (radWeight_nonneg hs)))

/-- **The difference of two renormalized self-energies.** -/
theorem selfRen_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ p p' : E4,
    ‖selfRen s p - selfRen s p'‖ ≤
      C * radWeight s * (‖p - p'‖ * (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := vertRen_le
  refine ⟨8 * C, by positivity, fun s hs p p' => ?_⟩
  have hw := mul_nonneg hC (radWeight_nonneg hs)
  set R := (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ) with hR
  have h1 : (1 + ‖p‖) ^ (1 / 2 : ℝ) ≤ R := Real.rpow_le_rpow (by positivity)
    (by linarith [norm_nonneg p']) (by norm_num)
  have h2 : (1 + ‖p'‖) ^ (1 / 2 : ℝ) ≤ R := Real.rpow_le_rpow (by positivity)
    (by linarith [norm_nonneg p]) (by norm_num)
  rw [selfRen_sub_eq hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => ‖p - p'‖ * (C * radWeight s * (2 * R))) fun ρ _ => ?_).trans_eq ?_)
  · rw [norm_smul, Complex.norm_real]
    refine mul_le_mul ?_ ((h s hs ρ p p').trans (mul_le_mul_of_nonneg_left (by linarith) hw))
      (norm_nonneg _) (norm_nonneg _)
    rw [norm_sub_rev]
    exact norm_le_pi_norm (p - p') ρ
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The bound of the renormalized self-energy.** -/
theorem selfRen_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ p : E4,
    ‖selfRen s p‖ ≤ C * radWeight s * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := selfRen_sub
  refine ⟨C, hC, fun s hs p => ?_⟩
  have := h s hs p 0
  rw [selfRen_zero hs, sub_zero, sub_zero, norm_zero, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (radWeight_nonneg hs)))
  have e : (1 + ‖p‖) ^ (3 / 2 : ℝ) = (1 + ‖p‖) * (1 + ‖p‖) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Bounds

/-! ### Measurability -/

theorem measurable_fieldLoop : Measurable fieldLoop := by
  have h : Measurable fun x : ℝ × E4 => gaussE x.1 x.2 * ((sqE x.2 + 2) / (sqE x.2 + 1) ^ 2) :=
    measurable_gaussE.mul (by unfold sqE; fun_prop)
  exact ((h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _).neg

theorem measurable_massLoop : Measurable massLoop := by
  have h : Measurable fun x : ℝ × E4 =>
      gaussE x.1 x.2 * ((3 * sqE x.2 + 2) / (sqE x.2 + 1) ^ 2) :=
    measurable_gaussE.mul (by unfold sqE; fun_prop)
  exact ((h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _).neg

theorem measurable_vertRen (μ i j : Fin 4) :
    Measurable fun x : ℝ × E4 × E4 => vertRen x.1 μ x.2.1 x.2.2 i j := by
  have h := measurable_innerMean (F := fun x : E4 × E4 => vertE (gammaE μ) x.1 x.2)
    (continuous_vertE (gammaE μ)) i j
  have h' : Measurable fun x : ℝ × E4 × E4 => (fieldLoop x.1 : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fieldLoop.comp measurable_fst)
  exact h.add (h'.mul_const _)

theorem measurable_selfRen (i j : Fin 4) :
    Measurable fun x : ℝ × E4 => selfRen x.1 x.2 i j := by
  have h := measurable_innerMean (F := fun x : E4 => selfE x) continuous_selfE i j
  have h1 : Measurable fun x : ℝ × E4 => (fieldLoop x.1 : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fieldLoop.comp measurable_fst)
  have h2 : Measurable fun x : ℝ × E4 => (massLoop x.1 : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_massLoop.comp measurable_fst)
  have h3 : Measurable fun x : ℝ × E4 => (1 + slashE (castE x.2)) i j := by
    simp only [slashE, castE, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  exact (h.sub (h1.mul h3)).sub (h2.mul_const _)

theorem measurable_pairE (μ σ i j : Fin 4) :
    Measurable fun x : ℝ × E4 × E4 × E4 => pairE x.1 μ σ x.2.1 x.2.2.1 x.2.2.2 i j :=
  measurable_innerMean (F := fun x : E4 × E4 × E4 => pairInt μ σ x.1 x.2.1 x.2.2)
    (continuous_pairInt μ σ) i j

end QED.FourLoop.LoopB

end
