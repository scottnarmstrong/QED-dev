/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerPlainIntegrable
public import QED.FourLoop.SetFour.InnerPath
import QED.FourLoop.SetFour.InnerKernelBound

/-!
# Group IV(d): the open line with one insertion at real momenta

At real momenta the electron denominator `a² + 2 i a₀` is as small as `𝐚²` near the hyperplane
`a₀ = 0`. Its inverse square is integrable near zero, so the integrand with one insertion converges
absolutely without a shift of the energies.

* `lineInt`: the photons with regulators, an open line with given propagators and the
  light-by-light tensor;
* `near`: an integrable function which bounds the inverse square of the electron denominator;
* `electron_near`: the bound of the electron propagator, uniform in the shift of the energy;
* `integrable_nearMajorant`, `integrable_lineInt`: the majorant and the integrand.
-/

public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### The integrand -/

/-- The photon propagators, the open line with the propagators `X` closed by `G`, and the
light-by-light tensor. -/
@[expose] noncomputable def lineInt (μ Λ : ℝ) (G : Spin) (X : Fin 3 → Spin)
    (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ j, photonReg μ Λ (sqC (photon z j))) *
    ∑ ν : Fin 4 → Fin 4, trace (G * lineWord ν X) * box (photon z) ν

section Norms

open scoped Matrix.Norms.Operator

private theorem word_norm (ν : Fin 4 → Fin 4) {X : Fin 3 → Spin} {b : Fin 3 → ℝ}
    (h : ∀ j, ‖X j‖ ≤ b j) : ‖lineWord ν X‖ ≤ b 0 * b 1 * b 2 := by
  have g := gammaE_norm_le
  have h1 := norm_mul_le_of_le (g (ν 0)) (h 0)
  have h2 := norm_mul_le_of_le (norm_mul_le_of_le h1 (g (ν 1))) (h 1)
  have h3 := norm_mul_le_of_le (norm_mul_le_of_le h2 (g (ν 2))) (h 2)
  exact (norm_mul_le_of_le h3 (g (ν 3))).trans_eq (by ring)

/-- **The bound of the integrand** by the bounds of the propagators, at admissible shifts. -/
theorem lineInt_bound {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a → ∀ (G : Spin) (X : Fin 3 → Spin)
      (b : Fin 3 → ℝ), (∀ j, ‖X j‖ ≤ b j * (1 + ‖a j‖)⁻¹) →
        ‖lineInt μ Λ G X (constPath κ a)‖ ≤ C * ‖G‖ * (∏ j, b j) * plain a := by
  obtain ⟨C₁, hC₁, H₁⟩ := photonReg_plain hμ hΛ
  obtain ⟨C₂, hC₂, H₂⟩ := box_photon_plain
  refine ⟨C₁ ^ 4 * (256 * (4 * C₂)), by positivity, fun κ a hA G X b hX => ?_⟩
  have hbox (ν : Fin 4 → Fin 4) : ‖box (photon (constPath κ a)) ν‖ ≤
      C₂ * (1 + ‖realPhoton a‖) ^ 4 := by
    simpa using H₂ μ κ a 1 hA le_rfl ν
  have hline (ν : Fin 4 → Fin 4) : ‖trace (G * lineWord ν X)‖ ≤
      4 * (‖G‖ * ((∏ j, b j) * ∏ j, (1 + ‖a j‖)⁻¹)) := by
    refine (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (word_norm ν hX).trans_eq ?_
    simp only [Fin.prod_univ_three]
    ring
  have hY0 : 0 ≤ ∏ j, (1 + ‖a j‖)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
  have hb0 : 0 ≤ ∏ j, b j := Finset.prod_nonneg fun j _ => by
    have h1 := (norm_nonneg _).trans (hX j)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have q1 : ‖∏ j, photonReg μ Λ (sqC (photon (constPath κ a) j))‖ ≤
      C₁ ^ 4 * ∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => H₁ κ a hA j).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    simp
  have q2 : ‖∑ ν : Fin 4 → Fin 4, trace (G * lineWord ν X) * box (photon (constPath κ a)) ν‖ ≤
      256 * (4 * (‖G‖ * ((∏ j, b j) * ∏ j, (1 + ‖a j‖)⁻¹)) *
        (C₂ * (1 + ‖realPhoton a‖) ^ 4)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (norm_mul_le _ _).trans
      (mul_le_mul (hline ν) (hbox ν) (norm_nonneg _) (by positivity))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [lineInt, norm_mul]
  refine (mul_le_mul q1 q2 (norm_nonneg _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => by positivity))).trans_eq ?_
  rw [plain]
  ring

/-! ### The electron near zero momentum -/

/-- A power of the energy times a power of the spatial part, near zero. -/
@[expose] noncomputable def near (x : Fin 4 → ℝ) : ℝ :=
  (Metric.ball (0 : ℝ) 1).indicator (fun t => ‖t‖ ^ (-(3 / 4) : ℝ)) (x 0) *
    (Metric.ball (0 : Fin 3 → ℝ) 1).indicator (fun p => ‖p‖ ^ (-(5 / 2) : ℝ)) (fun j => x j.succ)

theorem near_nonneg (x : Fin 4 → ℝ) : 0 ≤ near x :=
  mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
    (indicator_nonneg (fun _ _ => by positivity) _)

theorem integrable_near : Integrable near := by
  have h1 : Integrable ((Metric.ball (0 : ℝ) 1).indicator fun t : ℝ => ‖t‖ ^ (-(3 / 4) : ℝ)) := by
    refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 ?_
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3 / 4) (by simp) (by simp; norm_num)
      (.of_forall fun x => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  have h2 : Integrable ((Metric.ball (0 : Fin 3 → ℝ) 1).indicator
      fun p : Fin 3 → ℝ => ‖p‖ ^ (-(5 / 2) : ℝ)) := by
    refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 ?_
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5 / 2) (by simp) (by simp; norm_num)
      (.of_forall fun x => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).integrable_comp_of_integrable
    (h1.mul_prod h2)
  exact h

/-- **The electron propagator near and far**, uniformly in the shift of its energy. -/
theorem electron_near {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) (ha : a j 0 ≠ 0) (hs : ∃ l : Fin 3, a j l.succ ≠ 0) :
    ‖electron (constPath κ a j)‖ ≤ 2000 * (1 + near (a j)) * (1 + ‖a j‖)⁻¹ ∧
      ‖electron (constPath κ a j)‖ ^ 2 ≤ 2000 * (1 + near (a j)) * (1 + ‖a j‖)⁻¹ := by
  obtain ⟨hr, hi⟩ := electronDen_shift κ a j
  set D := sqC (constPath κ a j) + 2 * I * constPath κ a j 0 with hD
  have hx := norm_nonneg (a j)
  have d1 : ‖a j‖ ^ 2 ≤ ‖D‖ := by
    have := re_le_norm D
    have := sum_sq_ge (a j)
    nlinarith
  have d2 : |a j 0| ≤ ‖D‖ := by
    refine le_trans ?_ (abs_im_le_norm D)
    rw [hi, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - κ j),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (a j 0)]
  have hD0 : 0 < ‖D‖ := (abs_pos.2 ha).trans_le d2
  -- the numerator
  have num : ‖numE 1 (restE 1 - constPath κ a j)‖ ≤ 7 * (1 + ‖a j‖) := by
    have h : ‖restE 1 - constPath κ a j‖ ≤ 3 / 2 + ‖a j‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
      refine Fin.cases ?_ (fun l => ?_) μ
      · have e : (restE 1 - constPath κ a j) 0 =
            -((a j 0 : ℝ) : ℂ) + ((κ j - 1 : ℝ) : ℂ) * I := by
          simp [constPath, restE]; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_real, norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs (κ j - 1),
          abs_of_nonpos (by linarith)]
        have := norm_le_pi_norm (a j) 0
        linarith
      · have e : (restE 1 - constPath κ a j) l.succ = -((a j l.succ : ℝ) : ℂ) := by
          simp only [Pi.sub_apply, constPath, Fin.cons_succ]
          fin_cases l <;> simp [restE]
        rw [e, norm_neg, norm_real]
        have := norm_le_pi_norm (a j) l.succ
        linarith
    linarith [numE_norm_le (restE 1 - constPath κ a j)]
  have el : ‖electron (constPath κ a j)‖ ≤ ‖D‖⁻¹ * (7 * (1 + ‖a j‖)) := by
    rw [electron, norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_left num (by positivity)
  have n0 := near_nonneg (a j)
  have y1 : (1 + ‖a j‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have y0 : 0 < (1 + ‖a j‖)⁻¹ := by positivity
  rcases le_or_gt 1 ‖a j‖ with h | h
  · -- large momenta
    have e1 : ‖electron (constPath κ a j)‖ ≤ 28 * (1 + ‖a j‖)⁻¹ := by
      refine el.trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ hD0]
      nlinarith
    refine ⟨e1.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) y0.le
    · calc _ ≤ (28 * (1 + ‖a j‖)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
        _ = 784 * (1 + ‖a j‖)⁻¹ * (1 + ‖a j‖)⁻¹ := by ring
        _ ≤ 784 * 1 * (1 + ‖a j‖)⁻¹ := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) y0.le
  · -- small momenta
    set p : Fin 3 → ℝ := fun l => a j l.succ with hp
    have hp0 : 0 < ‖p‖ := by
      obtain ⟨l, hl⟩ := hs
      exact (norm_pos_iff.2 hl).trans_le (norm_le_pi_norm p l)
    have hpa : ‖p‖ ≤ ‖a j‖ :=
      (pi_norm_le_iff_of_nonneg hx).2 fun l => norm_le_pi_norm (a j) l.succ
    have h0a : ‖a j 0‖ < 1 := (norm_le_pi_norm (a j) 0).trans_lt h
    have hn : near (a j) = |a j 0| ^ (-(3 / 4) : ℝ) * ‖p‖ ^ (-(5 / 2) : ℝ) := by
      rw [near, indicator_of_mem (by simpa using h0a),
        indicator_of_mem (by simpa using hpa.trans_lt h), Real.norm_eq_abs]
    have hsq : (‖D‖⁻¹) ^ 2 ≤ near (a j) := by
      have q1 : ‖D‖ ^ (-(3 / 4) : ℝ) ≤ |a j 0| ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.2 ha) d2 (by norm_num)
      have q2 : ‖D‖ ^ (-(5 / 4) : ℝ) ≤ ‖p‖ ^ (-(5 / 2) : ℝ) := by
        have q3 : (‖p‖ ^ 2) ^ (-(5 / 4) : ℝ) = ‖p‖ ^ (-(5 / 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          norm_num
        rw [← q3]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          ((pow_le_pow_left₀ hp0.le hpa 2).trans d1) (by norm_num)
      have q4 : (‖D‖⁻¹) ^ 2 = ‖D‖ ^ (-(3 / 4) : ℝ) * ‖D‖ ^ (-(5 / 4) : ℝ) := by
        rw [← Real.rpow_add hD0, show (-(3 / 4) : ℝ) + -(5 / 4) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hD0.le, Real.rpow_natCast, inv_pow]
      rw [q4, hn]
      exact mul_le_mul q1 q2 (by positivity) (by positivity)
    have hD1 : 0 < ‖D‖⁻¹ := by positivity
    have e1 : ‖electron (constPath κ a j)‖ ≤ 14 * ‖D‖⁻¹ :=
      el.trans (by nlinarith)
    have yh : 1 / 2 ≤ (1 + ‖a j‖)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    constructor
    · refine e1.trans ?_
      nlinarith [sq_nonneg (‖D‖⁻¹ - 1)]
    · calc _ ≤ (14 * ‖D‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
        _ = 196 * (‖D‖⁻¹) ^ 2 := by ring
        _ ≤ _ := by nlinarith

end Norms

/-! ### The majorant -/

/-- The photon momenta among the five vectors `form`. -/
private def photonForm : Fin 4 → Fin 5 := ![0, 3, 4, 2]

private theorem norm_photonForm (a : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    ‖realPhoton a j‖ = ‖form (photonForm j) a‖ := by
  fin_cases j <;> simp [realPhoton, photonForm, form]

/-- The three vectors of a triple as a set. -/
private def tripleRange (B : Fin 8) : Finset (Fin 5) := Finset.univ.image (triple B)

private theorem triple_inj' (B : Fin 8) : Function.Injective (triple B) := by
  revert B; decide

private theorem prod_tripleRange (B : Fin 8) (f : Fin 5 → ℝ) :
    ∏ i ∈ tripleRange B, f i = ∏ j, f (triple B j) :=
  Finset.prod_image fun _ _ _ _ h => triple_inj' B h

/-- The small electron momenta `J` and enough photon momenta form a triple, without the photon
`j`. -/
private theorem exists_tripleRange : ∀ (j : Fin 4) (J : Finset (Fin 5)), J ⊆ {0, 1, 2} →
    ∃ B, J ⊆ tripleRange B ∧ tripleRange B \ J ⊆ (Finset.univ.erase j).image photonForm := by
  decide

private theorem photonForm_inj : Function.Injective photonForm := by decide

/-- The largest photon momentum cancels, and the electron lines are shared among the other
three. -/
private theorem plain_le_three (a : Fin 3 → Fin 4 → ℝ) : ∃ j : Fin 4,
    plain a ≤ ∏ i ∈ (Finset.univ.erase j).image photonForm,
      (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖realPhoton a j‖
  have hN : ‖realPhoton a‖ = ‖realPhoton a j‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) (norm_le_pi_norm _ j)
  refine ⟨j, ?_⟩
  set e : ℝ := ∏ j, (1 + ‖a j‖) with he
  have h0 := norm_nonneg (a 0)
  have h1 := norm_nonneg (a 1)
  have h2 := norm_nonneg (a 2)
  have e0 : e = (1 + ‖a 0‖) * (1 + ‖a 1‖) * (1 + ‖a 2‖) := by rw [he, Fin.prod_univ_three]
  have m01 := mul_nonneg h0 h1
  have m02 := mul_nonneg h0 h2
  have m12 := mul_nonneg h1 h2
  have m012 := mul_nonneg m01 h2
  have hle (i : Fin 4) : 1 + ‖realPhoton a i‖ ≤ e := by
    rw [e0]
    have t1 := norm_sub_le (a 1) (a 0)
    have t2 := norm_sub_le (a 2) (a 1)
    fin_cases i <;> simp only [realPhoton] <;> dsimp <;> (try rw [norm_neg]) <;> nlinarith
  have hepos : 0 < e := (by positivity : 0 < 1 + ‖realPhoton a 0‖).trans_le (hle 0)
  have share (i : Fin 4) : e ^ (-(1 / 3) : ℝ) ≤ (1 + ‖realPhoton a i‖) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (hle i) (by norm_num)
  have hcard : (Finset.univ.erase j).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hinv : ∏ j, (1 + ‖a j‖)⁻¹ = ∏ _i ∈ Finset.univ.erase j, e ^ (-(1 / 3) : ℝ) := by
    rw [Finset.prod_const, hcard, ← Real.rpow_natCast, ← Real.rpow_mul hepos.le,
      Finset.prod_inv_distrib, ← he, ← Real.rpow_neg_one]
    norm_num
  rw [Finset.prod_image fun _ _ _ _ h => photonForm_inj h, plain, hinv, hN,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hc : ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ * (1 + ‖realPhoton a j‖) ^ 4 = 1 :=
    inv_mul_cancel₀ (by positivity)
  calc _ = ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ * (1 + ‖realPhoton a j‖) ^ 4 *
        ∏ i ∈ Finset.univ.erase j, ((1 + ‖realPhoton a i‖) ^ 4)⁻¹ * e ^ (-(1 / 3) : ℝ) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = ∏ i ∈ Finset.univ.erase j, ((1 + ‖realPhoton a i‖) ^ 4)⁻¹ * e ^ (-(1 / 3) : ℝ) := by
        rw [hc, one_mul]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [← norm_photonForm]
        refine (mul_le_mul_of_nonneg_left (share i) (by positivity)).trans_eq ?_
        have hp : 0 < 1 + ‖realPhoton a i‖ := by positivity
        rw [show (-(13 / 3) : ℝ) = -((4 : ℕ) : ℝ) + -(1 / 3) by norm_num, Real.rpow_add hp,
          Real.rpow_neg hp.le ((4 : ℕ) : ℝ), Real.rpow_natCast]

/-- The function `plain` with the singularities of the electron lines at real momenta. -/
@[expose] noncomputable def nearMajorant (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  plain a * ∏ j, (1 + near (a j))

/-- One function for the photons at large momenta and for the electrons near zero. -/
private noncomputable def both (x : Fin 4 → ℝ) : ℝ := (1 + ‖x‖) ^ (-(13 / 3) : ℝ) + near x

private theorem integrable_both : Integrable both :=
  (integrable_one_add_norm (by simp; norm_num)).add integrable_near

private theorem integrable_three (B : Fin 8) :
    Integrable fun a => ∏ j, both (form (triple B j) a) := by
  set Φ : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 4 → ℝ) :=
    LinearMap.pi fun j => form (triple B j) with hΦ
  have hdet : LinearMap.det Φ ≠ 0 := by
    refine (LinearMap.isUnit_det Φ ?_).ne_zero
    exact (LinearMap.isUnit_iff_ker_eq_bot Φ).2 (LinearMap.ker_eq_bot.2 (triple_injective B))
  have hF : Integrable fun a : Fin 3 → Fin 4 → ℝ => ∏ j, both (a j) :=
    Integrable.fintype_prod fun _ => integrable_both
  refine Integrable.comp_aemeasurable (f := Φ) (g := fun a => ∏ j, both (a j)) ?_
    Φ.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
  exact hF.smul_measure ENNReal.ofReal_ne_top

private theorem nearMajorant_le (a : Fin 3 → Fin 4 → ℝ) :
    nearMajorant a ≤ 8 * ∑ B : Fin 8, ∏ j, both (form (triple B j) a) := by
  obtain ⟨j, hj⟩ := plain_le_three a
  have f0 (i : Fin 5) : 0 ≤ (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) := by positivity
  have f1 (i : Fin 5) : (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (form i a)]) (by norm_num)
  have b1 (i : Fin 5) : (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) ≤ both (form i a) :=
    le_add_of_nonneg_right (near_nonneg _)
  have b2 (i : Fin 5) : near (form i a) ≤ both (form i a) := le_add_of_nonneg_left (f0 i)
  have b0 (i : Fin 5) : 0 ≤ both (form i a) := (f0 i).trans (b1 i)
  have e : ∏ j, (1 + near (a j)) = ∑ J ∈ ({0, 1, 2} : Finset (Fin 5)).powerset,
      ∏ i ∈ J, near (form i a) := by
    rw [← Finset.prod_one_add, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, Fin.prod_univ_three, mul_assoc]
    rfl
  have c : (({0, 1, 2} : Finset (Fin 5)).powerset.card : ℝ) = 8 := by
    rw [Finset.card_powerset]
    norm_num
  rw [nearMajorant, e, Finset.mul_sum, ← c, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun J hJ => ?_
  obtain ⟨B, hB, hB'⟩ := exists_tripleRange j J (Finset.mem_powerset.1 hJ)
  have s1 : plain a ≤ ∏ i ∈ tripleRange B \ J, both (form i a) :=
    hj.trans ((Finset.prod_le_prod_of_subset_of_le_one₀ hB' (fun i _ => f0 i)
      fun i _ _ => f1 i).trans (Finset.prod_le_prod₀ (fun i _ => f0 i) fun i _ => b1 i))
  have s2 : ∏ i ∈ J, near (form i a) ≤ ∏ i ∈ J, both (form i a) :=
    Finset.prod_le_prod₀ (fun i _ => near_nonneg _) fun i _ => b2 i
  refine (mul_le_mul s1 s2 (Finset.prod_nonneg fun i _ => near_nonneg _)
    (Finset.prod_nonneg fun i _ => b0 i)).trans ?_
  rw [Finset.prod_sdiff hB, prod_tripleRange B fun i => both (form i a)]
  exact Finset.single_le_sum (f := fun B : Fin 8 => ∏ j, both (form (triple B j) a))
    (fun B _ => Finset.prod_nonneg fun j _ => b0 _) (Finset.mem_univ B)

theorem measurable_near : Measurable near := by
  unfold near
  refine Measurable.mul ?_ ?_
  · exact ((measurable_norm.pow_const _).indicator Metric.isOpen_ball.measurableSet).comp
      (measurable_pi_apply 0)
  · exact ((measurable_norm.pow_const _).indicator Metric.isOpen_ball.measurableSet).comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ)

/-- **The majorant at real momenta is integrable.** -/
theorem integrable_nearMajorant : Integrable nearMajorant := by
  refine ((integrable_finsetSum Finset.univ fun B _ => integrable_three B).const_mul 8).mono' ?_
    (.of_forall fun a => ?_)
  · have h1 := measurable_near
    have h2 := measurable_plain
    unfold nearMajorant
    fun_prop
  · have h0 : 0 ≤ nearMajorant a := (mul_nonneg (plain_nonneg a)
      (Finset.prod_nonneg fun j _ => by linarith [near_nonneg (a j)]))
    rw [Real.norm_of_nonneg h0]
    exact nearMajorant_le a

/-! ### The integrals with one insertion -/

/-- Almost everywhere no component of a momentum vanishes. -/
theorem ae_component_ne : ∀ᵐ a : Fin 3 → Fin 4 → ℝ, ∀ j μ, a j μ ≠ 0 := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun μ => ?_
  let L : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun a => a j μ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : LinearMap.ker L ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    have := LinearMap.congr_fun h fun _ _ => 1
    simp [L] at this
  exact measure_mono_null (fun a ha => by simpa [L] using ha)
    (Measure.addHaar_submodule volume _ h)

theorem measurable_lineTrace (G : Spin) (ν : Fin 4 → Fin 4) {T : Type*} [MeasurableSpace T]
    {X : T → Fin 3 → Spin} (hX : ∀ j α β, Measurable fun t => X t j α β) :
    Measurable fun t => trace (G * lineWord ν (X t)) := by
  have hc : Continuous fun Y : Fin 3 → Fin 4 → Fin 4 → ℂ =>
      trace (G * lineWord ν fun j => Matrix.of (Y j)) := by
    unfold lineWord
    fun_prop
  exact hc.measurable.comp (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun α =>
    measurable_pi_iff.2 fun β => hX j α β)

theorem measurable_lineInt (μ Λ : ℝ) (G : Spin) {T : Type*} [MeasurableSpace T]
    {X : T → Fin 3 → Spin} (hX : ∀ j α β, Measurable fun t => X t j α β)
    {z : T → Fin 3 → Fin 4 → ℂ} (hz : Measurable z) :
    Measurable fun t => lineInt μ Λ G (X t) (z t) := by
  unfold lineInt photonReg sqC
  have h (j ρ : Fin 4) : Measurable fun t => photon (z t) j ρ :=
    (measurable_pi_apply ρ).comp ((measurable_pi_apply j).comp (measurable_photon.comp hz))
  refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => ?_)
    (Finset.measurable_fun_sum _ fun ν _ => (measurable_lineTrace G ν hX).mul
      ((measurable_box ν).comp (measurable_photon.comp hz)))
  fun_prop

theorem measurable_electron : ∀ α β, Measurable fun z => electron z α β := by
  intro α β
  unfold electron sqC numE slashE
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, Pi.sub_apply]
  fun_prop

/-- The propagators of the open line, with one insertion `A` on the line `i`, or without
insertion. -/
@[expose] noncomputable def inserted (S : Fin 3 → Spin) (A : Spin) : Option (Fin 3) → Fin 3 → Spin
  | none => S
  | some i => Function.update S i (S i * A * S i)

theorem constPath_zero (a : Fin 3 → Fin 4 → ℝ) : constPath 0 a = fun j => castE (a j) := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ <;> simp [constPath, castE]

theorem adm_zero (μ : ℝ) (a : Fin 3 → Fin 4 → ℝ) : Adm μ 0 a := by
  refine ⟨fun _ => le_rfl, fun _ => by norm_num, fun j => ?_⟩
  have h0 : photonShift 0 j = 0 := by fin_cases j <;> simp [photonShift]
  rw [h0]
  have : 0 ≤ ∑ l : Fin 3, realPhoton a j l.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg μ]

section Norms

open scoped Matrix.Norms.Operator

/-- **The bound with at most one insertion**, uniformly in the admissible shifts. -/
theorem lineInt_near {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a → (∀ j μ, a j μ ≠ 0) → ∀ i,
      ‖lineInt μ Λ G (inserted (fun j => electron (constPath κ a j)) A i) (constPath κ a)‖ ≤
        C * nearMajorant a := by
  obtain ⟨C, hC, h⟩ := lineInt_bound hμ hΛ
  refine ⟨C * ‖G‖ * (2000 * (1 + ‖A‖)) ^ 3, by positivity, fun κ a hA ha i => ?_⟩
  have el (j : Fin 3) := electron_near (κ := κ) a (hA.nonneg j) (hA.le_half j) (ha j 0) ⟨0, ha j _⟩
  have hb (j : Fin 3) : ‖inserted (fun j => electron (constPath κ a j)) A i j‖ ≤
      2000 * (1 + ‖A‖) * (1 + near (a j)) * (1 + ‖a j‖)⁻¹ := by
    have r0 : 0 ≤ 2000 * (1 + near (a j)) * (1 + ‖a j‖)⁻¹ := (norm_nonneg _).trans (el j).1
    have one : ‖electron (constPath κ a j)‖ ≤
        2000 * (1 + ‖A‖) * (1 + near (a j)) * (1 + ‖a j‖)⁻¹ := by
      nlinarith [(el j).1, mul_nonneg (norm_nonneg A) r0]
    match i with
    | none => exact one
    | some i =>
      rw [inserted, Function.update_apply]
      split_ifs with hj
      · subst hj
        calc _ ≤ ‖electron (constPath κ a j)‖ * ‖A‖ * ‖electron (constPath κ a j)‖ :=
              norm_mul_le_of_le (norm_mul_le _ _) le_rfl
          _ = ‖A‖ * ‖electron (constPath κ a j)‖ ^ 2 := by ring
          _ ≤ ‖A‖ * (2000 * (1 + near (a j)) * (1 + ‖a j‖)⁻¹) :=
              mul_le_mul_of_nonneg_left (el j).2 (norm_nonneg _)
          _ ≤ _ := by nlinarith
      · exact one
  refine (h κ a hA G _ _ hb).trans_eq ?_
  rw [nearMajorant, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end Norms

theorem measurable_inserted {T : Type*} [MeasurableSpace T] {S : T → Fin 3 → Spin}
    (hS : ∀ j α β, Measurable fun t => S t j α β) (A : Spin) (i : Option (Fin 3)) :
    ∀ j α β, Measurable fun t => inserted (S t) A i j α β := by
  intro j α β
  match i with
  | none => exact hS j α β
  | some i =>
    simp only [inserted, Function.update_apply]
    split_ifs
    · simp only [Matrix.mul_apply]
      fun_prop
    · exact hS j α β

/-- **The integrand with at most one insertion is integrable at real momenta.** -/
theorem integrable_lineInt {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin)
    (i : Option (Fin 3)) : Integrable fun a : Fin 3 → Fin 4 → ℝ =>
      lineInt μ Λ G (inserted (fun j => electron (castE (a j))) A i) fun j => castE (a j) := by
  obtain ⟨C, -, h⟩ := lineInt_near hμ hΛ G A
  have hc : Measurable fun (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) => castE (a j) := by
    unfold castE
    fun_prop
  refine (integrable_nearMajorant.const_mul C).mono' (measurable_lineInt μ Λ G
    (measurable_inserted (fun j α β => (measurable_electron α β).comp
      ((measurable_pi_apply j).comp hc)) A i) hc).aestronglyMeasurable ?_
  filter_upwards [ae_component_ne] with a ha
  have := h 0 a (adm_zero μ a) ha i
  simpa only [constPath_zero] using this

end QED.FourLoop.InnerLight

end
