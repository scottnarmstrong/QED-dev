/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.ThreeLoopRotation
public import QED.TwoLoop.JointIntegralInvariance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.LinearCombination

/-!
# Rotation of the loop energies around real shifts

The joint energy-first integral of a function `G ε` of complex loop momenta is moved to the contour
`ℓ⁰ = b + i ℓ⁴` with real shifts `b`, and `ε → 0⁺` is taken there (`tendsto_jointEnergyFirst_shift`).

The denominators are `ω² - (a t + b)² - i ε` with `b² < ω²`. For `a = x + i y` they satisfy

  `y Re D - x Im D = y (ω² - b² + |a|² t²) + x ε`,

so that `D` is bounded below for `y > 0` and `x ≥ 0`, uniformly in `ε ≥ 0`, and for every real `x`
at `ε = 0` (`le_norm_shiftDen`). On the first part of the rotation, which starts at `y = 0`, the
bound is used at a fixed `ε > 0` (`exists_le_norm_shiftDen`).

The steps are: real translation of the energies, rotation from `a = 1` to `a = 1 + i` at `ε > 0`,
`ε → 0⁺` by dominated convergence, and rotation from `(1 + i) / 2` to `i` at `ε = 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.Integration.ThreeLoop (rotRect integral_eq_rotate scaledIntegral
  scaledIntegral_mul_ofReal one_mem_rotRect one_add_mem_rotRect)
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (joinMomenta)

namespace QED.ChainProof.SetECtProj

/-! ### The denominators -/

/-- The denominator `ω² - (a t + b)² - i ε`. -/
noncomputable def shiftDen (w ε : ℝ) (a : ℂ) (b t : ℝ) : ℂ :=
  -(a * t + b) ^ 2 + (w : ℂ) - (ε : ℂ) * I

theorem shiftDen_re (w ε : ℝ) (a : ℂ) (b t : ℝ) :
    (shiftDen w ε a b t).re = w - (a.re * t + b) ^ 2 + (a.im * t) ^ 2 := by
  simp [shiftDen, pow_two]
  ring

theorem shiftDen_im (w ε : ℝ) (a : ℂ) (b t : ℝ) :
    (shiftDen w ε a b t).im = -(2 * (a.re * t + b) * (a.im * t)) - ε := by
  simp [shiftDen, pow_two]
  ring

theorem shiftDen_identity (w ε : ℝ) (a : ℂ) (b t : ℝ) :
    a.im * (shiftDen w ε a b t).re - a.re * (shiftDen w ε a b t).im =
      a.im * (w - b ^ 2 + (a.re ^ 2 + a.im ^ 2) * t ^ 2) + a.re * ε := by
  rw [shiftDen_re, shiftDen_im]
  ring

/-- **The lower bound off the real axis.** -/
theorem le_norm_shiftDen {w ε b t y₀ R : ℝ} {a : ℂ} (hy : 0 < y₀) (hya : y₀ ≤ a.im)
    (hR : |a.re| + a.im ≤ R) (hxε : 0 ≤ a.re * ε) (hb : b ^ 2 ≤ w) :
    y₀ / R * (w - b ^ 2 + y₀ ^ 2 * t ^ 2) ≤ ‖shiftDen w ε a b t‖ := by
  have hR0 : 0 < R := by linarith [abs_nonneg a.re]
  set D := shiftDen w ε a b t
  have h1 : a.im * D.re - a.re * D.im ≤ R * ‖D‖ := by
    have h2 := abs_re_le_norm D
    have h3 := abs_im_le_norm D
    have h4 : a.im * D.re ≤ a.im * ‖D‖ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (by linarith)
    have h5 : -(a.re * D.im) ≤ |a.re| * ‖D‖ := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [norm_nonneg D]
  rw [shiftDen_identity] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hR0, mul_comm ‖D‖]
  refine le_trans ?_ h1
  have h6 : y₀ ^ 2 * t ^ 2 ≤ (a.re ^ 2 + a.im ^ 2) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a.re]) (sq_nonneg t)
  have h7 : 0 ≤ w - b ^ 2 + y₀ ^ 2 * t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg y₀) (sq_nonneg t)]
  calc y₀ * (w - b ^ 2 + y₀ ^ 2 * t ^ 2) ≤ a.im * (w - b ^ 2 + y₀ ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right hya h7
    _ ≤ a.im * (w - b ^ 2 + (a.re ^ 2 + a.im ^ 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ _ := by linarith

/-- **The lower bound on `rotRect 2`** at a fixed `ε > 0`. -/
theorem exists_le_norm_shiftDen {w ε b : ℝ} (hε : 0 < ε) (hb : b ^ 2 ≤ w) :
    ∃ c, 0 < c ∧ ∀ a ∈ rotRect 2, ∀ t : ℝ, c * (1 + |t|) ^ 2 ≤ ‖shiftDen w ε a b t‖ := by
  have hw : 0 ≤ w := (sq_nonneg b).trans hb
  set T := 4 * |b| + 4 * (w + ε + 1) + 1 with hT
  have hT1 : 1 ≤ T := by have := abs_nonneg b; linarith
  refine ⟨min (1 / 128) (ε / 8 / (1 + T) ^ 2), by positivity, fun a ha t => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha
  set D := shiftDen w ε a b t with hD
  rcases le_total |t| T with ht | ht
  · -- small energies: the identity
    have h5 : a.im * D.re - a.re * D.im ≤ 4 * ‖D‖ := by
      have h6 := abs_le.1 (abs_re_le_norm D)
      have h7 := abs_le.1 (abs_im_le_norm D)
      nlinarith [norm_nonneg D]
    rw [hD, shiftDen_identity, ← hD] at h5
    have h8 : 0 ≤ a.im * (w - b ^ 2 + (a.re ^ 2 + a.im ^ 2) * t ^ 2) :=
      mul_nonneg h3 (add_nonneg (by linarith) (by positivity))
    have h9 : ε / 8 ≤ ‖D‖ := by nlinarith
    refine le_trans ?_ h9
    calc _ ≤ ε / 8 / (1 + T) ^ 2 * (1 + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ε / 8 / (1 + T) ^ 2 * (1 + T) ^ 2 := by gcongr
      _ = ε / 8 := by field_simp
  · -- large energies
    have h5 : |t| / 2 - |b| ≤ ‖a * t + b‖ := by
      have h6 := norm_sub_norm_le (a * t) (-(b : ℂ))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h6
      have h7 : 1 / 2 ≤ ‖a‖ := h1.trans ((le_abs_self _).trans (abs_re_le_norm a))
      nlinarith [abs_nonneg t]
    have h6 : |t| / 4 ≤ ‖a * t + b‖ := by
      have := abs_nonneg b
      linarith
    have h7 : ‖a * t + b‖ ^ 2 - (w + ε) ≤ ‖D‖ := by
      have h8 := norm_sub_norm_le ((a * t + b) ^ 2) ((w : ℂ) - (ε : ℂ) * I)
      have h9 : ‖(w : ℂ) - (ε : ℂ) * I‖ ≤ w + ε := by
        refine (norm_sub_le _ _).trans ?_
        simp [abs_of_nonneg hw, abs_of_pos hε]
      have h10 : ‖(a * t + b) ^ 2 - ((w : ℂ) - (ε : ℂ) * I)‖ = ‖D‖ := by
        rw [← norm_neg, hD, shiftDen]
        congr 1
        ring
      rw [h10, norm_pow] at h8
      linarith
    have h8 : (|t| / 4) ^ 2 ≤ ‖a * t + b‖ ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    have h9 : (1 : ℝ) ≤ |t| := hT1.trans ht
    have h10 : 4 * (w + ε + 1) ≤ |t| := by have := abs_nonneg b; linarith
    have h11 : 1 / 128 * (1 + |t|) ^ 2 ≤ ‖D‖ := by
      refine le_trans ?_ h7
      refine le_trans ?_ (sub_le_sub_right h8 _)
      nlinarith [sq_nonneg (w + ε)]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h11

/-! ### The contour -/

variable {L : ℕ}

/-- The loop momenta with energies `a ℓ⁰ + b`. -/
noncomputable def shiftPt (a : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    Fin L → Fin 4 → ℂ :=
  fun s => Fin.cons (a * ℓ s 0 + b s) fun j => (ℓ s j.succ : ℂ)

theorem continuous_shiftPt (a : ℂ) (b : Fin L → ℝ) : Continuous (shiftPt a b) := by
  refine continuous_pi fun s => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [shiftPt, Fin.cons_zero, Fin.cons_succ] <;>
    fun_prop

theorem differentiable_shiftPt (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    Differentiable ℂ fun a => shiftPt a b ℓ := by
  refine differentiable_pi.2 fun s => differentiable_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [shiftPt, Fin.cons_zero, Fin.cons_succ] <;>
    fun_prop

theorem continuous_joinMomenta_left (v : Fin L → Fin 3 → ℝ) :
    Continuous fun τ : Fin L → ℝ => joinMomenta τ v := by
  refine continuous_pi fun s => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ <;>
    simp only [joinMomenta, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem shiftPt_smul (a : ℂ) (b : Fin L → ℝ) (r : ℝ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    shiftPt a b (joinMomenta (r • τ) v) = shiftPt (r * a) b (joinMomenta τ v) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [shiftPt, joinMomenta, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp [shiftPt, joinMomenta]

theorem shiftPt_one (b : Fin L → ℝ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    shiftPt 1 b (joinMomenta τ v) = fun s μ => ((joinMomenta (τ + b) v s μ : ℝ) : ℂ) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [shiftPt, joinMomenta]

/-- The splitting of the loop momenta into spatial parts and energies preserves the measure. -/
theorem measurePreserving_joinMomenta (L : ℕ) : MeasurePreserving
    (fun x : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) => joinMomenta x.2 x.1) := by
  have h1 : MeasurePreserving (Prod.swap : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) → _) :=
    Measure.measurePreserving_swap
  have h2 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)).symm
  have h3 := volume_preserving_pi (ι := Fin L)
    (fun _ => (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm)
  have := h3.comp (h2.comp h1)
  convert this using 1
  funext x s
  simp [joinMomenta, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem integrable_join {K : (Fin L → Fin 4 → ℝ) → ℂ} (hK : Integrable K) :
    Integrable (fun x : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) => K (joinMomenta x.2 x.1))
      (volume.prod volume) :=
  ((measurePreserving_joinMomenta L).integrable_comp hK.aestronglyMeasurable).mpr hK

theorem integral_join {K : (Fin L → Fin 4 → ℝ) → ℂ} (hK : Integrable K) :
    ∫ v, ∫ τ, K (joinMomenta τ v) = ∫ ℓ, K ℓ := by
  have h := measurePreserving_joinMomenta L
  rw [← integral_prod (fun x : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) => K (joinMomenta x.2 x.1))
    (integrable_join hK), ← h.map_eq, integral_map h.measurable.aemeasurable
      (by rw [h.map_eq]; exact hK.aestronglyMeasurable)]
  rfl

/-- The hypotheses of `tendsto_jointEnergyFirst_shift`: holomorphy of `G ε` on the two parts of the
rotation, bounds at fixed spatial momenta there, and an integrable bound in all momenta at the
angles `1 + i` and `i`. -/
structure ShiftBound (G : ℝ → (Fin L → Fin 4 → ℂ) → ℂ) (b : Fin L → ℝ) : Prop where
  diff₁ : ∀ ε, 0 < ε → ∀ z ∈ rotRect 2, ∀ ℓ, DifferentiableAt ℂ (G ε) (shiftPt z b ℓ)
  diff₂ : ∀ z ∈ rotRect 2, ∀ ℓ, DifferentiableAt ℂ (G 0) (shiftPt ((1 + I) / 2 * z) b ℓ)
  bound₁ : ∀ ε, 0 < ε → ∀ v, ∃ g : (Fin L → ℝ) → ℝ, Integrable g ∧ ∀ z ∈ rotRect 2, ∀ τ,
    ‖G ε (shiftPt z b (joinMomenta τ v))‖ ≤ g τ
  bound₂ : ∀ v, ∃ g : (Fin L → ℝ) → ℝ, Integrable g ∧ ∀ z ∈ rotRect 2, ∀ τ,
    ‖G 0 (shiftPt ((1 + I) / 2 * z) b (joinMomenta τ v))‖ ≤ g τ
  bound : ∃ g : (Fin L → Fin 4 → ℝ) → ℝ, Integrable g ∧
    (∀ ε, 0 < ε → ε ≤ 1 → ∀ ℓ, ‖G ε (shiftPt (1 + I) b ℓ)‖ ≤ g ℓ) ∧
      ∀ ℓ, ‖G 0 (shiftPt I b ℓ)‖ ≤ g ℓ
  lim : ∀ ℓ, Tendsto (fun ε => G ε (shiftPt (1 + I) b ℓ)) (𝓝[>] 0)
    (𝓝 (G 0 (shiftPt (1 + I) b ℓ)))

namespace ShiftBound

variable {G : ℝ → (Fin L → Fin 4 → ℂ) → ℂ} {b : Fin L → ℝ}

private theorem one_add_I_mem : (1 + I : ℂ) ∈ rotRect 2 := by
  simpa using one_add_mem_rotRect (h := 2) zero_le_one one_le_two

private theorem two_mem : (2 : ℂ) ∈ rotRect 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem half_mul_two : (1 + I) / 2 * 2 = (1 + I : ℂ) := by ring

private theorem half_mul_self : (1 + I) / 2 * (1 + I) = I := by
  linear_combination I_sq / 2

/-- The rotation at fixed spatial momenta, from `a₀` to `a₀ (1 + i)`. -/
private theorem rotate {F : (Fin L → Fin 4 → ℂ) → ℂ} {a₀ : ℂ}
    (hd : ∀ z ∈ rotRect 2, ∀ ℓ, DifferentiableAt ℂ F (shiftPt (a₀ * z) b ℓ))
    (v : Fin L → Fin 3 → ℝ) {g : (Fin L → ℝ) → ℝ} (hg : Integrable g)
    (hb : ∀ z ∈ rotRect 2, ∀ τ, ‖F (shiftPt (a₀ * z) b (joinMomenta τ v))‖ ≤ g τ) :
    ∫ τ, F (shiftPt a₀ b (joinMomenta τ v)) =
      (1 + I) ^ L * ∫ τ, F (shiftPt (a₀ * (1 + I)) b (joinMomenta τ v)) := by
  have h := integral_eq_rotate (f := fun z τ => F (shiftPt (a₀ * z) b (joinMomenta τ v)))
    (fun z τ r _ => by rw [shiftPt_smul]; congr 2; ring) two_pos hg hb
    (fun τ z hz => (hd z hz _).comp z (f := fun z => shiftPt (a₀ * z) b (joinMomenta τ v))
      ((differentiable_shiftPt b _ _).comp z (by fun_prop)))
    (fun z hz => (continuous_iff_continuousAt.2 fun τ => (hd z hz _).continuousAt.comp
      (f := fun τ => shiftPt (a₀ * z) b (joinMomenta τ v))
      ((continuous_shiftPt _ b).comp (continuous_joinMomenta_left v)).continuousAt
        ).aestronglyMeasurable) one_pos one_lt_two
  simpa using h

/-- **The limit `ε → 0⁺` of the joint energy-first integral on the shifted contour.** -/
theorem tendsto (H : ShiftBound G b) :
    Tendsto (fun ε => jointEnergyFirstIntegral L fun ℓ => G ε fun s μ => ((ℓ s μ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (I ^ L * ∫ ℓ, G 0 (shiftPt I b ℓ))) := by
  obtain ⟨g, hg, hg1, hg0⟩ := H.bound
  have hc1 : ∀ ε, 0 < ε → Continuous fun ℓ => G ε (shiftPt (1 + I) b ℓ) := fun ε hε =>
    continuous_iff_continuousAt.2 fun ℓ => (H.diff₁ ε hε _ one_add_I_mem ℓ).continuousAt.comp
      (continuous_shiftPt _ b).continuousAt
  have hc0 : ∀ z ∈ rotRect 2, Continuous fun ℓ => G 0 (shiftPt ((1 + I) / 2 * z) b ℓ) :=
    fun z hz => continuous_iff_continuousAt.2 fun ℓ => (H.diff₂ z hz ℓ).continuousAt.comp
      (continuous_shiftPt _ b).continuousAt
  have hi1 : ∀ ε, 0 < ε → ε ≤ 1 → Integrable fun ℓ => G ε (shiftPt (1 + I) b ℓ) :=
    fun ε hε h1 => hg.mono' (hc1 ε hε).aestronglyMeasurable (.of_forall (hg1 ε hε h1))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hε
  -- the first part
  have hA : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 + I) ^ L * ∫ ℓ, G ε (shiftPt (1 + I) b ℓ) =
      jointEnergyFirstIntegral L fun ℓ => G ε fun s μ => ((ℓ s μ : ℝ) : ℂ) := by
    filter_upwards [hev] with ε hε
    rw [← integral_join (hi1 ε hε.1 hε.2), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    obtain ⟨g', hg', hb'⟩ := H.bound₁ ε hε.1 v
    have h := rotate (F := G ε) (b := b) (a₀ := 1)
      (fun z hz ℓ => by rw [one_mul]; exact H.diff₁ ε hε.1 z hz ℓ) v hg'
      (fun z hz τ => by rw [one_mul]; exact hb' z hz τ)
    rw [one_mul] at h
    simp only
    rw [← h]
    simp only [shiftPt_one]
    exact integral_add_right_eq_self
      (fun τ => G ε fun s μ => ((joinMomenta τ v s μ : ℝ) : ℂ)) b
  -- the limit
  have hB : Tendsto (fun ε => ∫ ℓ, G ε (shiftPt (1 + I) b ℓ)) (𝓝[>] 0)
      (𝓝 (∫ ℓ, G 0 (shiftPt (1 + I) b ℓ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg (.of_forall H.lim)
    · filter_upwards [hev] with ε hε using (hc1 ε hε.1).aestronglyMeasurable
    · filter_upwards [hev] with ε hε using .of_forall (hg1 ε hε.1 hε.2)
  -- the second part
  have hi0 : Integrable fun ℓ => G 0 (shiftPt (1 + I) b ℓ) := by
    refine hg.mono' ?_ (.of_forall fun ℓ => ?_)
    · simpa only [half_mul_two] using (hc0 2 two_mem).aestronglyMeasurable
    · refine le_of_tendsto (H.lim ℓ).norm ?_
      filter_upwards [hev] with ε hε using hg1 ε hε.1 hε.2 ℓ
  have hiI : Integrable fun ℓ => G 0 (shiftPt I b ℓ) := by
    refine hg.mono' ?_ (.of_forall hg0)
    simpa only [half_mul_self] using (hc0 _ one_add_I_mem).aestronglyMeasurable
  have hC : (1 + I) ^ L * ∫ ℓ, G 0 (shiftPt (1 + I) b ℓ) = I ^ L * ∫ ℓ, G 0 (shiftPt I b ℓ) := by
    rw [← integral_join hi0, ← integral_join hiI, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    obtain ⟨g', hg', hb'⟩ := H.bound₂ v
    have h := rotate (F := G 0) (b := b) H.diff₂ v hg' hb'
    have h2 := scaledIntegral_mul_ofReal (n := L)
      (f := fun z τ => G 0 (shiftPt ((1 + I) / 2 * z) b (joinMomenta τ v)))
      (fun z τ r _ => by rw [shiftPt_smul]; congr 2; ring) 1 (r := 2) two_pos
    simp only [scaledIntegral, ofReal_ofNat, mul_one, half_mul_two, one_pow, one_mul] at h2
    rw [half_mul_self] at h
    simp only
    have h3 : (1 + I : ℂ) ^ L * (1 + I) ^ L = 2 ^ L * I ^ L := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      linear_combination I_sq
    have h4 : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
    refine mul_left_cancel₀ h4 ?_
    linear_combination (1 + I) ^ L * h2 + (1 + I) ^ L * h +
      (∫ τ, G 0 (shiftPt I b (joinMomenta τ v))) * h3
  rw [← hC]
  exact (tendsto_const_nhds.mul hB).congr' hA

end ShiftBound

end QED.ChainProof.SetECtProj

end
