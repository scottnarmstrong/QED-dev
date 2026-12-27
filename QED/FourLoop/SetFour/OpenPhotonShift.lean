/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Normed

/-!
# Group IV(c): the shift of the energy of the inner photon

* `integral_lower`: the integral of a holomorphic function over the real line and over a parallel
  line below it;
* `propAt`: the electron propagator at a complex momentum;
* `le_norm_denAt`: after the shift `l₀ - i η` every electron denominator is bounded below by
  `‖z‖² + |z₀| + η`, up to a constant;
* `denAt_inv_le`: the same bound in terms of the denominator without the inner photon.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl (gammaE numE castE sqE restE electronDen slashE)

namespace QED.FourLoop.OpenPhoton

/-- **The shift of a line** in the lower half plane. -/
theorem integral_lower {f : ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hd : DifferentiableOn ℂ f {z | -η ≤ z.im ∧ z.im ≤ 0})
    (h0 : Integrable fun x : ℝ => f x) (h1 : Integrable fun x : ℝ => f (x - η * I))
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hv : ∀ x y : ℝ, 0 ≤ y → y ≤ η → ‖f (x - y * I)‖ ≤ g |x|) :
    ∫ x : ℝ, f (x - η * I) = ∫ x : ℝ, f x := by
  have rect (T : ℝ) : ((∫ x in -T..T, f (x - η * I)) - ∫ x in -T..T, f x) =
      -(I * ∫ y in -η..0, f (T + y * I)) + I * ∫ y in -η..0, f (-T + y * I) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-T - η * I) T
      (hd.mono fun z hz => by
        have h2 := (Complex.mem_reProdIm.1 hz).2
        simp only [sub_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one,
          neg_zero, add_zero, zero_sub] at h2
        rw [uIcc_of_le (by linarith)] at h2
        exact h2)
    simp only [sub_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one,
      neg_zero, add_zero, zero_sub, sub_re, neg_re, mul_re, sub_zero, ofReal_zero, zero_mul,
      smul_eq_mul, sub_self] at h
    have e (x : ℝ) : f (x + -η * I) = f (x - η * I) := by congr 1; ring
    simp only [ofReal_neg, e] at h
    linear_combination h
  have hT : Tendsto (fun T : ℝ => -(I * ∫ y in -η..0, f (T + y * I)) +
      I * ∫ y in -η..0, f (-T + y * I)) atTop (𝓝 0) := by
    have side (σ : ℝ → ℝ) (hσ : ∀ T, |σ T| = |T|) :
        Tendsto (fun T : ℝ => ∫ y in -η..0, f (σ T + y * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T => g T * |0 - -η|) ?_ (by simpa using hg.mul_const _)
      filter_upwards [eventually_ge_atTop 0] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le (by linarith)] at hy
      have := hv (σ T) (-y) (by linarith [hy.2]) (by linarith [hy.1])
      rw [hσ, abs_of_nonneg hT] at this
      refine le_trans (le_of_eq ?_) this
      congr 2; push_cast; ring
    have a := side id fun _ => rfl
    have b := side Neg.neg fun _ => abs_neg _
    simp only [id, ofReal_neg] at a b
    simpa using (a.const_mul I).neg.add (b.const_mul I)
  have l1 := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have l0 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  exact sub_eq_zero.1 (tendsto_nhds_unique ((l1.sub l0).congr rect) hT)

/-! ### Denominators at complex energies -/

/-- The electron denominator at a complex momentum. -/
noncomputable def denAt (z : Fin 4 → ℂ) : ℂ := ∑ μ, z μ ^ 2 + 2 * I * z 0

/-- The electron propagator at a complex momentum. -/
noncomputable def propAt (z : Fin 4 → ℂ) : Mat := (denAt z)⁻¹ • numE 1 (restE 1 - z)

theorem denAt_cast (k : E4) : denAt (castE k) = electronDen 1 k := by
  simp [denAt, electronDen, castE, sqE]

theorem propAt_cast (k : E4) : propAt (castE k) = lineProp k := by
  rw [propAt, denAt_cast, lineProp]

/-- The momentum with the energy moved down by `η`. -/
noncomputable def lower (η : ℝ) (l : E4) : Fin 4 → ℂ :=
  fun μ => (l μ : ℂ) - if μ = 0 then η * I else 0

theorem denAt_lower (η : ℝ) (z : E4) : denAt (lower η z) =
    ((sqE z + 2 * η - η ^ 2 : ℝ) : ℂ) + ((2 * z 0 * (1 - η) : ℝ) : ℂ) * I := by
  simp only [denAt, lower, sqE, Fin.sum_univ_four]
  simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, sub_zero, Fin.reduceEq]
  push_cast
  linear_combination ((η : ℂ) ^ 2 - 2 * η) * I_sq

theorem sqE_nonneg_all (z : E4) : 0 ≤ sqE z := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The quantity which controls the shifted denominators. -/
noncomputable def height (η : ℝ) (z : E4) : ℝ := sqE z + |z 0| + η

theorem height_le (z : E4) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    height η z ≤ 2 * ‖denAt (lower η z)‖ := by
  have a := abs_re_le_norm (denAt (lower η z))
  have b := abs_im_le_norm (denAt (lower η z))
  have hs := sqE_nonneg_all z
  rw [denAt_lower] at a b ⊢
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at a b
  have a' := (le_abs_self _).trans a
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - η)] at b
  have : |z 0| ≤ 2 * |z 0| * (1 - η) := by nlinarith [abs_nonneg (z 0)]
  unfold height
  nlinarith

/-- A momentum in units of the shift. -/
noncomputable def ratio (η : ℝ) (l : E4) : ℝ := sqE l / η ^ 2

theorem ratio_nonneg (η : ℝ) (l : E4) : 0 ≤ ratio η l := div_nonneg (sqE_nonneg_all l) (sq_nonneg η)

theorem abs_le_ratio {η : ℝ} (h0 : 0 < η) (l : E4) (μ : Fin 4) :
    |l μ| ≤ η * (1 + ratio η l) / 2 := by
  have h1 : l μ ^ 2 ≤ sqE l := Finset.single_le_sum (f := fun μ => l μ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
  have h2 : sqE l = η ^ 2 * ratio η l := by rw [ratio]; field_simp
  have h3 := ratio_nonneg η l
  refine abs_le_of_sq_le_sq (b := η * (1 + ratio η l) / 2) ?_ (by positivity)
  nlinarith [sq_nonneg (η * (1 - ratio η l))]

theorem norm_electronDen_le (k : E4) : ‖electronDen 1 k‖ ≤ sqE k + 2 * |k 0| := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (sqE_nonneg_all k)]
  simp

/-- The denominator without the inner photon against the shifted one with it. -/
theorem den_le_height {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (k l : E4) :
    η + ‖electronDen 1 k‖ ≤ 5 * (1 + ratio η l) * height η (k + l) := by
  have hr := ratio_nonneg η l
  have hs : sqE k ≤ 2 * sqE (k + l) + 2 * sqE l := by
    simp only [sqE, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_le_sum fun μ _ => by nlinarith [sq_nonneg (k μ + 2 * l μ)]
  have h2 : sqE l = η * (η * ratio η l) := by rw [ratio]; field_simp
  have h3 : |k 0| ≤ |(k + l) 0| + |l 0| := by
    have := abs_sub ((k + l) 0) (l 0)
    simpa using this
  have h4 := abs_le_ratio h0 l 0
  have h5 : η * ratio η l ≤ ratio η l / 2 := by nlinarith
  have h6 : η * (η * ratio η l) ≤ η * (ratio η l / 2) := mul_le_mul_of_nonneg_left h5 h0.le
  have h7 := norm_electronDen_le k
  have h8 := sqE_nonneg_all (k + l)
  have h9 := abs_nonneg ((k + l) 0)
  have h10 : 0 ≤ ratio η l * (sqE (k + l) + |(k + l) 0|) := by positivity
  have h11 : 0 ≤ ratio η l * η := by positivity
  unfold height
  nlinarith

theorem height_pos {η : ℝ} (h0 : 0 < η) (z : E4) : 0 < height η z := by
  have := sqE_nonneg_all z
  unfold height
  positivity

/-- **The shifted denominators.** -/
theorem denAt_inv_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (k l : E4) :
    ‖(denAt (lower η (k + l)))⁻¹‖ ≤ 10 * (1 + ratio η l) / (η + ‖electronDen 1 k‖) := by
  have a := height_le (k + l) h0.le h1
  have b := den_le_height h0 h1 k l
  have c := height_pos h0 (k + l)
  have d := ratio_nonneg η l
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity), one_mul]
  nlinarith

/-! ### The shift in four dimensions -/

/-- The momentum with the complex energy `z` and the spatial part `q`. -/
noncomputable def energy (z : ℂ) (q : Fin 3 → ℝ) : Fin 4 → ℂ := Fin.cons z fun j => (q j : ℂ)

theorem lower_cons (η x : ℝ) (q : Fin 3 → ℝ) :
    lower η (Fin.cons x q : Fin 4 → ℝ) = energy (x - η * I) q := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [lower, energy]

theorem castE_cons (x : ℝ) (q : Fin 3 → ℝ) :
    castE (Fin.cons x q : Fin 4 → ℝ) = energy x q := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [castE, energy]

theorem lower_zero (l : E4) : lower 0 l = castE l := by
  funext μ; simp [lower, castE]

private theorem integral_cons {f : E4 → ℂ} (hf : Integrable f) :
    (∀ᵐ q : Fin 3 → ℝ, Integrable fun x : ℝ => f (Fin.cons x q)) ∧
      ∫ l, f l = ∫ q : Fin 3 → ℝ, ∫ x : ℝ, f (Fin.cons x q) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h (l : E4) : f l = f (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) l).1
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) l).2) := by
    congr 1
    funext μ
    refine Fin.cases rfl (fun j => rfl) μ
  have hi : Integrable fun p : ℝ × (Fin 3 → ℝ) => f (Fin.cons p.1 p.2) := by
    rw [← e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact hf.congr (.of_forall h)
  refine ⟨hi.prod_left_ae, ?_⟩
  rw [← integral_prod_symm _ hi]
  exact (integral_congr_ae (.of_forall h)).trans
    (e.integral_comp (MeasurableEquiv.measurableEmbedding _)
      fun p : ℝ × (Fin 3 → ℝ) => f (Fin.cons p.1 p.2))

/-- **The shift of the energy** in an integral over a momentum. -/
theorem integral_lower_energy {Φ : (Fin 4 → ℂ) → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h0 : Integrable fun l : E4 => Φ (castE l)) (h1 : Integrable fun l : E4 => Φ (lower η l))
    (h : ∀ᵐ q : Fin 3 → ℝ, DifferentiableOn ℂ (fun z => Φ (energy z q)) {z | -η ≤ z.im ∧ z.im ≤ 0} ∧
      ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
        ∀ x y : ℝ, 0 ≤ y → y ≤ η → ‖Φ (energy (x - y * I) q)‖ ≤ g |x|) :
    ∫ l : E4, Φ (lower η l) = ∫ l : E4, Φ (castE l) := by
  obtain ⟨i0, e0⟩ := integral_cons h0
  obtain ⟨i1, e1⟩ := integral_cons h1
  rw [e0, e1]
  refine integral_congr_ae ?_
  filter_upwards [i0, i1, h] with q j0 j1 hq
  obtain ⟨hd, g, hg, hv⟩ := hq
  simp only [castE_cons, lower_cons] at j0 j1 ⊢
  exact integral_lower (f := fun z => Φ (energy z q)) hη hd j0 j1 hg hv

/-- Almost every spatial momentum avoids a given one. -/
theorem ae_spatial_ne (k : E4) : ∀ᵐ q : Fin 3 → ℝ, 0 < ∑ j, (k (Fin.succ j) + q j) ^ 2 := by
  have : ∀ᵐ q : Fin 3 → ℝ, q ≠ fun j => -k (Fin.succ j) := by
    simp [ae_iff, measure_singleton]
  filter_upwards [this] with q hq
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _,
    sq_pos_of_ne_zero fun h => hj (by linarith)⟩

/-- In the strip the denominators stay away from zero at a fixed spatial momentum. -/
theorem denAt_strip (k : E4) (q : Fin 3 → ℝ) {x y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    ∑ j, (k (Fin.succ j) + q j) ^ 2 ≤ 2 * ‖denAt (castE k + energy (x - y * I) q)‖ := by
  have e : castE k + energy (x - y * I) q = lower y (k + (Fin.cons x q : Fin 4 → ℝ)) := by
    funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [castE, energy, lower]; ring
    · simp [castE, energy, lower]
  rw [e]
  refine le_trans ?_ (height_le _ h0 h1)
  have : sqE (k + (Fin.cons x q : Fin 4 → ℝ)) =
      (k 0 + x) ^ 2 + ∑ j, (k (Fin.succ j) + q j) ^ 2 := by
    simp [sqE, Fin.sum_univ_succ]
  unfold height
  rw [this]
  linarith [sq_nonneg (k 0 + x), abs_nonneg ((k + (Fin.cons x q : Fin 4 → ℝ)) 0)]

end QED.FourLoop.OpenPhoton

end
