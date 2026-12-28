/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTwice
import QED.FourLoop.SetFour.InnerSlit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Group IV(d): the light-by-light tensor with two factors of photon momenta

`box_two_factors`: at real momenta the tensor is the contraction of the momenta of the photons `0`
and `3` with the loop momentum integral of two derivatives of the six orders. The photon `2` takes
over the change of the momenta. The integral converges absolutely, so the difference of two loop
masses does not occur. `two_factors` is the case of the loop mass `1`.

The proof uses the double difference of the tensor in the two momenta. It is the integral of the
double difference of the six orders, since the part with a large second mass tends to zero. The
Ward identities of the photons `0` and `3` give two factors of the step size.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### The double difference -/

/-- The double difference of a function of two variables. -/
def double {E : Type*} [AddCommGroup E] (F : ℝ → ℝ → E) (s t : ℝ) : E :=
  F s t - F 0 t - (F s 0 - F 0 0)

/-- The mean value inequality at zero. -/
theorem step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {C : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, |x| ≤ 1 → ‖f' x‖ ≤ C) {s : ℝ} (hs : |s| ≤ 1) :
    ‖f s - f 0‖ ≤ C * |s| := by
  have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => h x (abs_le.2 hx))
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) (abs_le.1 hs)
  simpa using this

section Limits

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g gt gst : ℝ → ℝ → X → ℂ} {H : X → ℝ}

/-- The two derivatives of an integral of double differences. -/
theorem double_limits (hH : Integrable H μ)
    (dt : ∀ s t x, HasDerivAt (fun t => g s t x) (gt s t x) t)
    (dst : ∀ s t x, HasDerivAt (fun s => gt s t x) (gst s t x) s)
    (hb : ∀ s t x, |s| ≤ 1 → |t| ≤ 1 → ‖gst s t x‖ ≤ H x)
    (hm : ∀ s t, AEStronglyMeasurable (g s t) μ) : Integrable (gst 0 0) μ ∧
      (∀ s, |s| ≤ 1 → Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ∫ x, double (fun s t => g s t x) s t ∂μ)
        (𝓝[≠] 0) (𝓝 (∫ x, (gt s 0 x - gt 0 0 x) ∂μ))) ∧
      Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * ∫ x, (gt s 0 x - gt 0 0 x) ∂μ) (𝓝[≠] 0)
        (𝓝 (∫ x, gst 0 0 x ∂μ)) := by
  have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 ∧ t ≠ 0 := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds ?_) eventually_mem_nhdsWithin
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa using ht
  have one (s t : ℝ) (x : X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
      ‖gt s t x - gt 0 t x‖ ≤ H x * |s| :=
    step_le (fun s => dst s t x) (fun s hs => hb s t x hs ht) hs
  have two (s t : ℝ) (x : X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
      ‖double (fun s t => g s t x) s t‖ ≤ H x * |s| * |t| :=
    step_le (f := fun t => g s t x - g 0 t x) (fun t => (dt s t x).sub (dt 0 t x))
      (fun t ht => one s t x hs ht) ht
  have hdm (s t : ℝ) : AEStronglyMeasurable (fun x => double (fun s t => g s t x) s t) μ :=
    ((hm s t).sub (hm 0 t)).sub ((hm s 0).sub (hm 0 0))
  have H0 (x : X) : 0 ≤ H x := (norm_nonneg _).trans (hb 0 0 x (by simp) (by simp))
  have slope_eq {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) :
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (f t - f 0)) (𝓝[≠] 0) (𝓝 f') := by
    refine h.tendsto_slope.congr fun t => ?_
    rw [slope_def_module, sub_zero, ← Complex.coe_smul, smul_eq_mul, ofReal_inv]
  have lim1 (s : ℝ) (x : X) : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ *
      double (fun s t => g s t x) s t) (𝓝[≠] 0) (𝓝 (gt s 0 x - gt 0 0 x)) :=
    slope_eq (f := fun t => g s t x - g 0 t x) ((dt s 0 x).sub (dt 0 0 x))
  have lim2 (x : X) : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * (gt s 0 x - gt 0 0 x)) (𝓝[≠] 0)
      (𝓝 (gst 0 0 x)) := slope_eq (f := fun s => gt s 0 x) (dst 0 0 x)
  have m1 (s : ℝ) : AEStronglyMeasurable (fun x => gt s 0 x - gt 0 0 x) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (fun t => (hdm s t).const_mul ((t : ℂ)⁻¹)) (.of_forall fun x => lim1 s x)
  have m2 : AEStronglyMeasurable (gst 0 0) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (fun s => (m1 s).const_mul ((s : ℂ)⁻¹)) (.of_forall fun x => lim2 x)
  have cancel {t b c : ℝ} (ht : t ≠ 0) (hc : b ≤ c * |t|) : |t|⁻¹ * b ≤ c := by
    rw [inv_mul_le_iff₀ (abs_pos.2 ht)]
    linarith
  refine ⟨hH.mono' m2 (.of_forall fun x => hb 0 0 x (by simp) (by simp)), fun s hs => ?_, ?_⟩
  · simp only [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => H x * |s|)
      (.of_forall fun t => (hdm s t).const_mul _) (near.mono fun t ht => .of_forall fun x => ?_)
      (hH.mul_const _) (.of_forall fun x => lim1 s x)
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
    exact cancel ht.2 (two s t x hs ht.1)
  · simp only [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence H
      (.of_forall fun s => (m1 s).const_mul _) (near.mono fun s hs => .of_forall fun x => ?_)
      hH (.of_forall fun x => lim2 x)
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
    exact cancel hs.2 (one s 0 x hs.1 (by simp))

/-- The difference of two double differences. -/
theorem double_diff {g g' : ℝ → ℝ → X → ℂ} {β β' : ℝ → ℝ → ℂ} (s t : ℝ)
    (h : ∀ s t, Integrable (fun x => g s t x - g' s t x) μ ∧
      ∫ x, (g s t x - g' s t x) ∂μ = β s t - β' s t) :
    ∫ x, (double (fun s t => g s t x) s t - double (fun s t => g' s t x) s t) ∂μ =
      double β s t - double β' s t := by
  have e : (fun x => double (fun s t => g s t x) s t - double (fun s t => g' s t x) s t) =
      fun x => (g s t x - g' s t x) - (g 0 t x - g' 0 t x) -
        ((g s 0 x - g' s 0 x) - (g 0 0 x - g' 0 0 x)) := by
    funext x
    simp only [double]
    ring
  have e1 (t : ℝ) : ∫ x, ((g s t x - g' s t x) - (g 0 t x - g' 0 t x)) ∂μ =
      (β s t - β' s t) - (β 0 t - β' 0 t) := by
    rw [integral_sub (h s t).1 (h 0 t).1, (h s t).2, (h 0 t).2]
  rw [e]
  refine (integral_sub ((h s t).1.sub (h 0 t).1) ((h s 0).1.sub (h 0 0).1)).trans
    ((congrArg₂ (· - ·) (e1 t) (e1 0)).trans ?_)
  simp only [double]
  ring

/-- Two limits of a sum with the factors `s` and `t`. -/
theorem two_limits {B : ℝ → ℝ → ℂ} {c J : Fin 4 → Fin 4 → ℂ}
    {D : Fin 4 → Fin 4 → ℝ → ℝ → ℂ} {Ψ : Fin 4 → Fin 4 → ℝ → ℂ}
    (l1 : ∀ a b s, |s| ≤ 1 → Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * D a b s t) (𝓝[≠] 0) (𝓝 (Ψ a b s)))
    (l2 : ∀ a b, Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * Ψ a b s) (𝓝[≠] 0) (𝓝 (J a b)))
    (w : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 → ∑ a, ∑ b, c a b * D a b s t = s * t * B s t)
    (hB : ∀ s, Continuous (B s)) (hB' : Continuous fun s => B s 0) :
    B 0 0 = ∑ a, ∑ b, c a b * J a b := by
  have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 ∧ (t : ℂ) ≠ 0 := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds ?_)
      (eventually_mem_nhdsWithin.mono fun t ht => ofReal_ne_zero.2 ht)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa using ht
  have pull (x : ℂ) (f : Fin 4 → Fin 4 → ℂ) :
      ∑ a, ∑ b, c a b * (x * f a b) = x * ∑ a, ∑ b, c a b * f a b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hΨ (s : ℝ) (hs : |s| ≤ 1) : ∑ a, ∑ b, c a b * Ψ a b s = s * B s 0 := by
    have t1 := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ
      fun b _ => (l1 a b s hs).const_mul (c a b)
    have t2 : Tendsto (fun t : ℝ => (s : ℂ) * B s t) (𝓝[≠] 0) (𝓝 (s * B s 0)) :=
      ((continuous_const.mul (hB s)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' (near.mono fun t ht => ?_))
    have h0 := ht.2
    beta_reduce
    rw [pull, w s t hs ht.1]
    field_simp
  have t1 := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ
    fun b _ => (l2 a b).const_mul (c a b)
  have t2 : Tendsto (fun s : ℝ => B s 0) (𝓝[≠] 0) (𝓝 (B 0 0)) :=
    (hB'.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique t2 (t1.congr' (near.mono fun s hs => ?_))
  have h0 := hs.2
  beta_reduce
  rw [pull, hΨ s hs.1]
  field_simp

end Limits

/-! ### The six orders -/

theorem continuous_ordersR (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) {M : ℝ} (hM : 0 < M) :
    Continuous (ordersR V κ M) := by
  have h (w : Fin 4 → ℝ) : Continuous fun q => lineR M q w :=
    (continuous_lineR hM).comp (f := fun q => (q, w)) (by fun_prop)
  unfold ordersR
  refine continuous_finsetSum _ fun σ _ => ?_
  have e : (ringMom (order σ) fun i => castE (κ i)) = fun j => castE (momR (order σ) κ j) := by
    funext j
    rw [castE_momR]
  simp only [e, funext (ringProp_real _ M _), ringWord]
  have h0 := h (momR (order σ) κ 0)
  have h1 := h (momR (order σ) κ 1)
  have h2 := h (momR (order σ) κ 2)
  have h3 := h (momR (order σ) κ 3)
  fun_prop

theorem far_le {m : ℝ} (hm : 0 < m) (p : Far m) :
    far p ^ 6 ≤ (1 + m⁻¹) ^ 6 * ((1 + ‖p.1.1‖) ^ 6)⁻¹ := by
  have h1 := p.2
  have h2 := norm_nonneg p.1.1
  rw [← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (far_pos hm p).le ?_ 6
  rw [far, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by linarith : 0 < p.1.2 + ‖p.1.1‖)]
  have h3 : 1 ≤ m⁻¹ * p.1.2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ hm, one_mul]
    exact h1
  have h4 : 0 ≤ m⁻¹ := by positivity
  nlinarith [mul_nonneg h4 h2, hm.trans_le h1]

/-- The tensor at the photon momenta `κ / M`. -/
noncomputable def boxMass (ν : Fin 4 → Fin 4) (M : ℝ) (κ : Fin 4 → Fin 4 → ℝ) : ℂ :=
  box (((M⁻¹ : ℝ) : ℂ) • fun i => castE (κ i)) ν

theorem tendsto_boxMass (ν : Fin 4 → Fin 4) {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) :
    Tendsto (fun M => boxMass ν M κ) atTop (𝓝 0) := by
  have hc : Continuous fun t : ℝ => box ((t : ℂ) • fun i => castE (κ i)) ν :=
    box_continuous (κ := fun t : ℝ => (t : ℂ) • fun i => castE (κ i)) (by fun_prop)
      (fun t => real_good h t) ν
  have h0 := (hc.tendsto 0).comp tendsto_inv_atTop_zero
  rw [ofReal_zero, zero_smul, box_zero] at h0
  exact h0

theorem continuous_boxMass (ν : Fin 4 → Fin 4) (M : ℝ) {γ : ℝ → Fin 4 → Fin 4 → ℝ}
    (hγ : Continuous γ) (h : ∀ t, ∑ j, γ t j = 0) : Continuous fun t => boxMass ν M (γ t) := by
  unfold boxMass
  refine box_continuous ?_ (fun t => real_good (h t) _) ν
  have h1 (i μ : Fin 4) : Continuous fun t => γ t i μ :=
    (continuous_apply μ).comp ((continuous_apply i).comp hγ)
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  simp only [Pi.smul_apply, castE, smul_eq_mul]
  exact continuous_const.mul (continuous_ofReal.comp (h1 i μ))

theorem sum_line {κ v v' : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (hv : ∑ j, v j = 0)
    (hv' : ∑ j, v' j = 0) (s t : ℝ) : ∑ j, (κ + s • v + t • v') j = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, h, hv, hv',
    smul_zero, add_zero]

/-- The bound of the double difference of the six orders. -/
private theorem double_orders (V : Fin 4 → Spin) (κ v v' : Fin 4 → Fin 4 → ℝ) {M : ℝ}
    (hM : 0 < M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |s| ≤ 1 → |t| ≤ 1 → ∀ p : Far M,
      ‖double (fun s t => ordersR V (κ + s • v + t • v') p.1.2 p.1.1) s t‖ ≤ C * far p ^ 6 := by
  obtain ⟨Fs, Ft, Fst, -, h2, h3, C, hC, h4⟩ := twice_orders hM V κ v v'
  refine ⟨C, hC, fun s t hs ht p => ?_⟩
  have h0 : 0 ≤ C * far p ^ 6 := mul_nonneg hC (pow_nonneg (far_pos hM p).le _)
  have a1 (t : ℝ) (ht : |t| ≤ 1) : ‖Ft s t p - Ft 0 t p‖ ≤ C * far p ^ 6 :=
    (step_le (fun s => h3 s t p) (fun s hs => (h4 s t p hs ht).2.2.2) hs).trans
      (mul_le_of_le_one_right h0 hs)
  exact (step_le (fun t => (h2 s t p).sub (h2 0 t p)) a1 ht).trans (mul_le_of_le_one_right h0 ht)

private theorem double_meas (V : Fin 4 → Spin) (κ v v' : Fin 4 → Fin 4 → ℝ) {M : ℝ}
    (hM : 0 < M) (s t : ℝ) : AEStronglyMeasurable fun q =>
      double (fun s t => ordersR V (κ + s • v + t • v') M q) s t := by
  have c (s t : ℝ) := continuous_ordersR V (κ + s • v + t • v') hM
  exact (((c s t).sub (c 0 t)).sub ((c s 0).sub (c 0 0))).aestronglyMeasurable

/-- **The double difference of the tensor** is the integral of the double difference of the six
orders. -/
theorem double_box {κ v v' : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (hv : ∑ j, v j = 0)
    (hv' : ∑ j, v' j = 0) (ν : Fin 4 → Fin 4) {M : ℝ} (hM : 0 < M) {s t : ℝ} (hs : |s| ≤ 1)
    (ht : |t| ≤ 1) :
    ∫ q, double (fun s t => ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q) s t =
      (Real.pi : ℂ) ^ 2 * double (fun s t => boxMass ν M (κ + s • v + t • v')) s t := by
  obtain ⟨C, hC, b1⟩ := double_orders (fun j => gammaE (ν j)) κ v v' hM
  have mD (N : ℝ) (hN : M ≤ N) := double_meas (fun j => gammaE (ν j)) κ v v' (hM.trans_le hN) s t
  have hsum := sum_line h hv hv'
  have diff (N : ℝ) (hN : M ≤ N) := double_diff
    (β := fun s t => (Real.pi : ℂ) ^ 2 * boxMass ν M (κ + s • v + t • v'))
    (β' := fun s t => (Real.pi : ℂ) ^ 2 * boxMass ν N (κ + s • v + t • v')) s t fun s t => by
      rw [← mul_sub]
      exact box_integral (hsum s t) ν hM (hM.trans_le hN)
  have b1' (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) := b1 s t hs ht ⟨(q, N), hN⟩
  have fl (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) := far_le hM ⟨(q, N), hN⟩
  have hfar (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) : far (⟨(q, N), hN⟩ : Far M) = (N + ‖q‖)⁻¹ := rfl
  simp only [hfar] at b1' fl
  set D : ℝ → (Fin 4 → ℝ) → ℂ := fun N q =>
    double (fun s t => ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') N q) s t with hD
  change ∀ N, M ≤ N → ∀ q, ‖D N q‖ ≤ _ at b1'
  change ∀ N, M ≤ N → AEStronglyMeasurable (D N) at mD
  change ∀ N, M ≤ N → ∫ q, (D M q - D N q) = _ at diff
  change ∫ q, D M q = _
  clear_value D
  set K := C * (1 + M⁻¹) ^ 6
  have b2 (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) : ‖D N q‖ ≤ K * ((1 + ‖q‖) ^ 6)⁻¹ := by
    refine (b1' N hN q).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fl N hN q) hC
  have iD (N : ℝ) (hN : M ≤ N) : Integrable (D N) :=
    (integrable_six K).mono' (mD N hN) (.of_forall (b2 N hN))
  -- the second mass tends to infinity
  have l1 : Tendsto (fun N => ∫ q, D N q) atTop (𝓝 0) := by
    have h5 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := D) (f := fun _ => 0) (fun q => K * ((1 + ‖q‖) ^ 6)⁻¹)
      ((eventually_ge_atTop M).mono fun N hN => mD N hN)
      ((eventually_ge_atTop M).mono fun N hN => .of_forall (b2 N hN)) (integrable_six K)
      (.of_forall fun q => ?_)
    · simpa using h5
    · have h6 : Tendsto (fun N : ℝ => C * (N + ‖q‖)⁻¹ ^ 6) atTop (𝓝 (C * 0 ^ 6)) :=
        ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).pow
          6).const_mul C
      rw [zero_pow (by norm_num), mul_zero] at h6
      exact squeeze_zero_norm' ((eventually_ge_atTop M).mono fun N hN => b1' N hN q) h6
  have b (s t : ℝ) := (tendsto_boxMass ν (hsum s t)).const_mul ((Real.pi : ℂ) ^ 2)
  have l2 := ((b s t).sub (b 0 t)).sub ((b s 0).sub (b 0 0))
  simp only [mul_zero, sub_zero] at l2
  have l3 : Tendsto (fun N => (∫ q, D M q) - ∫ q, D N q) atTop (𝓝 ((∫ q, D M q) - 0)) :=
    tendsto_const_nhds.sub l1
  have l4 := l3.congr' ((eventually_ge_atTop M).mono fun N hN =>
    (integral_sub (iD M le_rfl) (iD N hN)).symm.trans (diff N hN))
  have l5 := tendsto_nhds_unique l4 (tendsto_const_nhds.sub l2)
  rw [sub_zero, sub_zero] at l5
  rw [l5]
  simp only [double]
  ring

/-- The two limits of the double difference, for the six orders. -/
private theorem orders_limits {κ v v' : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0)
    (hv : ∑ j, v j = 0) (hv' : ∑ j, v' j = 0) (ν : Fin 4 → Fin 4) {M : ℝ} (hM : 0 < M) :
    Integrable (fun q => deriv (fun s : ℝ => deriv (fun t : ℝ =>
      ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q) 0) 0) ∧
    ∃ Ψ : ℝ → ℂ, (∀ s, |s| ≤ 1 → Tendsto (fun t : ℝ => (t : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ 2 * double (fun s t => boxMass ν M (κ + s • v + t • v')) s t))
          (𝓝[≠] 0) (𝓝 (Ψ s))) ∧
      Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * Ψ s) (𝓝[≠] 0)
        (𝓝 (∫ q, deriv (fun s : ℝ => deriv (fun t : ℝ =>
          ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q) 0) 0)) := by
  obtain ⟨Fs, Ft, Fst, -, h2, h3, C, hC, h4⟩ := twice_orders hM (fun j => gammaE (ν j)) κ v v'
  let P (q : Fin 4 → ℝ) : Far M := ⟨(q, M), le_rfl⟩
  have hd (q : Fin 4 → ℝ) : deriv (fun s : ℝ => deriv (fun t : ℝ =>
      ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q) 0) 0 = Fst 0 0 (P q) := by
    have e : (fun s : ℝ => deriv (fun t : ℝ =>
        ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q) 0) = fun s => Ft s 0 (P q) :=
      funext fun s => (h2 s 0 (P q)).deriv
    rw [e, (h3 0 0 (P q)).deriv]
  obtain ⟨i, l1, l2⟩ := double_limits (μ := volume)
    (g := fun s t q => ordersR (fun j => gammaE (ν j)) (κ + s • v + t • v') M q)
    (gt := fun s t q => Ft s t (P q)) (gst := fun s t q => Fst s t (P q))
    (integrable_six (C * (1 + M⁻¹) ^ 6)) (fun s t q => h2 s t (P q)) (fun s t q => h3 s t (P q))
    (fun s t q hs ht => (h4 s t (P q) hs ht).2.2.2.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (far_le hM (P q)) hC))
    fun s t => (continuous_ordersR _ _ hM).aestronglyMeasurable
  simp only [hd]
  refine ⟨i, fun s => ∫ q, (Ft s 0 (P q) - Ft 0 0 (P q)), fun s hs => ?_, l2⟩
  refine (l1 s hs).congr' ?_
  have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa using ht
  filter_upwards [near] with t ht
  exact congrArg _ (double_box h hv hv' ν hM hs ht)

/-! ### The Ward identities of two photons -/

/-- The slash of the momentum of one photon at a shifted momentum. -/
private theorem ward_pair {B : Fin 4 → Fin 4 → ℂ} {x y : Fin 4 → ℂ} {m n : Fin 4} {s t : ℂ}
    (h0 : ∀ b, ∑ a, (x a + s * if a = m then 1 else 0) * B a b = 0)
    (h3 : ∀ a, ∑ b, (y b + t * if b = n then 1 else 0) * B a b = 0) :
    ∑ a, ∑ b, x a * y b * B a b = s * t * B m n := by
  have e0 (b : Fin 4) : ∑ a, x a * B a b = -(s * B m b) := by
    have := h0 b
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact eq_neg_of_add_eq_zero_left this
  have e3 (a : Fin 4) : ∑ b, y b * B a b = -(t * B a n) := by
    have := h3 a
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact eq_neg_of_add_eq_zero_left this
  calc _ = ∑ a, x a * ∑ b, y b * B a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = -(t * ∑ a, x a * B a n) := by
        simp only [e3, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [e0]; ring

/-- The unit change of the momentum of the photon `j` along the axis of its index. The photon `2`
takes the opposite change. -/
def unitShift (ν : Fin 4 → Fin 4) (j : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  Pi.single j (Pi.single (ν j) 1) - Pi.single 2 (Pi.single (ν j) 1)

theorem sum_unitShift (ν : Fin 4 → Fin 4) (j : Fin 4) : ∑ i, unitShift ν j i = 0 := by
  simp only [unitShift, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true, sub_self]

/-- The index of the tensor with new values at the photons `0` and `3`. -/
def reindex (ν : Fin 4 → Fin 4) (a b : Fin 4) : Fin 4 → Fin 4 :=
  Function.update (Function.update ν 0 a) 3 b

private theorem reindex_self (ν : Fin 4 → Fin 4) : reindex ν (ν 0) (ν 3) = ν := by
  simp [reindex]

/-- Two contractions with the photon momenta at a shifted point. -/
theorem box_ward_two {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) {M : ℝ}
    (hM : 0 < M) (s t : ℝ) :
    ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b *
        boxMass (reindex ν a b) M (κ + s • unitShift ν 0 + t • unitShift ν 3) =
      s * t * boxMass ν M (κ + s • unitShift ν 0 + t • unitShift ν 3) := by
  set κ' := κ + s • unitShift ν 0 + t • unitShift ν 3 with hκ
  have hs : ∑ j, κ' j = 0 := sum_line h (sum_unitShift ν 0) (sum_unitShift ν 3) s t
  have hM' : ((M⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (inv_pos.2 hM).ne'
  have hsm : ∑ j, (M⁻¹ • κ') j = 0 := by
    simp only [Pi.smul_apply, ← Finset.smul_sum, hs, smul_zero]
  have ward (ν' : Fin 4 → Fin 4) (j : Fin 4) :
      ∑ μ, (κ' j μ : ℂ) * boxMass (Function.update ν' j μ) M κ' = 0 := by
    have := box_transverse_real hsm ν' j
    rw [← smul_castE] at this
    simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left hM'
  have k0 (a : Fin 4) : (κ' 0 a : ℂ) = κ 0 a + s * if a = ν 0 then 1 else 0 := by
    simp only [hκ, unitShift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have k3 (b : Fin 4) : (κ' 3 b : ℂ) = κ 3 b + t * if b = ν 3 then 1 else 0 := by
    simp only [hκ, unitShift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have h0 (b : Fin 4) : ∑ a, ((κ 0 a : ℂ) + s * if a = ν 0 then 1 else 0) *
      boxMass (reindex ν a b) M κ' = 0 := by
    have := ward (Function.update ν 3 b) 0
    simp only [k0] at this
    simpa only [reindex, Function.update_comm (show (0 : Fin 4) ≠ 3 by decide)] using this
  have h3 (a : Fin 4) : ∑ b, ((κ 3 b : ℂ) + t * if b = ν 3 then 1 else 0) *
      boxMass (reindex ν a b) M κ' = 0 := by
    have := ward (Function.update ν 0 a) 3
    simp only [k3] at this
    exact this
  have := ward_pair (B := fun a b => boxMass (reindex ν a b) M κ') h0 h3
  rwa [reindex_self] at this

/-- The double difference of the two contractions. -/
theorem double_ward {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) {M : ℝ}
    (hM : 0 < M) (s t : ℝ) :
    ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * ((Real.pi : ℂ) ^ 2 * double (fun s t =>
        boxMass (reindex ν a b) M (κ + s • unitShift ν 0 + t • unitShift ν 3)) s t) =
      s * t * ((Real.pi : ℂ) ^ 2 * boxMass ν M (κ + s • unitShift ν 0 + t • unitShift ν 3)) := by
  have e := box_ward_two h ν hM
  have e1 := e s t
  have e2 := e 0 t
  have e3 := e s 0
  have e4 := e 0 0
  simp only [ofReal_zero, zero_mul, mul_zero] at e2 e3 e4
  have pull (β : Fin 4 → Fin 4 → ℝ → ℝ → ℂ) : ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b *
      ((Real.pi : ℂ) ^ 2 * double (β a b) s t) = (Real.pi : ℂ) ^ 2 *
        (∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * β a b s t - ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * β a b 0 t -
          (∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * β a b s 0 -
            ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * β a b 0 0)) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, double]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [pull fun a b s t => boxMass (reindex ν a b) M (κ + s • unitShift ν 0 + t • unitShift ν 3),
    e1, e2, e3, e4]
  ring

/-! ### The tensor with two factors -/

/-- **The light-by-light tensor with two factors of photon momenta**, for the loop mass `M`. -/
theorem box_two_factors {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) {M : ℝ}
    (hM : 0 < M) :
    (∀ a b, Integrable fun q => deriv (fun s : ℝ => deriv (fun t : ℝ =>
      ordersR (fun j => gammaE (reindex ν a b j))
        (κ + s • unitShift ν 0 + t • unitShift ν 3) M q) 0) 0) ∧
    (Real.pi : ℂ) ^ 2 * boxMass ν M κ = ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b *
      ∫ q, deriv (fun s : ℝ => deriv (fun t : ℝ => ordersR (fun j => gammaE (reindex ν a b j))
        (κ + s • unitShift ν 0 + t • unitShift ν 3) M q) 0) 0 := by
  have key (a b : Fin 4) := orders_limits h (sum_unitShift ν 0) (sum_unitShift ν 3)
    (reindex ν a b) hM
  choose i Ψ l1 l2 using key
  refine ⟨i, ?_⟩
  have hsum := sum_line h (sum_unitShift ν 0) (sum_unitShift ν 3)
  have e := two_limits (B := fun s t => (Real.pi : ℂ) ^ 2 *
    boxMass ν M (κ + s • unitShift ν 0 + t • unitShift ν 3))
    (c := fun a b => (κ 0 a : ℂ) * κ 3 b) l1 l2 (fun s t _ _ => ?_)
    (fun s => continuous_const.mul (continuous_boxMass ν M (by fun_prop) fun t => hsum s t))
    (continuous_const.mul (continuous_boxMass ν M (by fun_prop) fun s => hsum s 0))
  · simpa using e
  · exact double_ward h ν hM s t

/-- **The light-by-light tensor with two factors of photon momenta**, at real momenta. The integral
over the loop momentum converges absolutely. -/
theorem two_factors (κ : Fin 4 → Fin 4 → ℝ) (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) :
    let v (j : Fin 4) : Fin 4 → Fin 4 → ℝ := Pi.single j (Pi.single (ν j) 1) -
      Pi.single 2 (Pi.single (ν j) 1)
    (Real.pi : ℂ) ^ 2 * box (fun i => castE (κ i)) ν = ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b *
      ∫ q : Fin 4 → ℝ, deriv (fun s : ℝ => deriv (fun t : ℝ =>
        ordersR (fun j => gammaE (Function.update (Function.update ν 0 a) 3 b j))
          (κ + s • v 0 + t • v 3) 1 q) 0) 0 := by
  have := (box_two_factors h ν one_pos).2
  simp only [boxMass, inv_one, ofReal_one, one_smul] at this
  exact this

end QED.FourLoop.InnerLight

end
