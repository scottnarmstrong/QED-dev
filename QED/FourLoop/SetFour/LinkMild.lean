/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkShell

/-!
# The photon functions on the path of the rotation

`Mild.superpose`: an integral over simple poles in the square `s` of a photon momentum, with a
finite measure and bounded weights, is in the class `Mild`. The functions `transC`, `restC` and
`gainC` of the renormalized vacuum polarization are obtained in this way (`mild_transC`,
`mild_restC`, `mild_gainC`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace QED.FourLoop.Link

open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

variable {g : ℝ} {Φ Ψ : ℝ → ℂ → ℂ}

theorem Mild.mul (h : Mild g Φ) (h' : Mild g Ψ) : Mild g fun ε s => Φ ε s * Ψ ε s := by
  refine ⟨fun ε => (h.meas ε).mul (h'.meas ε), fun ε h0 h1 s hs =>
    (h.diff ε h0 h1 s hs).mul (h'.diff ε h0 h1 s hs), fun ε h0 h1 => ?_, ?_, h.cont.mul h'.cont⟩
  · obtain ⟨K, hK⟩ := h.bdd ε h0 h1
    obtain ⟨L, hL⟩ := h'.bdd ε h0 h1
    exact ⟨K * L, fun s hs => (norm_mul_le _ _).trans (mul_le_mul (hK s hs) (hL s hs)
      (norm_nonneg _) ((norm_nonneg _).trans (hK s hs)))⟩
  · obtain ⟨K, hK⟩ := h.flat
    obtain ⟨L, hL⟩ := h'.flat
    exact ⟨K * L, fun ε h0 h1 s hs => (norm_mul_le _ _).trans (mul_le_mul (hK ε h0 h1 s hs)
      (hL ε h0 h1 s hs) (norm_nonneg _) ((norm_nonneg _).trans (hK ε h0 h1 s hs)))⟩

theorem Mild.add (h : Mild g Φ) (h' : Mild g Ψ) : Mild g fun ε s => Φ ε s + Ψ ε s := by
  refine ⟨fun ε => (h.meas ε).add (h'.meas ε), fun ε h0 h1 s hs =>
    (h.diff ε h0 h1 s hs).add (h'.diff ε h0 h1 s hs), fun ε h0 h1 => ?_, ?_, h.cont.add h'.cont⟩
  · obtain ⟨K, hK⟩ := h.bdd ε h0 h1
    obtain ⟨L, hL⟩ := h'.bdd ε h0 h1
    exact ⟨K + L, fun s hs => (norm_add_le _ _).trans (add_le_add (hK s hs) (hL s hs))⟩
  · obtain ⟨K, hK⟩ := h.flat
    obtain ⟨L, hL⟩ := h'.flat
    exact ⟨K + L, fun ε h0 h1 s hs =>
      (norm_add_le _ _).trans (add_le_add (hK ε h0 h1 s hs) (hL ε h0 h1 s hs))⟩

/-- A continuous function of the prescription. -/
theorem Mild.of_eps {f : ℝ → ℂ} (hf : Continuous f) : Mild g fun ε _ => f ε := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨fun _ => measurable_const, fun _ _ _ _ _ => differentiableAt_const _,
    fun ε h0 h1 => ⟨K, fun _ _ => hK ε ⟨h0.le, h1⟩⟩, ⟨K, fun ε h0 h1 _ _ => hK ε ⟨h0, h1⟩⟩,
    (hf.comp continuous_fst).continuousOn⟩

theorem Mild.const (z : ℂ) : Mild g fun _ _ => z := Mild.of_eps continuous_const

theorem Mild.sub (h : Mild g Φ) (h' : Mild g Ψ) : Mild g fun ε s => Φ ε s - Ψ ε s := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h.add ((Mild.const (-1)).mul h')

section Superpose

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {w : Z → ℂ} {A r : Z → ℝ} {B k : ℝ}

/-- The denominator `A + r s - i ε`. -/
noncomputable def poleDen (A r : Z → ℝ) (ε : ℝ) (s : ℂ) (z : Z) : ℂ :=
  (A z : ℂ) + (r z : ℂ) * s - (ε : ℂ) * I

omit [MeasurableSpace Z] in
theorem poleDen_re (ε : ℝ) (s : ℂ) (z : Z) : (poleDen A r ε s z).re = A z + r z * s.re := by
  simp [poleDen]

omit [MeasurableSpace Z] in
theorem poleDen_im (ε : ℝ) (s : ℂ) (z : Z) : (poleDen A r ε s z).im = r z * s.im - ε := by
  simp [poleDen]

omit [MeasurableSpace Z] in
theorem poleDen_ge_re {z : Z} (h0 : 0 ≤ r z) (hk : k ≤ A z - g * r z) (ε : ℝ) {s : ℂ}
    (hs : -g ≤ s.re) : k ≤ ‖poleDen A r ε s z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [poleDen_re]
  nlinarith [mul_le_mul_of_nonneg_left hs h0]

omit [MeasurableSpace Z] in
theorem poleDen_ge {z : Z} (h0 : 0 ≤ r z) (hk : k ≤ A z - g * r z) (ε : ℝ) {s : ℂ}
    (hs : s.im ≤ 0 ∨ -g ≤ s.re) : min ε k ≤ ‖poleDen A r ε s z‖ := by
  rcases hs with hs | hs
  · refine (min_le_left _ _).trans (le_trans ?_ (Complex.abs_im_le_norm _))
    rw [poleDen_im]
    refine le_trans ?_ (neg_le_abs _)
    linarith [mul_nonneg h0 (neg_nonneg.2 hs)]
  · exact (min_le_right _ _).trans (poleDen_ge_re h0 hk ε hs)

/-- **A superposition of simple poles** in the square of the photon momentum. -/
theorem Mild.superpose [IsFiniteMeasure ν] (hk : 0 < k) (hw : Measurable w) (hA : Measurable A)
    (hr : Measurable r) (h : ∀ᵐ z ∂ν, ‖w z‖ ≤ B ∧ 0 ≤ r z ∧ r z ≤ 1 ∧ k ≤ A z - g * r z) :
    Mild g fun ε s => ∫ z, w z * (poleDen A r ε s z)⁻¹ ∂ν := by
  have hm (ε : ℝ) (s : ℂ) : Measurable fun z => w z * (poleDen A r ε s z)⁻¹ := by
    unfold poleDen
    fun_prop
  have bound {c : ℝ} (hc : 0 < c) {ε : ℝ} {s : ℂ}
      (hd : ∀ z, 0 ≤ r z → k ≤ A z - g * r z → c ≤ ‖poleDen A r ε s z‖) :
      ∀ᵐ z ∂ν, ‖w z * (poleDen A r ε s z)⁻¹‖ ≤ |B| * c⁻¹ := by
    filter_upwards [h] with z hz
    rw [norm_mul, norm_inv]
    exact mul_le_mul (hz.1.trans (le_abs_self B)) (inv_anti₀ hc (hd z hz.2.1 hz.2.2.2))
      (by positivity) (abs_nonneg B)
  have total {c : ℝ} (hc : 0 < c) {ε : ℝ} {s : ℂ}
      (hd : ∀ z, 0 ≤ r z → k ≤ A z - g * r z → c ≤ ‖poleDen A r ε s z‖) :
      ‖∫ z, w z * (poleDen A r ε s z)⁻¹ ∂ν‖ ≤ |B| * c⁻¹ * ν.real univ :=
    norm_integral_le_of_norm_le_const (bound hc hd)
  refine ⟨fun ε => ?_, fun ε h0 h1 s hs => ?_, fun ε h0 h1 => ?_, ?_, ?_⟩
  · refine (MeasureTheory.StronglyMeasurable.integral_prod_right
      (f := fun s z => w z * (poleDen A r ε s z)⁻¹) (Measurable.stronglyMeasurable ?_)).measurable
    unfold poleDen
    fun_prop
  · -- the derivative
    set c := min ε k with hcdef
    have hc : 0 < c := lt_min h0 hk
    have near {s' : ℂ} (hs' : s' ∈ Metric.ball s (c / 2)) (z : Z) (hz : 0 ≤ r z) (hz1 : r z ≤ 1)
        (hkz : k ≤ A z - g * r z) : c / 2 ≤ ‖poleDen A r ε s' z‖ := by
      have h2 := poleDen_ge hz hkz ε hs
      have e : poleDen A r ε s z = poleDen A r ε s' z - (r z : ℂ) * (s' - s) := by
        unfold poleDen; ring
      have h3 : ‖(r z : ℂ) * (s' - s)‖ ≤ c / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz]
        have := (mem_ball_iff_norm.1 hs').le
        exact (mul_le_mul hz1 this (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h4 := norm_sub_le (poleDen A r ε s' z) ((r z : ℂ) * (s' - s))
      rw [← e] at h4
      linarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℂ)
      (F := fun s z => w z * (poleDen A r ε s z)⁻¹)
      (F' := fun s z => w z * (-(r z : ℂ) / poleDen A r ε s z ^ 2))
      (bound := fun _ => |B| * ((c / 2) ^ 2)⁻¹) (s := Metric.ball s (c / 2))
      (Metric.ball_mem_nhds s (half_pos hc))
      (Eventually.of_forall fun s' => (hm ε s').aestronglyMeasurable) ?_ ?_ ?_
      (integrable_const _) ?_).2.differentiableAt
    · exact Integrable.mono' (integrable_const (|B| * c⁻¹)) (hm ε s).aestronglyMeasurable
        (bound hc fun z hz hkz => poleDen_ge hz hkz ε hs)
    · refine Measurable.aestronglyMeasurable ?_
      unfold poleDen
      fun_prop
    · filter_upwards [h] with z hz s' hs'
      have h2 := near hs' z hz.2.1 hz.2.2.1 hz.2.2.2
      rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz.2.1, norm_pow]
      refine mul_le_mul (hz.1.trans (le_abs_self B)) ?_
        (div_nonneg hz.2.1 (by positivity)) (abs_nonneg B)
      rw [div_eq_mul_inv]
      refine (mul_le_mul hz.2.2.1 (inv_anti₀ (pow_pos (half_pos hc) 2)
        (pow_le_pow_left₀ (half_pos hc).le h2 2)) (by positivity) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [h] with z hz s' hs'
      have h2 := near hs' z hz.2.1 hz.2.2.1 hz.2.2.2
      have h3 : poleDen A r ε s' z ≠ 0 := norm_pos_iff.1 ((half_pos hc).trans_le h2)
      have h4 : HasDerivAt (fun s => poleDen A r ε s z) (r z : ℂ) s' := by
        have := (((hasDerivAt_id s').const_mul (r z : ℂ)).const_add (A z : ℂ)).sub_const
          ((ε : ℂ) * I)
        simpa [poleDen] using this
      exact (h4.inv h3).const_mul (w z)
  · exact ⟨_, fun s hs => total (lt_min h0 hk) fun z hz hkz => poleDen_ge hz hkz ε hs⟩
  · exact ⟨_, fun ε _ _ s hs => total hk fun z hz hkz => poleDen_ge_re hz hkz ε hs⟩
  · intro x hx
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |B| * k⁻¹)
      (Eventually.of_forall fun y => (hm y.1 y.2).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact bound hk fun z hz hkz => poleDen_ge_re hz hkz y.1 hy.2
    · filter_upwards [h] with z hz
      have h2 : poleDen A r x.1 x.2 z ≠ 0 :=
        norm_pos_iff.1 (hk.trans_le (poleDen_ge_re hz.2.1 hz.2.2.2 x.1 hx.2))
      refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ ?_ h2)
      unfold poleDen
      fun_prop

end Superpose

/-- A single pole. -/
theorem Mild.pole {M : ℝ} (h : g < M ^ 2) :
    Mild g fun ε s => (s + (M : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ := by
  have h1 := Mild.superpose (g := g) (ν := Measure.dirac ()) (w := fun _ => 1) (B := 1)
    (A := fun _ => M ^ 2) (r := fun _ => 1) (k := M ^ 2 - g) (sub_pos.2 h) measurable_const
    measurable_const measurable_const (Eventually.of_forall fun _ => by simp)
  convert h1 using 3 with ε s
  rw [integral_dirac]
  simp only [poleDen, one_mul, ofReal_one, ofReal_pow]
  congr 1
  ring

/-- The square of the momentum times a pole. -/
theorem Mild.ratio {M : ℝ} (h : g < M ^ 2) :
    Mild g fun ε s => s * (s + (M : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ := by
  have hp := Mild.pole h
  have h1 := (Mild.const (g := g) 1).sub ((Mild.of_eps (g := g)
    (f := fun ε => (M : ℂ) ^ 2 - (ε : ℂ) * I) (by fun_prop)).mul hp)
  have ne (ε : ℝ) (s : ℂ) (hs : 0 < ε ∧ s.im ≤ 0 ∨ -g ≤ s.re) :
      s + (M : ℂ) ^ 2 - (ε : ℂ) * I ≠ 0 := by
    intro h0
    rcases hs with ⟨hε, hs⟩ | hs
    · have := congrArg Complex.im h0
      simp [← ofReal_pow] at this
      linarith
    · have := congrArg Complex.re h0
      simp [← ofReal_pow] at this
      linarith
  have e (ε : ℝ) (s : ℂ) (hs : 0 < ε ∧ s.im ≤ 0 ∨ -g ≤ s.re) :
      s * (s + (M : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ =
        1 - ((M : ℂ) ^ 2 - (ε : ℂ) * I) * (s + (M : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ := by
    have := ne ε s hs
    field_simp
    ring
  refine ⟨fun ε => by fun_prop, fun ε h0 _ s hs => ?_, fun ε h0 h1' => ?_, ?_, ?_⟩
  · have := ne ε s (hs.imp (⟨h0, ·⟩) id)
    exact differentiableAt_id.mul (DifferentiableAt.inv (by fun_prop) this)
  · obtain ⟨K, hK⟩ := h1.bdd ε h0 h1'
    exact ⟨K, fun s hs => by rw [e ε s (hs.imp (⟨h0, ·⟩) id)]; exact hK s hs⟩
  · obtain ⟨K, hK⟩ := h1.flat
    exact ⟨K, fun ε h0 h1' s hs => by rw [e ε s (.inr hs)]; exact hK ε h0 h1' s hs⟩
  · exact h1.cont.congr fun x hx => e x.1 x.2 (.inr hx.2)

/-! ### The vacuum polarization -/

variable {X : Params} {D : Ct}

theorem quarter_photon (h : Physical X) : (X.mγ / 2) ^ 2 < X.mγ ^ 2 := by
  have := h.hγ
  nlinarith

theorem mild_hump (h : Physical X) {M : ℝ} (hM : X.m < M) {w : ℝ → ℝ} (hw : Continuous w) :
    Mild ((X.mγ / 2) ^ 2) (hump X M w) := by
  have hm := h.hm
  have hγ := h.hγ
  have ht := h.ht
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hw.mul continuous_const).continuousOn (s := Icc (0 : ℝ) 1) (f := fun x => w x *
      (M ^ 2 - X.m ^ 2)))
  have hd : 0 < M ^ 2 - X.m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hM hm.le two_ne_zero)
  have hk : 0 < X.m ^ 2 - (X.mγ / 2) ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero)
  have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  refine Mild.superpose (B := B) (A := fun z : ℝ × ℝ => X.m ^ 2 + z.2 * (M ^ 2 - X.m ^ 2))
    (r := fun z => z.1 * (1 - z.1)) (w := fun z => ((w z.1 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ)) hk
    ?_ (by fun_prop) (by fun_prop) ?_
  · exact (continuous_ofReal.comp ((hw.comp continuous_fst).mul continuous_const)).measurable
  · refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => ?_)
    have h1 := mul_nonneg hz.1.1 (sub_nonneg.2 hz.1.2)
    have h2 : z.1 * (1 - z.1) ≤ 1 := by nlinarith [sq_nonneg (z.1 - 1 / 2)]
    refine ⟨by rw [Complex.norm_real]; exact hB z.1 hz.1, h1, h2, ?_⟩
    have h3 := mul_nonneg hz.2.1 hd.le
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (X.mγ / 2))
    linarith

theorem mild_transC (h : Physical X) (D : Ct) : Mild ((X.mγ / 2) ^ 2) (transC X D) :=
  ((Mild.const _).mul (((Mild.const _).mul (mild_hump h h.h₁ (by fun_prop))).add
    ((Mild.const _).mul (mild_hump h h.h₂ (by fun_prop))))).sub (Mild.const _)

theorem mild_restC (h : Physical X) : Mild ((X.mγ / 2) ^ 2) (restC X) :=
  (Mild.const _).mul (((Mild.const _).mul (mild_hump h h.h₁ (by fun_prop))).add
    ((Mild.const _).mul (mild_hump h h.h₂ (by fun_prop))))

theorem mild_photC (h : Physical X) : Mild ((X.mγ / 2) ^ 2) (photC X) :=
  (Mild.pole (quarter_photon h)).sub (Mild.pole ((quarter_photon h).trans
    (pow_lt_pow_left₀ h.hL h.hγ.le two_ne_zero)))

/-- **The factor of the metric part of the renormalized photon** is bounded and holomorphic on the
path. -/
theorem mild_gainC (h : Physical X) (D : Ct) : Mild ((X.mγ / 2) ^ 2) (gainC X D) := by
  have hL := (quarter_photon h).trans (pow_lt_pow_left₀ h.hL h.hγ.le two_ne_zero)
  have h1 := (((Mild.ratio (quarter_photon h)).sub (Mild.ratio hL)).mul (mild_transC h D)).sub
    (((Mild.of_eps (f := fun ε => (ε : ℂ) * I) (by fun_prop)).mul (mild_photC h)).mul
      (mild_restC h))
  convert h1 using 3 with ε s
  unfold gainC photC
  ring

end QED.FourLoop.Link

end
