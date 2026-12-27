/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second derivatives of integrals that depend analytically on a parameter

`Jet f c`: the real function `f` is differentiable near `0`, its derivative is differentiable at
`0`, and the second derivative there is `c`. `Family.jet`: an integral of functions that are
analytic in the parameter on a fixed disk, with an integrable bound, has a jet, and the second
derivative can be taken under the integral. `exchange` is the same for an iterated integral.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set

namespace QED.FourLoop.QuenchedLoop

/-! ### Jets -/

/-- `f` is differentiable near `0` and has the second derivative `c` at `0`. -/
def Jet (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, (∀ᶠ x in 𝓝 0, HasDerivAt f (f' x) x) ∧ HasDerivAt f' c 0

namespace Jet

variable {f g : ℝ → ℝ} {c d : ℝ}

theorem add (hf : Jet f c) (hg : Jet g d) : Jet (fun x => f x + g x) (c + d) := by
  obtain ⟨f', h1, h2⟩ := hf
  obtain ⟨g', h3, h4⟩ := hg
  exact ⟨fun x => f' x + g' x, by filter_upwards [h1, h3] with x a b using a.add b, h2.add h4⟩

theorem const_mul (a : ℝ) (hf : Jet f c) : Jet (fun x => a * f x) (a * c) := by
  obtain ⟨f', h1, h2⟩ := hf
  exact ⟨fun x => a * f' x, by filter_upwards [h1] with x h using h.const_mul a, h2.const_mul a⟩

theorem congr (hf : Jet f c) (h : ∀ᶠ x in 𝓝 0, g x = f x) : Jet g c := by
  obtain ⟨f', h1, h2⟩ := hf
  refine ⟨f', ?_, h2⟩
  filter_upwards [h1, h.eventually_nhds] with x a b using a.congr_of_eventuallyEq b

theorem second (hf : Jet f c) : iteratedDeriv 2 f 0 = c := by
  obtain ⟨f', h1, h2⟩ := hf
  have h : deriv f =ᶠ[𝓝 0] f' := h1.mono fun x hx => hx.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq, h2.deriv]

/-- A function that is `a x²` up to smaller terms has the second derivative `2 a`. -/
theorem of_quotient (hf : Jet f c) {a : ℝ} (h : Tendsto (fun x => f x / x ^ 2) (𝓝[>] 0) (𝓝 a)) :
    c = 2 * a := by
  obtain ⟨f', h1, h2⟩ := hf
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    h1.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have f0 : f 0 = 0 := by
    refine tendsto_nhds_unique hc ?_
    have := h.mul (hx.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')
  have f1 : f' 0 = 0 := by
    have hs := h1.self_of_nhds.tendsto_slope_zero_right
    refine tendsto_nhds_unique hs ?_
    have := h.mul hx
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [zero_add, f0, sub_zero, smul_eq_mul]
    field_simp
  have hq : Tendsto (fun x => f' x / (2 * x)) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have hs := h2.tendsto_slope_zero_right
    refine (hs.div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [zero_add, f1, sub_zero, smul_eq_mul]
    field_simp
  have hl := HasDerivAt.lhopital_zero_nhdsGT (f := f) (f' := f') (g := fun x => x ^ 2)
    (g' := fun x => 2 * x) (l := 𝓝 (c / 2)) (a := 0) (h1.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x)
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using by positivity)
    (by simpa only [f0] using hc) (by simpa using hx.pow 2) hq
  have := tendsto_nhds_unique h hl
  linarith

end Jet

/-- The real part of an analytic function on the real axis. -/
theorem jet_re {F F' : ℂ → ℂ} {c : ℂ} (h1 : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt F (F' w) w)
    (h2 : HasDerivAt F' c 0) : Jet (fun x : ℝ => (F x).re) c.re := by
  refine ⟨fun x => (F' x).re, ?_, ?_⟩
  · have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
    filter_upwards [hc.eventually h1] with x hx using hx.real_of_complex
  · have h : HasDerivAt F' c ((0 : ℝ) : ℂ) := by simpa using h2
    exact h.real_of_complex

/-! ### Analytic families -/

variable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] {τ : Measure T} {ν : Measure Z}

/-- Functions `g z` that are analytic on the disk of radius `r`, with the bound `G z` there. -/
structure Family (ν : Measure Z) (g : Z → ℂ → ℂ) (G : Z → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  meas : ∀ w ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun z => g z w) ν
  diff : ∀ z, DifferentiableOn ℂ (g z) (ball 0 r)
  bound : ∀ z, ∀ w ∈ ball (0 : ℂ) r, ‖g z w‖ ≤ G z

namespace Family

variable {g : Z → ℂ → ℂ} {G : Z → ℝ} {r : ℝ}

theorem nonneg (h : Family ν g G r) (z : Z) : 0 ≤ G z :=
  (norm_nonneg _).trans (h.bound z 0 (mem_ball_self h.pos))

theorem hasDeriv (h : Family ν g G r) (z : Z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    HasDerivAt (g z) (deriv (g z) w) w :=
  ((h.diff z).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt

/-- The derivatives form a family on a smaller disk. -/
theorem deriv (h : Family ν g G r) :
    Family ν (fun z => _root_.deriv (g z)) (fun z => G z / (r / 3)) (r / 2) where
  pos := half_pos h.pos
  meas w hw := by
    have hr := h.pos
    have hw' : w ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hw
    let u : ℕ → ℂ := fun n => ((r / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
    have hu0 : ∀ n : ℕ, 0 < r / 2 * (1 / ((n : ℝ) + 1)) := fun n =>
      mul_pos (half_pos hr) Nat.one_div_pos_of_nat
    have hu1 : ∀ n : ℕ, ‖u n‖ ≤ r / 2 := fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu0 n)]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hu : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
        rw [mul_zero] at this
        have := (Complex.continuous_ofReal.tendsto _).comp this
        rwa [Complex.ofReal_zero] at this
      · exact Complex.ofReal_ne_zero.mpr (hu0 n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n z => (u n)⁻¹ • (g z (w + u n) - g z w)) (fun n => ?_)
      (ae_of_all _ fun z => (h.hasDeriv z hw').tendsto_slope_zero.comp hu)
    have hv : w + u n ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hw ⊢
      exact (norm_add_le _ _).trans_lt (by linarith [hu1 n])
    have := ((h.meas _ hv).sub (h.meas w hw')).const_smul (u n)⁻¹
    exact this
  diff z := ((h.diff z).deriv isOpen_ball).mono (ball_subset_ball (by linarith [h.pos]))
  bound z w hw := by
    have hr := h.pos
    have hs : closedBall w (r / 3) ⊆ ball (0 : ℂ) r := by
      refine closedBall_subset_ball' ?_
      rw [mem_ball] at hw
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((h.diff z).diffContOnCl_ball hs) fun v hv => h.bound z v (hs (sphere_subset_closedBall hv))

/-- The derivative under the integral. -/
theorem integral (h : Family ν g G r) (hG : Integrable G ν) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (r / 2)) :
    HasDerivAt (fun w => ∫ z, g z w ∂ν) (∫ z, _root_.deriv (g z) w ∂ν) w := by
  have hr := h.pos
  have hs : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℂ) (r / 2))
    (F := fun w z => g z w) (F' := fun w z => _root_.deriv (g z) w)
    (bound := fun z => G z / (r / 3)) (isOpen_ball.mem_nhds hw) ?_ ?_
    (h.deriv.meas w hw) ?_ ?_ ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hw] with v hv using h.meas v (hs hv)
  · exact hG.mono' (h.meas w (hs hw)) (ae_of_all _ fun z => h.bound z w (hs hw))
  · exact ae_of_all _ fun z v hv => h.deriv.bound z v hv
  · exact hG.div_const _
  · exact ae_of_all _ fun z v hv => h.hasDeriv z (hs hv)

/-- **The integral of a family has a jet.** -/
theorem jet (h : Family ν g G r) (hG : Integrable G ν) :
    Jet (fun x : ℝ => (∫ z, g z x ∂ν).re) (∫ z, _root_.deriv (_root_.deriv (g z)) 0 ∂ν).re := by
  have hr := h.pos
  refine jet_re (F := fun w => ∫ z, g z w ∂ν) (F' := fun w => ∫ z, _root_.deriv (g z) w ∂ν) ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with w hw using h.integral hG hw
  · exact h.deriv.integral (hG.div_const _) (mem_ball_self (half_pos (half_pos hr)))

/-- A factor that does not depend on the parameter. -/
theorem mul_left (h : Family ν g G r) {E : Z → ℝ} (hE : AEStronglyMeasurable E ν)
    (h0 : ∀ z, 0 ≤ E z) : Family ν (fun z w => (E z : ℂ) * g z w) (fun z => E z * G z) r where
  pos := h.pos
  meas w hw := (Complex.continuous_ofReal.comp_aestronglyMeasurable hE).mul (h.meas w hw)
  diff z := (h.diff z).const_mul _
  bound z w hw := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact mul_le_mul_of_nonneg_left (h.bound z w hw) (h0 z)

theorem integrable (h : Family ν g G r) (hG : Integrable G ν) {x : ℝ} (hx : |x| < r) :
    Integrable (fun z => g z x) ν := by
  have hm : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  exact hG.mono' (h.meas _ hm) (ae_of_all _ fun z => h.bound z _ hm)

end Family

/-! ### Iterated integrals -/

/-- **The second derivative under an iterated integral.** Here `E t z` is a nonnegative weight and
`g z` an analytic family. -/
theorem exchange [SFinite τ] [SFinite ν] {g : Z → ℂ → ℂ} {G : Z → ℝ} {r : ℝ} (h : Family ν g G r)
    {E : T → Z → ℝ} (hE : Measurable fun p : T × Z => E p.1 p.2) (h0 : ∀ t z, 0 ≤ E t z)
    (hI : Integrable (fun p : T × Z => E p.1 p.2 * G p.2) (τ.prod ν)) :
    let L : T → ℝ → ℝ := fun t x => (∫ z, (E t z : ℂ) * g z x ∂ν).re
    (∀ x : ℝ, |x| < r → Integrable (fun t => L t x) τ) ∧
      Integrable (fun t => iteratedDeriv 2 (L t) 0) τ ∧
      (∀ᵐ t ∂τ, Jet (L t) (iteratedDeriv 2 (L t) 0)) ∧
      Jet (fun x => ∫ t, L t x ∂τ) (∫ t, iteratedDeriv 2 (L t) 0 ∂τ) := by
  intro L
  have hP : Family (τ.prod ν) (fun (p : T × Z) w => (E p.1 p.2 : ℂ) * g p.2 w)
      (fun p => E p.1 p.2 * G p.2) r := by
    refine Family.mul_left (g := fun (p : T × Z) w => g p.2 w) (G := fun p => G p.2)
      ⟨h.pos, fun w hw => (h.meas w hw).comp_snd, fun p => h.diff p.2,
        fun p w hw => h.bound p.2 w hw⟩ hE.aestronglyMeasurable fun p => h0 p.1 p.2
  have hF (t : T) : Family ν (fun z w => (E t z : ℂ) * g z w) (fun z => E t z * G z) r :=
    h.mul_left (hE.comp measurable_prodMk_left).aestronglyMeasurable (h0 t)
  have i2 : Integrable (fun p : T × Z =>
      deriv (deriv fun w => (E p.1 p.2 : ℂ) * g p.2 w) 0) (τ.prod ν) := by
    have := hP.deriv.deriv.integrable ((hI.div_const _).div_const _) (x := 0)
      (by simpa using half_pos (half_pos h.pos))
    simpa using this
  have ae : ∀ᵐ t ∂τ, Jet (L t) (∫ z, deriv (deriv fun w => (E t z : ℂ) * g z w) 0 ∂ν).re := by
    filter_upwards [hI.prod_right_ae] with t ht using (hF t).jet ht
  have e2 : (fun t => iteratedDeriv 2 (L t) 0) =ᵐ[τ]
      fun t => (∫ z, deriv (deriv fun w => (E t z : ℂ) * g z w) 0 ∂ν).re := by
    filter_upwards [ae] with t ht using ht.second
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · exact Complex.reCLM.integrable_comp (hP.integrable hI hx).integral_prod_left
  · exact (Complex.reCLM.integrable_comp i2.integral_prod_left).congr e2.symm
  · filter_upwards [ae] with t ht
    rwa [ht.second]
  · rw [integral_congr_ae e2]
    have hj := hP.jet hI
    have e3 : (∫ p : T × Z, deriv (deriv fun w => (E p.1 p.2 : ℂ) * g p.2 w) 0 ∂(τ.prod ν)).re =
        ∫ t, (∫ z, deriv (deriv fun w => (E t z : ℂ) * g z w) 0 ∂ν).re ∂τ := by
      rw [integral_prod _ i2]
      exact (integral_re i2.integral_prod_left).symm
    rw [e3] at hj
    refine hj.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos] with x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    have hi := hP.integrable hI hx
    rw [integral_prod _ hi]
    exact integral_re hi.integral_prod_left

/-- **The second derivative under an iterated integral, with a weight in the outer variable.** The
weight `W` is positive almost everywhere, and `e` is a nonnegative factor of the inner integral. -/
theorem exchange_weight [SFinite τ] [SFinite ν] {g : Z → ℂ → ℂ} {G : Z → ℝ} {r : ℝ}
    (h : Family ν g G r) {W : T → ℝ} (hW : Measurable W) (pos : ∀ᵐ t ∂τ, 0 < W t) {e : T → Z → ℝ}
    (he : Measurable fun p : T × Z => e p.1 p.2) (e0 : ∀ t z, 0 ≤ e t z)
    (hI : Integrable (fun p : T × Z => ((W p.1 * e p.1 p.2 : ℝ) : ℂ) * (G p.2 : ℂ)) (τ.prod ν))
    (c : ℝ) :
    let S : T → ℝ → ℝ := fun t x => c * (∫ z, (e t z : ℂ) * g z x ∂ν).re
    (∀ᵐ t ∂τ, ∀ x : ℝ, |x| < r → Integrable (fun z => (e t z : ℂ) * g z x) ν) ∧
      (∀ᵐ t ∂τ, Jet (S t) (iteratedDeriv 2 (S t) 0)) ∧
      Integrable (fun t => W t * iteratedDeriv 2 (S t) 0) τ ∧
      Jet (fun x => ∫ t, W t * S t x ∂τ) (∫ t, W t * iteratedDeriv 2 (S t) 0 ∂τ) := by
  intro S
  have hI' : Integrable (fun p : T × Z => (|W p.1| * e p.1 p.2) * G p.2) (τ.prod ν) := by
    refine hI.norm.congr (ae_of_all _ fun p => ?_)
    simp only
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (e0 _ _), abs_of_nonneg (h.nonneg _)]
  have hE : Measurable fun p : T × Z => |W p.1| * e p.1 p.2 :=
    ((continuous_abs.measurable.comp hW).comp measurable_fst).mul he
  obtain ⟨-, i2, j1, j2⟩ := exchange (E := fun t z => |W t| * e t z) h hE
    (fun t z => mul_nonneg (abs_nonneg _) (e0 t z)) hI'
  set L : T → ℝ → ℝ := fun t x => (∫ z, ((|W t| * e t z : ℝ) : ℂ) * g z x ∂ν).re with hL
  have key : ∀ᵐ t ∂τ, 0 < W t ∧ ∀ x, W t * S t x = c * L t x := by
    filter_upwards [pos] with t ht
    refine ⟨ht, fun x => ?_⟩
    have : ∫ z, ((|W t| * e t z : ℝ) : ℂ) * g z x ∂ν =
        (W t : ℂ) * ∫ z, (e t z : ℂ) * g z x ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [abs_of_pos ht]
      push_cast
      ring
    simp only [hL, S]
    rw [this, Complex.re_ofReal_mul]
    ring
  have jS : ∀ᵐ t ∂τ, Jet (S t) (iteratedDeriv 2 (S t) 0) ∧
      W t * iteratedDeriv 2 (S t) 0 = c * iteratedDeriv 2 (L t) 0 := by
    filter_upwards [key, j1] with t ⟨ht, hk⟩ hj
    have hj' : Jet (S t) ((c / W t) * iteratedDeriv 2 (L t) 0) := by
      refine (hj.const_mul (c / W t)).congr (Eventually.of_forall fun x => ?_)
      have := hk x
      rw [div_mul_eq_mul_div, eq_div_iff ht.ne']
      linarith
    rw [hj'.second]
    refine ⟨hj', ?_⟩
    field_simp
  refine ⟨?_, jS.mono fun t ht => ht.1, ?_, ?_⟩
  · filter_upwards [hI'.prod_right_ae, pos] with t ht hp x hx
    have hG : Integrable (fun z => e t z * G z) ν := by
      refine (ht.const_mul (W t)⁻¹).congr (ae_of_all _ fun z => ?_)
      simp only
      rw [abs_of_pos hp]
      field_simp
    exact (h.mul_left (he.comp measurable_prodMk_left).aestronglyMeasurable (e0 t)).integrable hG hx
  · exact (i2.const_mul c).congr (jS.mono fun t ht => ht.2.symm)
  · rw [integral_congr_ae (jS.mono fun t ht => ht.2), integral_const_mul]
    refine (j2.const_mul c).congr (Eventually.of_forall fun x => ?_)
    rw [← integral_const_mul]
    exact integral_congr_ae (key.mono fun t ht => ht.2 x)

end QED.FourLoop.QuenchedLoop
end
