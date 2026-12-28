/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import QED.DimReg.CubeMellin

/-!
# Holomorphic functions of the dimension and of a parameter, near `d = 4`

`HolAt F p` says that `F` is continuous at `p = (d, t)` and holomorphic in each of the two
variables; `HolNear F t₀` says that this holds near `(4, t₀)`.

* `HolNear.integral`: a dominated integral of such functions;
* `HolNear.of_punctured`: at `d = 4` it is enough that the function is holomorphic in `d`;
* `HolNear.exists_div`: if `F (4, t) = 0` near `t₀`, then `F (d, t) = (d - 4) G (d, t)`;
* `HolNear.exists_div_pow`: the same with `(d - 4) ^ m`, if `F` is `O((d - 4) ^ m)` for real `t`
  and for `d` in a set of real numbers with the limit point `4`.
-/

@[expose] public section

open Filter Topology Asymptotics Metric Set MeasureTheory

namespace QED.DimReg

/-- Continuous at `p` and holomorphic in each of the two variables. -/
structure HolAt (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Prop where
  cont : ContinuousAt F p
  left : DifferentiableAt ℂ (fun d => F (d, p.2)) p.1
  right : DifferentiableAt ℂ (fun t => F (p.1, t)) p.2

/-- `F` is continuous and holomorphic in each of the two variables near `(4, t₀)`. -/
def HolNear (F : ℂ × ℂ → ℂ) (t₀ : ℂ) : Prop := ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), HolAt F p

namespace HolAt

variable {F G : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem congr (h : HolAt F p) (hG : F =ᶠ[𝓝 p] G) : HolAt G p := by
  refine ⟨h.cont.congr hG, h.left.congr_of_eventuallyEq ?_, h.right.congr_of_eventuallyEq ?_⟩
  · have h1 : Tendsto (fun d : ℂ => (d, p.2)) (𝓝 p.1) (𝓝 p) :=
      (Continuous.prodMk_left p.2).tendsto' _ _ rfl
    exact (h1.eventually hG).mono fun _ h => h.symm
  · have h1 : Tendsto (fun t : ℂ => (p.1, t)) (𝓝 p.2) (𝓝 p) :=
      (Continuous.prodMk_right p.1).tendsto' _ _ rfl
    exact (h1.eventually hG).mono fun _ h => h.symm

theorem add (h : HolAt F p) (h' : HolAt G p) : HolAt (fun p => F p + G p) p :=
  ⟨h.cont.add h'.cont, h.left.add h'.left, h.right.add h'.right⟩

theorem sub (h : HolAt F p) (h' : HolAt G p) : HolAt (fun p => F p - G p) p :=
  ⟨h.cont.sub h'.cont, h.left.sub h'.left, h.right.sub h'.right⟩

theorem mul (h : HolAt F p) (h' : HolAt G p) : HolAt (fun p => F p * G p) p :=
  ⟨h.cont.mul h'.cont, h.left.mul h'.left, h.right.mul h'.right⟩

theorem inv (h : HolAt F p) (h0 : F p ≠ 0) : HolAt (fun p => (F p)⁻¹) p :=
  ⟨h.cont.inv₀ h0, h.left.inv h0, h.right.inv h0⟩

theorem cpow (h : HolAt F p) (h' : HolAt G p) (h0 : F p ∈ Complex.slitPlane) :
    HolAt (fun p => F p ^ G p) p :=
  ⟨h.cont.cpow h'.cont h0, h.left.cpow h'.left h0, h.right.cpow h'.right h0⟩

/-- A holomorphic function of the dimension. -/
theorem of_left {f : ℂ → ℂ} (h : DifferentiableAt ℂ f p.1) : HolAt (fun p => f p.1) p :=
  ⟨h.continuousAt.comp continuousAt_fst, h, differentiableAt_const (f p.1)⟩

/-- A holomorphic function of the parameter. -/
theorem of_right {f : ℂ → ℂ} (h : DifferentiableAt ℂ f p.2) : HolAt (fun p => f p.2) p :=
  ⟨h.continuousAt.comp continuousAt_snd, differentiableAt_const (f p.2), h⟩

theorem const (c : ℂ) : HolAt (fun _ => c) p :=
  ⟨continuousAt_const, differentiableAt_const _, differentiableAt_const _⟩

theorem list_sum {ι : Type*} (T : List ι) {f : ι → ℂ × ℂ → ℂ} (h : ∀ i ∈ T, HolAt (f i) p) :
    HolAt (fun p => (T.map fun i => f i p).sum) p := by
  induction T with
  | nil => simpa using const 0
  | cons i T ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end HolAt

namespace HolNear

variable {F G : ℂ × ℂ → ℂ} {t₀ : ℂ}

theorem congr (h : HolNear F t₀) (hG : F =ᶠ[𝓝 (4, t₀)] G) : HolNear G t₀ := by
  filter_upwards [h, hG.eventually_nhds] with p hp hq using hp.congr hq

theorem add (h : HolNear F t₀) (h' : HolNear G t₀) : HolNear (fun p => F p + G p) t₀ := by
  filter_upwards [h, h'] with p hp hq using hp.add hq

theorem sub (h : HolNear F t₀) (h' : HolNear G t₀) : HolNear (fun p => F p - G p) t₀ := by
  filter_upwards [h, h'] with p hp hq using hp.sub hq

theorem mul (h : HolNear F t₀) (h' : HolNear G t₀) : HolNear (fun p => F p * G p) t₀ := by
  filter_upwards [h, h'] with p hp hq using hp.mul hq

theorem cont (h : HolNear F t₀) : ContinuousAt F (4, t₀) := h.self_of_nhds.cont

theorem inv (h : HolNear F t₀) (h0 : F (4, t₀) ≠ 0) : HolNear (fun p => (F p)⁻¹) t₀ := by
  filter_upwards [h, h.cont.eventually_ne h0] with p hp hq using hp.inv hq

theorem of_left {f : ℂ → ℂ} (h : ∀ᶠ d in 𝓝 (4 : ℂ), DifferentiableAt ℂ f d) :
    HolNear (fun p => f p.1) t₀ := by
  filter_upwards [(continuousAt_fst (p := ((4 : ℂ), t₀))).eventually h] with p hp
    using .of_left hp

theorem of_right {f : ℂ → ℂ} (h : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℂ f t) :
    HolNear (fun p => f p.2) t₀ := by
  filter_upwards [(continuousAt_snd (p := ((4 : ℂ), t₀))).eventually h] with p hp
    using .of_right hp

theorem left {f : ℂ → ℂ} (h : Differentiable ℂ f) : HolNear (fun p => f p.1) t₀ :=
  of_left (.of_forall fun _ => h _)

theorem right {f : ℂ → ℂ} (h : Differentiable ℂ f) : HolNear (fun p => f p.2) t₀ :=
  of_right (.of_forall fun _ => h _)

theorem const (c : ℂ) : HolNear (fun _ => c) t₀ := .of_forall fun _ => .const c

theorem pow (h : HolNear F t₀) (m : ℕ) : HolNear (fun p => F p ^ m) t₀ := by
  induction m with
  | zero => simpa using const 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

/-- It holds also at the points near `t₀`. -/
theorem eventually (h : HolNear F t₀) : ∀ᶠ t in 𝓝 t₀, HolNear F t :=
  (Continuous.prodMk_right (4 : ℂ)).tendsto' t₀ _ rfl |>.eventually
    (Filter.Eventually.eventually_nhds h)

/-- The value at `d = 4` is holomorphic in the parameter. -/
theorem analyticAt (h : HolNear F t₀) : AnalyticAt ℂ (fun t => F (4, t)) t₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually] with t ht using ht.self_of_nhds.right

/-- A product of discs where the function is holomorphic. -/
theorem exists_ball (h : HolNear F t₀) :
    ∃ r > 0, ∀ d ∈ ball (4 : ℂ) r, ∀ t ∈ ball t₀ r, HolAt F (d, t) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, hr, fun d hd t ht => h _ ?_⟩
  rw [← ball_prod_same]
  exact ⟨hd, ht⟩

/-- The complex conjugate, for a real point `t₀`. -/
theorem conj {t₀ : ℝ} (h : HolNear F t₀) :
    HolNear (fun p => starRingEnd ℂ (F (starRingEnd ℂ p.1, starRingEnd ℂ p.2))) t₀ := by
  have h1 : Continuous fun p : ℂ × ℂ => (starRingEnd ℂ p.1, starRingEnd ℂ p.2) :=
    (Complex.continuous_conj.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)
  have h2 : Tendsto (fun p : ℂ × ℂ => (starRingEnd ℂ p.1, starRingEnd ℂ p.2))
      (𝓝 ((4 : ℂ), (t₀ : ℂ))) (𝓝 ((4 : ℂ), (t₀ : ℂ))) :=
    h1.tendsto' _ _ (Prod.ext (Complex.conj_ofNat 4) (Complex.conj_ofReal t₀))
  filter_upwards [h2.eventually h] with p hp
  refine ⟨Complex.continuous_conj.continuousAt.comp
    (ContinuousAt.comp (g := F) hp.cont h1.continuousAt), ?_, ?_⟩
  · have h3 := hp.left.conj_conj
    rwa [Complex.conj_conj] at h3
  · have h3 := hp.right.conj_conj
    rwa [Complex.conj_conj] at h3

/-- **The derivative in the parameter** is continuous at `(4, t₀)`. -/
theorem tendsto_deriv (h : HolNear F t₀) :
    Tendsto (fun p : ℂ × ℂ => deriv (fun t => F (p.1, t)) p.2) (𝓝 (4, t₀))
      (𝓝 (deriv (fun t => F (4, t)) t₀)) := by
  obtain ⟨r, hr, h1⟩ := h.exists_ball
  have h4 : (4 : ℂ) ∈ ball (4 : ℂ) r := mem_ball_self hr
  have ht : t₀ ∈ ball t₀ r := mem_ball_self hr
  have h2 : TendstoLocallyUniformlyOn (fun p t => F (p.1, t)) (fun t => F (4, t))
      (𝓝 ((4 : ℂ), t₀)) (ball t₀ r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t ht
    have h6 := (h1 4 h4 t ht).cont.tendsto
    have h7 : Tendsto (fun q : (ℂ × ℂ) × ℂ => (F (4, q.2), F (q.1.1, q.2)))
        (𝓝 ((4 : ℂ), t₀) ×ˢ 𝓝[ball t₀ r] t) (𝓝 (F (4, t), F (4, t))) := by
      have h8 : Tendsto (fun q : (ℂ × ℂ) × ℂ => q.2)
          (𝓝 ((4 : ℂ), t₀) ×ˢ 𝓝[ball t₀ r] t) (𝓝 t) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      have h9 : Tendsto (fun q : (ℂ × ℂ) × ℂ => q.1.1)
          (𝓝 ((4 : ℂ), t₀) ×ˢ 𝓝[ball t₀ r] t) (𝓝 4) :=
        (continuous_fst.tendsto ((4 : ℂ), t₀)).comp tendsto_fst
      exact (h6.comp (tendsto_const_nhds.prodMk_nhds h8)).prodMk_nhds
        (h6.comp (h9.prodMk_nhds h8))
    exact h7.mono_right (nhds_le_uniformity _)
  have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (4, t₀), DifferentiableOn ℂ (fun t => F (p.1, t)) (ball t₀ r) := by
    filter_upwards [(continuousAt_fst (p := ((4 : ℂ), t₀))).eventually
      (isOpen_ball.mem_nhds h4)] with p hp t ht
      using (h1 p.1 hp t ht).right.differentiableWithinAt
  have h5 : DifferentiableOn ℂ (fun t => F (4, t)) (ball t₀ r) := fun t ht =>
    (h1 4 h4 t ht).right.differentiableWithinAt
  refine (h2.deriv h3 isOpen_ball).tendsto_comp (x := t₀)
    ((h5.deriv isOpen_ball).continuousOn t₀ ht) ht ?_
  rw [isOpen_ball.nhdsWithin_eq ht]
  exact continuous_snd.tendsto ((4 : ℂ), t₀)

/-! ### Integrals -/

/-- **A dominated integral.** -/
theorem integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) {f : ℂ × ℂ → Ω → ℂ} {g : Ω → ℝ} (hg : IntegrableOn g S μ)
    (hm : ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), AEStronglyMeasurable (f p) (μ.restrict S))
    (h : ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), ∀ z ∈ S, ‖f p z‖ ≤ g z ∧ HolAt (fun p => f p z) p) :
    HolNear (fun p => ∫ z in S, f p z ∂μ) t₀ := by
  have hae : ∀ᵐ z ∂μ.restrict S, z ∈ S := ae_restrict_mem hS
  filter_upwards [(hm.and h).eventually_nhds] with p hp
  have hp0 := hp.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · refine continuousAt_of_dominated (hp.mono fun q hq => hq.1) (bound := g)
      (hp.mono fun q hq => hae.mono fun z hz => (hq.2 z hz).1) hg
      (hae.mono fun z hz => (hp0.2 z hz).2.cont)
  · have h1 : Tendsto (fun d : ℂ => (d, p.2)) (𝓝 p.1) (𝓝 p) :=
      (Continuous.prodMk_left p.2).tendsto' _ _ rfl
    obtain ⟨R, hR, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually hp)
    exact differentiableAt_integral_of_holomorphic hR hg (fun w hw => (h2 w hw).1)
      (hae.mono fun z hz w hw => ((h2 w hw).2 z hz).1)
      (hae.mono fun z hz w hw => ((h2 w hw).2 z hz).2.left.differentiableWithinAt)
  · have h1 : Tendsto (fun t : ℂ => (p.1, t)) (𝓝 p.2) (𝓝 p) :=
      (Continuous.prodMk_right p.1).tendsto' _ _ rfl
    obtain ⟨R, hR, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually hp)
    exact differentiableAt_integral_of_holomorphic hR hg (fun w hw => (h2 w hw).1)
      (hae.mono fun z hz w hw => ((h2 w hw).2 z hz).1)
      (hae.mono fun z hz w hw => ((h2 w hw).2 z hz).2.right.differentiableWithinAt)

/-! ### Removable singularities at `d = 4` -/

/-- **A removable singularity.** If the function is holomorphic in `d`, also at `d = 4`, and if it
is continuous and holomorphic in both variables for `d ≠ 4`, then this holds also at `d = 4`. -/
theorem of_punctured (h1 : ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), DifferentiableAt ℂ (fun d => F (d, p.2)) p.1)
    (h2 : ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), p.1 ≠ 4 → HolAt F p) : HolNear F t₀ := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have h (d) (hd : d ∈ ball (4 : ℂ) r) (t) (ht : t ∈ ball t₀ r) := h (d, t) (by
    rw [← ball_prod_same]
    exact ⟨hd, ht⟩)
  have h4 : (4 : ℂ) ∈ ball (4 : ℂ) r := mem_ball_self hr
  have hs {ρ : ℝ} (hρ : ρ < r) : closedBall (4 : ℂ) ρ ⊆ ball 4 r := closedBall_subset_ball hρ
  -- continuity by the maximum principle on a disc
  have hc (t) (ht : t ∈ ball t₀ r) : ContinuousAt F (4, t) := by
    have hρ : 0 < r / 2 := by linarith
    have hρr : r / 2 < r := by linarith
    rw [Metric.continuousAt_iff']
    intro ε hε
    have h5 : ∀ᶠ s in 𝓝 t, ∀ w ∈ sphere (4 : ℂ) (r / 2), ‖F (w, s) - F (w, t)‖ < ε / 2 := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw => ?_
      have hw4 : w ≠ 4 := fun h => by
        rw [h, mem_sphere, dist_self] at hw
        linarith
      have h6 := ((h w (hs hρr (sphere_subset_closedBall hw)) t ht).2 hw4).cont
      have h7 : ContinuousAt (fun q : ℂ × ℂ => ‖F (q.2, q.1) - F (q.2, t)‖) (t, w) := by
        have h8 : ContinuousAt (fun q : ℂ × ℂ => F (q.2, q.1)) (t, w) :=
          ContinuousAt.comp (g := F) (f := fun q : ℂ × ℂ => (q.2, q.1)) h6
            continuous_swap.continuousAt
        have h9 : ContinuousAt (fun q : ℂ × ℂ => F (q.2, t)) (t, w) :=
          ContinuousAt.comp (g := F) (f := fun q : ℂ × ℂ => (q.2, t)) h6
            (by fun_prop)
        exact (h8.sub h9).norm
      exact h7.eventually_lt_const (by simpa using by linarith)
    have h6 : ∀ᶠ d in 𝓝 (4 : ℂ), ‖F (d, t) - F (4, t)‖ < ε / 2 := by
      have h7 := (h 4 h4 t ht).1.continuousAt
      have h8 := Metric.continuousAt_iff'.1 h7 (ε / 2) (by linarith)
      simpa only [dist_eq_norm] using h8
    have h7 : ∀ᶠ p in 𝓝 ((4 : ℂ), t), (p.1 ∈ ball (4 : ℂ) (r / 2) ∧
        ‖F (p.1, t) - F (4, t)‖ < ε / 2) ∧ p.2 ∈ ball t₀ r ∧
        ∀ w ∈ sphere (4 : ℂ) (r / 2), ‖F (w, p.2) - F (w, t)‖ < ε / 2 := by
      rw [nhds_prod_eq]
      have h8 : ∀ᶠ d in 𝓝 (4 : ℂ), d ∈ ball (4 : ℂ) (r / 2) := ball_mem_nhds _ hρ
      have h9 : ∀ᶠ s in 𝓝 t, s ∈ ball t₀ r := isOpen_ball.mem_nhds ht
      exact (h8.and h6).prod_mk (h9.and h5)
    filter_upwards [h7] with p ⟨⟨hp1, hp2⟩, hp3, hp4⟩
    have h8 : ‖F (p.1, p.2) - F (p.1, t)‖ ≤ ε / 2 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => F (w, p.2) - F (w, t))
        isBounded_ball (U := ball (4 : ℂ) (r / 2)) ?_ (fun w hw => ?_) (subset_closure hp1)
      · refine DifferentiableOn.diffContOnCl fun w hw => ?_
        rw [closure_ball _ hρ.ne'] at hw
        exact ((h w (hs hρr hw) _ hp3).1.sub (h w (hs hρr hw) _ ht).1).differentiableWithinAt
      · rw [frontier_ball _ hρ.ne'] at hw
        exact (hp4 w hw).le
    rw [dist_eq_norm]
    calc ‖F p - F (4, t)‖ = ‖(F (p.1, p.2) - F (p.1, t)) + (F (p.1, t) - F (4, t))‖ := by
          rw [sub_add_sub_cancel]
      _ < ε := (norm_add_le _ _).trans_lt (by linarith)
  -- the value at `d = 4` is a locally uniform limit
  have hd : DifferentiableOn ℂ (fun t => F (4, t)) (ball t₀ r) := by
    have h5 : TendstoLocallyUniformlyOn (fun d t => F (d, t)) (fun t => F (4, t)) (𝓝[≠] (4 : ℂ))
        (ball t₀ r) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro t ht
      have h6 := (hc t ht).tendsto
      have h7 : Tendsto (fun q : ℂ × ℂ => (F (4, q.2), F (q.1, q.2)))
          (𝓝[≠] (4 : ℂ) ×ˢ 𝓝[ball t₀ r] t) (𝓝 (F (4, t), F (4, t))) := by
        refine Tendsto.prodMk_nhds ?_ ?_
        · have h8 : Tendsto (fun q : ℂ × ℂ => ((4 : ℂ), q.2))
              (𝓝[≠] (4 : ℂ) ×ˢ 𝓝[ball t₀ r] t) (𝓝 (4, t)) :=
            tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
          exact h6.comp h8
        · refine h6.mono_left ?_
          rw [nhds_prod_eq]
          exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
      exact h7.mono_right (nhds_le_uniformity _)
    refine h5.differentiableOn ?_ isOpen_ball
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h4)] with d h6 h7
    exact fun t ht => ((h d h7 t ht).2 h6).right.differentiableWithinAt
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun p hp => ?_⟩
  rw [← ball_prod_same] at hp
  by_cases h5 : p.1 = 4
  · obtain ⟨d, t⟩ := p
    obtain rfl : d = 4 := h5
    exact ⟨hc t hp.2, (h 4 h4 t hp.2).1, (hd t hp.2).differentiableAt (isOpen_ball.mem_nhds hp.2)⟩
  · exact (h p.1 hp.1 p.2 hp.2).2 h5

/-- **Division by `d - 4`.** -/
theorem exists_div (h : HolNear F t₀) (h0 : ∀ᶠ t in 𝓝 t₀, F (4, t) = 0) :
    ∃ G, HolNear G t₀ ∧ ∀ᶠ p in 𝓝 ((4 : ℂ), t₀), F p = (p.1 - 4) * G p := by
  let G (p : ℂ × ℂ) : ℂ := dslope (fun d => F (d, p.2)) 4 p.1
  have hG (p : ℂ × ℂ) (hp : p.1 ≠ 4) : G p = (p.1 - 4)⁻¹ * (F p - F (4, p.2)) := by
    simp only [G]
    rw [dslope_of_ne _ hp, slope_def_module, smul_eq_mul]
  have h0' := (continuousAt_snd (p := ((4 : ℂ), t₀))).eventually h0
  refine ⟨G, of_punctured ?_ ?_, ?_⟩
  · obtain ⟨r, hr, h1⟩ := h.exists_ball
    refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun p hp => ?_⟩
    rw [← ball_prod_same] at hp
    have h2 : DifferentiableOn ℂ (fun d => F (d, p.2)) (ball 4 r) := fun d hd =>
      (h1 d hd p.2 hp.2).left.differentiableWithinAt
    exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).2 h2 _ hp.1).differentiableAt
      (isOpen_ball.mem_nhds hp.1)
  · filter_upwards [h, h0'.eventually_nhds] with p hp h1 hp4
    have h2 : HolAt (fun p : ℂ × ℂ => (p.1 - 4)⁻¹ * F p) p :=
      (HolAt.inv (.of_left (f := fun d => d - 4) (by fun_prop)) (sub_ne_zero.2 hp4)).mul hp
    refine h2.congr ?_
    filter_upwards [h1, continuousAt_fst.eventually_ne hp4] with q h3 h4
    rw [hG q h4, h3, sub_zero]
  · filter_upwards [h0'] with p hp
    by_cases h4 : p.1 = 4
    · have : p = (4, p.2) := Prod.ext h4 rfl
      rw [h4, sub_self, zero_mul, this, hp]
    · rw [hG p h4, hp, sub_zero, mul_inv_cancel_left₀ (sub_ne_zero.2 h4)]

/-! ### Real dimensions and parameters -/

/-- The point with real coordinates. -/
def cpt (x : ℝ × ℝ) : ℂ × ℂ := ((x.1 : ℂ), (x.2 : ℂ))

theorem tendsto_cpt {l : Filter ℝ} (hl : l ≤ 𝓝 4) (t₀ : ℝ) :
    Tendsto cpt (l ×ˢ 𝓝 t₀) (𝓝 ((4 : ℂ), (t₀ : ℂ))) := by
  refine Tendsto.prodMk_nhds ?_ ?_
  · have := (Complex.continuous_ofReal.tendsto 4).comp ((tendsto_fst (g := 𝓝 t₀)).mono_right hl)
    rwa [Complex.ofReal_ofNat] at this
  · exact (Complex.continuous_ofReal.tendsto t₀).comp tendsto_snd

/-- A function that is holomorphic near `(4, t₀)` and `O(d - 4)` on real points vanishes at
`d = 4`. -/
theorem eventually_zero {t₀ : ℝ} (h : HolNear F t₀) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hb : (fun x => F (cpt x)) =O[l ×ˢ 𝓝 t₀] fun x => ((x.1 : ℂ) - 4)) :
    ∀ᶠ t in 𝓝 (t₀ : ℂ), F (4, t) = 0 := by
  rw [← h.analyticAt.frequently_zero_iff_eventually_zero]
  obtain ⟨C, hC⟩ := hb.bound
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ᶠ d in l, ‖F (cpt (d, t))‖ ≤ C * ‖(d : ℂ) - 4‖ := by
    rw [Filter.eventually_swap_iff] at hC
    exact hC.curry
  have h2 : ∀ᶠ t : ℝ in 𝓝 t₀, HolNear F (t : ℂ) :=
    (Complex.continuous_ofReal.tendsto t₀).eventually h.eventually
  have h3 : ∀ᶠ t : ℝ in 𝓝 t₀, F (4, (t : ℂ)) = 0 := by
    filter_upwards [h1, h2] with t h3 h4
    have h5 : Tendsto (fun d : ℝ => cpt (d, t)) l (𝓝 ((4 : ℂ), (t : ℂ))) :=
      (tendsto_cpt hl t).comp (tendsto_id.prodMk tendsto_const_nhds)
    have h6 : Tendsto (fun d : ℝ => F (cpt (d, t))) l (𝓝 (F (4, (t : ℂ)))) :=
      h4.cont.tendsto.comp h5
    have h7 : Tendsto (fun d : ℝ => C * ‖(d : ℂ) - 4‖) l (𝓝 0) := by
      have h8 : Tendsto (fun d : ℝ => (d : ℂ)) l (𝓝 4) := (continuous_fst.tendsto _).comp h5
      simpa using ((h8.sub_const 4).norm).const_mul C
    exact tendsto_nhds_unique h6 (squeeze_zero_norm' h3 h7)
  have h4 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht)
  exact h4.frequently (h3.filter_mono nhdsWithin_le_nhds).frequently

/-- **Division by a power of `d - 4`.** If the function is `O((d - 4) ^ m)` on real points, it is
`(d - 4) ^ m` times a function that is holomorphic near `(4, t₀)`. -/
theorem exists_div_pow {t₀ : ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (h4 : ∀ᶠ d in l, d ≠ 4) (m : ℕ) (h : HolNear F t₀)
    (hb : (fun x => F (cpt x)) =O[l ×ˢ 𝓝 t₀] fun x => ((x.1 : ℂ) - 4) ^ m) :
    ∃ G, HolNear G t₀ ∧ ∀ᶠ p in 𝓝 ((4 : ℂ), (t₀ : ℂ)), F p = (p.1 - 4) ^ m * G p := by
  induction m generalizing F with
  | zero => exact ⟨F, h, .of_forall fun p => by simp⟩
  | succ m ih =>
    have h1 : (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4)) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
      have h2 : Tendsto (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4)) (l ×ˢ 𝓝 t₀) (𝓝 0) := by
        simpa [cpt] using ((continuous_fst.tendsto _).comp (tendsto_cpt hl t₀)).sub_const (4 : ℂ)
      exact h2.isBigO_one ℂ
    have h2 : (fun x => F (cpt x)) =O[l ×ˢ 𝓝 t₀] fun x => ((x.1 : ℂ) - 4) := by
      refine hb.trans ?_
      have := (h1.pow m).mul (isBigO_refl (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4)) (l ×ˢ 𝓝 t₀))
      simpa only [one_pow, one_mul, ← pow_succ] using this
    obtain ⟨G, hG, hFG⟩ := h.exists_div (h.eventually_zero hl h2)
    have h3 := (tendsto_cpt hl t₀).eventually hFG
    obtain ⟨G', hG', h5⟩ := ih hG (by
      have h6 := (isBigO_refl (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4)⁻¹) (l ×ˢ 𝓝 t₀)).mul hb
      refine h6.congr' ?_ ?_
      · filter_upwards [h3, tendsto_fst.eventually h4] with x h7 h8
        have h9 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h8)
        rw [h7]
        exact inv_mul_cancel_left₀ h9 _
      · filter_upwards [tendsto_fst.eventually h4] with x h8
        have h9 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h8)
        rw [pow_succ']
        exact inv_mul_cancel_left₀ h9 _)
    refine ⟨G', hG', ?_⟩
    filter_upwards [hFG, h5] with p h6 h7
    rw [h6, h7, pow_succ', mul_assoc]

end HolNear

end QED.DimReg

end
