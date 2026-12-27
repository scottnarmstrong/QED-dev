/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.Assembly

/-!
# The photon regulators in the photon-parameter form

A regulated photon is `1 / (k² + a²) - 1 / (k² + b²) = ∫₀^∞ (e^(-a² t) - e^(-b² t)) e^(-t k²) dt`.
If a polarization with two inner photons is the integral of a density over the two parameters `t`,
with these weights, then one integrable majorant of the density gives `PhotonLimit`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine

namespace QED.FourLoop.Nested

noncomputable section

/-- The weight of one inner photon with the regulators of `X`, in units of the electron mass. -/
def photonWeight (X : Params) (t : ℝ) : ℝ :=
  Real.exp (-(X.mγ ^ 2 / X.m ^ 2) * t) - Real.exp (-(X.Λ ^ 2 / X.m ^ 2) * t)

/-- The parameters of two inner photons. -/
abbrev quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- **The photon-parameter form at the fermion regulators of `X`**: `R` is the integral of the
density `B t s` with the two photon weights, `S` is the integral without the weights, and the
density is continuous in `s` and bounded by `C (1 + s) ^ r h(t)` with `r < 2` and `h` integrable. -/
def ParameterForm (R S : Params → ℝ → ℝ) (X : Params) : Prop :=
  ∃ (B : ℝ × ℝ → ℝ → ℝ) (h : ℝ × ℝ → ℝ) (C r : ℝ), r < 2 ∧ IntegrableOn h quadrant ∧
    (∀ s, 0 < s → AEStronglyMeasurable (fun t => B t s) (volume.restrict quadrant)) ∧
    (∀ᵐ t ∂volume.restrict quadrant, ContinuousOn (B t) (Ioi 0) ∧
      ∀ s, 0 < s → |B t s| ≤ C * (1 + s) ^ r * h t) ∧
    (∀ a b, 0 < a → a < X.m → X.m < b → ∀ s, 0 < s → R (withPhoton X a b) s =
      ∫ t in quadrant, photonWeight (withPhoton X a b) t.1 * photonWeight (withPhoton X a b) t.2 *
        B t s) ∧
    ∀ s, 0 < s → S X s = ∫ t in quadrant, B t s

variable {R S : Params → ℝ → ℝ} {X : Params} {a b : ℝ}

theorem photonWeight_mem (hm : 0 < X.m) (h0 : 0 < a) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    |photonWeight (withPhoton X a b) t| ≤ 1 := by
  have h : a ^ 2 / X.m ^ 2 ≤ b ^ 2 / X.m ^ 2 := by gcongr
  have h1 : Real.exp (-(b ^ 2 / X.m ^ 2) * t) ≤ Real.exp (-(a ^ 2 / X.m ^ 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(a ^ 2 / X.m ^ 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 < a ^ 2 / X.m ^ 2 := by positivity
                                nlinarith)
  have h3 := Real.exp_pos (-(b ^ 2 / X.m ^ 2) * t)
  change |Real.exp (-(a ^ 2 / X.m ^ 2) * t) - Real.exp (-(b ^ 2 / X.m ^ 2) * t)| ≤ 1
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem photonWeight_lim (hm : 0 < X.m) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ => photonWeight (withPhoton X p.1 p.2) t) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ => Real.exp (-(a ^ 2 / X.m ^ 2) * t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun a : ℝ => Real.exp (-(a ^ 2 / X.m ^ 2) * t) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun b : ℝ => Real.exp (-(b ^ 2 / X.m ^ 2) * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have := (((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const
      (pow_pos hm 2)).atTop_mul_const ht)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun b => ?_
    simp only [Function.comp_apply, neg_mul]
  have h := (h1.comp (tendsto_fst (g := (atTop : Filter ℝ)))).sub
    (h2.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))
  rw [sub_zero] at h
  exact h

/-- **The photon regulators from the photon-parameter form.** -/
theorem photonLimit_of_parameterForm (h : ∀ X, Regulated X → ParameterForm R S X) :
    PhotonLimit R S := by
  intro X hX
  obtain ⟨B, h, C, r, hr, hi, hB, hb, hR, hS⟩ := h X hX
  have hm := hX.hm
  have hQ : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  let w (a b : ℝ) (t : ℝ × ℝ) : ℝ :=
    photonWeight (withPhoton X a b) t.1 * photonWeight (withPhoton X a b) t.2
  have hw (a b : ℝ) : Continuous (w a b) := by
    unfold w photonWeight
    fun_prop
  have hmeas (a b s : ℝ) (hs : 0 < s) :
      AEStronglyMeasurable (fun t => w a b t * B t s) (volume.restrict quadrant) :=
    (hw a b).aestronglyMeasurable.mul (hB s hs)
  have hdom (a b : ℝ) (h0 : 0 < a) (h1 : a < X.m) (h2 : X.m < b) :
      ∀ᵐ t ∂volume.restrict quadrant, ∀ s, 0 < s → ‖w a b t * B t s‖ ≤ C * (1 + s) ^ r * h t := by
    filter_upwards [hb, ae_restrict_mem hQ] with t ht htQ s hs
    have hw1 : |w a b t| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (photonWeight_mem hm h0 (h1.trans h2).le htQ.1)
        (photonWeight_mem hm h0 (h1.trans h2).le htQ.2) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans (ht.2 s hs)
  refine ⟨C * ∫ t in quadrant, h t, r, hr, fun a b h0 h1 h2 => ⟨?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · suffices hc : ContinuousOn (fun s => ∫ t in quadrant, w a b t * B t s) (Ioi 0) from
      hc.congr fun s hs => hR a b h0 h1 h2 s hs
    intro s₀ hs₀
    have hs₀' : (0 : ℝ) < s₀ := hs₀
    refine continuousWithinAt_of_dominated (F := fun s t => w a b t * B t s)
      (bound := fun t => |C| * (1 + (s₀ + 1)) ^ max r 0 * |h t|) ?_ ?_ (hi.abs.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using hmeas a b s hs
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s₀))] with s (hs : 0 < s) hs1
      have hs1 : s ≤ s₀ + 1 := le_of_lt hs1
      filter_upwards [hdom a b h0 h1 h2] with t ht
      refine (ht s hs).trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < (1 + s) ^ r by positivity)]
      have : (1 + s) ^ r ≤ (1 + (s₀ + 1)) ^ max r 0 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _))
      gcongr
    · filter_upwards [hb] with t ht
      exact continuousWithinAt_const.mul (ht.1 s₀ hs₀)
  · rw [hR a b h0 h1 h2 s hs]
    have h := norm_integral_le_of_norm_le (f := fun t => w a b t * B t s)
      (hi.const_mul (C * (1 + s) ^ r)) (by
        filter_upwards [hdom a b h0 h1 h2] with t ht using ht s hs)
    rw [integral_const_mul] at h
    exact h.trans_eq (by ring)
  · rw [hS s hs]
    have hev := small_large hm
    refine Tendsto.congr' (hev.mono fun p hp => (hR _ _ hp.1 hp.2.1 hp.2.2 s hs).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (fun t => C * (1 + s) ^ r * h t) ?_ ?_
      (hi.const_mul _) ?_
    · exact Eventually.of_forall fun p => hmeas p.1 p.2 s hs
    · filter_upwards [hev] with p hp
      filter_upwards [hdom _ _ hp.1 hp.2.1 hp.2.2] with t ht using ht s hs
    · filter_upwards [ae_restrict_mem hQ] with t ht
      simpa using ((photonWeight_lim hm ht.1).mul (photonWeight_lim hm ht.2)).mul_const (B t s)

end

end QED.FourLoop.Nested

end
