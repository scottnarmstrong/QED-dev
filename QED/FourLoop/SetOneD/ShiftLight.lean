/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon condition of group I(d) at small spacelike momentum

The photon condition says that the polarization with a single closed loop vanishes at every
lightlike momentum. If moreover the component along a spacelike external momentum vanishes, then
the transverse component is smaller than the squared momentum near zero: `light_small`.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.Graded QED.PowerCounting
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Pair)
open QED.Numerical.Level QED.FourLoop.Shares
open QED.ChainProof.SetANestedAt (spVec dot_spVec)

namespace QED.FourLoop.QuenchedLoop.Rows

noncomputable section

variable {X : Params} {D : Ct}

/-- The prescription limit of the polarization with a single closed loop. -/
def limitAt (X : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  Shares.lightAt X (withPhotonShare D (quenchedShare X D)) QuenchedSel k μ ν

theorem limitAt_tendsto (hX : Physical X) (hD : lower X D) {k : Fin 4 → ℝ}
    (hk : 0 ≤ Minkowski.dot k k) (μ ν : Fin 4) :
    Tendsto (fun ε => quenchedPolarization X D ε k μ ν) (𝓝[>] 0) (𝓝 (limitAt X D k μ ν)) :=
  light_tendsto hX.toRegulated (DressedLoop.Nest.uniform_share hD _ _) (fun _ _ h => h.1)
    ((neg_neg_of_pos (sq_pos_of_pos (radius_pos hX.toRegulated))).trans_le hk) μ ν

/-- The limit is continuous along every line that starts at lightlike momentum. -/
theorem limitAt_line (hX : Physical X) (hD : lower X D) {k : Fin 4 → ℝ}
    (hk : Minkowski.dot k k = 0) (v : Fin 4 → ℝ) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ => limitAt X D (k + t • v) μ ν) (𝓝[>] 0) (𝓝 0) := by
  have hr := hX.toRegulated
  have hu : Uniform (flavors X) (withPhotonShare D (quenchedShare X D)) 2 :=
    DressedLoop.Nest.uniform_share hD _ _
  have hi : Irreducible QuenchedSel := fun _ _ h => h.1
  have h : -(lightRadius X) ^ 2 < Minkowski.dot (k + (0 : ℝ) • v) (k + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero, hk]
    exact neg_neg_of_pos (sq_pos_of_pos (radius_pos hr))
  have ht : Varies (fun t : ℝ => limitAt X D (k + t • v) μ ν)
      ((1 / Complex.I) * selectedD X (withPhotonShare D (quenchedShare X D)) 0 2 QuenchedSel 6
        (fun _ => ![]) (fun _ => ![]) (fun t : ℝ => ![k + t • v, -(k + t • v)]) ![] ![]
          ![μ, ν]) := by
    unfold limitAt Shares.lightAt
    refine Varies.scale _ (vary_selected QuenchedSel ?_)
    intro N κ C g hg hc
    exact vary0 hr (.of_one (hi C g hc) (by decide)) (light_sources hu (hi C g hc) hg)
      (photon_clear hr (hi C g hc) h) (Curve.linear k v).photon_path _ _ _
  have h0 : limitAt X D k μ ν = 0 :=
    tendsto_nhds_unique (limitAt_tendsto hX hD hk.ge μ ν)
      (((isQuenchedVPShareOnShell_iff hX hD _).mpr rfl).2 k hk μ ν)
  have := ht.analytic.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [zero_smul, add_zero, h0] using this

/-- The limit is a tensor built from the metric and the momentum. -/
theorem limitAt_form (hX : Physical X) (hD : lower X D) : ∃ A B : ℝ → ℂ,
    ∀ k : Fin 4 → ℝ, 0 ≤ Minkowski.dot k k → ∀ μ ν, limitAt X D k μ ν =
      A (Minkowski.dot k k) * (Minkowski.metric μ ν : ℂ) -
        B (Minkowski.dot k k) * (k μ : ℂ) * (k ν : ℂ) := by
  obtain ⟨U, hU⟩ := spectrumStatement X D hX hD
  have hf : 0 < ChainPilot.Dispersion.floor X := lt_min hX.hm (lt_min hX.hγ hX.hΛ)
  refine ⟨U.F 0, U.G 0, fun k hk μ ν => ?_⟩
  refine tendsto_nhds_unique (limitAt_tendsto hX hD hk μ ν) ?_
  have ha := U.metric.at_zero hf hk
  have hb := U.longitudinal.at_zero hf hk
  refine (((ha.mul_const (Minkowski.metric μ ν : ℂ)).sub
    ((hb.mul_const (k μ : ℂ)).mul_const (k ν : ℂ)))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  rw [hU ε hε.1 hε.2, ChainPilot.Dispersion.gap, Nat.sub_self, pow_zero, one_mul, Pair.tensor_apply]

/-- **The photon condition at small spacelike momentum.** If the real part of the component along
the external momentum vanishes near zero, then the real part of the transverse component divided by
the squared momentum tends to `0`. -/
theorem light_small (hX : Physical X) (hD : lower X D)
    (h : ∀ᶠ K : ℝ in 𝓝[>] 0, (limitAt X D (spVec K) 1 1).re = 0) :
    Tendsto (fun K : ℝ => (limitAt X D (spVec K) 2 2).re / K) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, B, hF⟩ := limitAt_form hX hD
  have hs (K : ℝ) (hK : 0 < K) (h1 : (limitAt X D (spVec K) 1 1).re = 0) :
      (limitAt X D (spVec K) 2 2).re / K = (B K).re := by
    have hq : ((√K : ℝ) : ℂ) * ((√K : ℝ) : ℂ) = K := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hK.le]
    have e : limitAt X D (spVec K) 2 2 = limitAt X D (spVec K) 1 1 + B K * (K : ℂ) := by
      rw [hF _ (by rw [dot_spVec hK.le]; exact hK.le), hF _ (by rw [dot_spVec hK.le]; exact hK.le),
        dot_spVec hK.le, ← hq]
      simp [spVec, Minkowski.metric]
      ring
    rw [e, Complex.add_re, h1, zero_add, Complex.re_mul_ofReal, mul_div_cancel_right₀ _ hK.ne']
  -- the off-diagonal component along a line that leaves the light cone
  let n : Fin 4 → ℝ := ![1, 1, 0, 0]
  let e : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hn : Minkowski.dot n n = 0 := by simp [Minkowski.dot_eq, n]
  have hl := limitAt_line hX hD hn e 0 1
  have hd (t : ℝ) : Minkowski.dot (n + t • e) (n + t • e) = 2 * t + t ^ 2 := by
    simp [Minkowski.dot_eq, n, e]; ring
  have hB : Tendsto (fun t : ℝ => B (2 * t + t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (-(1 + t : ℝ) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 (-(1 + 0 : ℝ) : ℂ)⁻¹) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine ContinuousAt.tendsto (x := (0 : ℝ)) (f := fun t : ℝ => (-(1 + t : ℝ) : ℂ)⁻¹) ?_
      refine ContinuousAt.inv₀ (by fun_prop) (by simp)
    have h2 := hl.mul h1
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hne : (-(1 + t : ℝ) : ℂ) ≠ 0 := by
      rw [neg_ne_zero, Complex.ofReal_ne_zero]; positivity
    rw [hF _ (by rw [hd]; positivity), hd, mul_inv_eq_iff_eq_mul₀ hne]
    simp [n, e, Minkowski.metric]
    ring
  have hr : Tendsto (fun K : ℝ => √(1 + K) - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun K : ℝ => √(1 + K) - 1) (𝓝 0) (𝓝 (√(1 + 0) - 1)) := by
        refine ContinuousAt.tendsto (x := (0 : ℝ)) (f := fun K : ℝ => √(1 + K) - 1) (by fun_prop)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with K (hK : 0 < K)
      have : 1 < √(1 + K) := by rw [Real.lt_sqrt zero_le_one]; linarith
      exact sub_pos.mpr this
  refine ((Complex.continuous_re.tendsto 0).comp (hB.comp hr)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h] with K (hK : 0 < K) h1
  rw [hs K hK h1, Function.comp_apply, Function.comp_apply]
  congr 2
  have := Real.sq_sqrt (show 0 ≤ 1 + K by positivity)
  linear_combination this

end

end QED.FourLoop.QuenchedLoop.Rows
end
