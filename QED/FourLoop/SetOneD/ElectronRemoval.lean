/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFrame
public import QED.FourLoop.SetOneD.ShiftValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The removal of the photon regulators

`frameStatement`: if the density of the polarization with a single closed loop has integrable
majorants in all parameters, then the photon regulators can be removed under the integral over all
parameters. The existence of such majorants is a hypothesis.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Euclid (pairWeight)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

theorem allParams_measure (n : ℕ) : (volume.restrict (allParams n) :
    Measure ((ℝ × ℝ) × (Fin n → ℝ))) =
      (volume.restrict quadrant).prod (volume.restrict (posT n)) := by
  rw [allParams, Measure.volume_eq_prod, Measure.prod_restrict]

theorem measurableSet_quadrant : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

theorem measurableSet_allParams (n : ℕ) : MeasurableSet (allParams n) :=
  measurableSet_quadrant.prod (measurableSet_posT n)

theorem pairWeight_le {X : Params} {a b : ℝ} (hm : 0 < X.m) (h0 : 0 < a) (hab : a ≤ b) {t : ℝ × ℝ}
    (ht : t ∈ quadrant) : |pairWeight (withPhoton X a b) t| ≤ 1 := by
  rw [pairWeight, abs_mul]
  exact (mul_le_mul (photonWeight_mem hm h0 hab ht.1) (photonWeight_mem hm h0 hab ht.2)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem pairWeight_cont (X : Params) : Continuous (pairWeight X) := by
  unfold pairWeight photonWeight
  fun_prop

theorem pairWeight_lim {X : Params} (hm : 0 < X.m) {t : ℝ × ℝ} (ht : t ∈ quadrant) :
    Tendsto (fun p : ℝ × ℝ => pairWeight (withPhoton X p.1 p.2) t) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have h := (photonWeight_lim hm ht.1).mul (photonWeight_lim hm ht.2)
  rw [one_mul] at h
  exact h

section Dominated

variable {ι : Type} [Fintype ι] {m : ι → ℕ} {B : ℝ × ℝ → ℝ → ℝ}
  {F : (i : ι) → ℝ → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ}
  {G : (i : ι) → (ℝ × ℝ) × (Fin (m i) → ℝ) → ℝ} {C r s : ℝ}

theorem Dominated.integrable (h : Dominated B F G C r) (hs : 0 < s) (i : ι) :
    IntegrableOn (F i s) (allParams (m i)) :=
  ((h.major i).const_mul (C * (1 + s) ^ r)).mono' (h.meas i s hs).aestronglyMeasurable (by
    filter_upwards [h.bound i] with p hp using hp s hs)

/-- A bounded factor in the photon parameters. -/
theorem Dominated.weighted (h : Dominated B F G C r) (hs : 0 < s) {w : ℝ × ℝ → ℝ}
    (hw : Continuous w) (h1 : ∀ t ∈ quadrant, |w t| ≤ 1) (i : ι) :
    IntegrableOn (fun p => w p.1 * F i s p) (allParams (m i)) := by
  refine (h.integrable hs i).norm.mono'
    ((hw.comp continuous_fst).measurable.mul (h.meas i s hs)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_allParams (m i))] with p hp
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 _ hp.1)

/-- **One integral over all parameters.** -/
theorem Dominated.fubini (h : Dominated B F G C r) (hs : 0 < s) {w : ℝ × ℝ → ℝ}
    (hw : Continuous w) (h1 : ∀ t ∈ quadrant, |w t| ≤ 1) :
    ∫ t in quadrant, w t * B t s = ∑ i, ∫ p in allParams (m i), w p.1 * F i s p := by
  have hi (i) := h.weighted hs hw h1 i
  simp only [IntegrableOn, allParams_measure] at hi
  have e (i) : ∫ p in allParams (m i), w p.1 * F i s p =
      ∫ t in quadrant, w t * ∫ α in posT (m i), F i s (t, α) := by
    rw [allParams_measure, integral_prod _ (hi i)]
    simp only [integral_const_mul]
  have hj (i) : Integrable (fun t => w t * ∫ α in posT (m i), F i s (t, α))
      (volume.restrict quadrant) := by
    have := (hi i).integral_prod_left
    simpa only [integral_const_mul] using this
  simp only [e]
  rw [← integral_finsetSum _ fun i _ => hj i]
  refine integral_congr_ae ?_
  filter_upwards [h.density] with t ht
  rw [ht s hs, Finset.mul_sum]

/-- The majorant in the photon parameters. -/
theorem Dominated.sections (h : Dominated B F G C r) :
    IntegrableOn (fun t => ∑ i, ∫ α in posT (m i), G i (t, α)) quadrant ∧
      ∀ᵐ t ∂volume.restrict quadrant, ContinuousOn (B t) (Ioi 0) ∧
        ∀ s, 0 < s → |B t s| ≤ C * (1 + s) ^ r * ∑ i, ∫ α in posT (m i), G i (t, α) := by
  have hG (i) := h.major i
  have hb (i) := h.bound i
  have hc (i) := h.cont i
  simp only [IntegrableOn, allParams_measure] at hG hb hc
  refine ⟨integrable_finsetSum _ fun i _ => (hG i).integral_prod_left, ?_⟩
  have aG : ∀ᵐ t ∂volume.restrict quadrant, ∀ i, IntegrableOn (fun α => G i (t, α)) (posT (m i)) :=
    ae_all_iff.mpr fun i => (hG i).prod_right_ae
  have ab : ∀ᵐ t ∂volume.restrict quadrant, ∀ i, ∀ᵐ α ∂volume.restrict (posT (m i)), ∀ s, 0 < s →
      |F i s (t, α)| ≤ C * (1 + s) ^ r * G i (t, α) :=
    ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (hb i)
  have ac : ∀ᵐ t ∂volume.restrict quadrant, ∀ i, ∀ᵐ α ∂volume.restrict (posT (m i)),
      ContinuousOn (fun s => F i s (t, α)) (Ioi 0) :=
    ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (hc i)
  filter_upwards [aG, ab, ac, h.density] with t tG tb tc td
  have meas (i) {s : ℝ} (hs : 0 < s) : AEStronglyMeasurable (fun α => F i s (t, α))
      (volume.restrict (posT (m i))) :=
    ((h.meas i s hs).comp measurable_prodMk_left).aestronglyMeasurable
  constructor
  · refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => ?_) fun s hs => td s hs
    intro s₀ (hs₀ : 0 < s₀)
    refine continuousWithinAt_of_dominated
      (bound := fun α => |C| * (1 + (s₀ + 1)) ^ max r 0 * |G i (t, α)|) ?_ ?_
      ((tG i).abs.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using meas i hs
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s₀))] with s (hs : 0 < s) hs1
      have hs1 : s ≤ s₀ + 1 := le_of_lt hs1
      filter_upwards [tb i] with α hα
      refine (hα s hs).trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < (1 + s) ^ r by positivity)]
      have : (1 + s) ^ r ≤ (1 + (s₀ + 1)) ^ max r 0 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _))
      gcongr
    · filter_upwards [tc i] with α hα using hα s₀ hs₀
  · intro s hs
    rw [td s hs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun α => F i s (t, α)) ((tG i).const_mul _) ?_
    filter_upwards [tb i] with α hα using hα s hs

/-- **The limit without photon regulators.** -/
theorem Dominated.limit (h : Dominated B F G C r) {X : Params} (hm : 0 < X.m) (hs : 0 < s)
    (i : ι) : Tendsto (fun p : ℝ × ℝ => ∫ x in allParams (m i),
      pairWeight (withPhoton X p.1 p.2) x.1 * F i s x) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (∫ x in allParams (m i), F i s x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F i s x‖) ?_ ?_
    (h.integrable hs i).norm ?_
  · exact Eventually.of_forall fun p => (((pairWeight_cont _).comp continuous_fst).measurable.mul
      (h.meas i s hs)).aestronglyMeasurable
  · filter_upwards [small_large hm] with p hp
    filter_upwards [ae_restrict_mem (measurableSet_allParams (m i))] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pairWeight_le hm hp.1 (hp.2.1.trans hp.2.2).le hx.1)
  · filter_upwards [ae_restrict_mem (measurableSet_allParams (m i))] with x hx
    simpa using (pairWeight_lim hm hx.1).mul_const (F i s x)

end Dominated

/-- **From majorants to the polarization without photon regulators.** -/
theorem frameStatement : FrameStatement := by
  intro X hX ι _ m F G C r h
  have hm := hX.hm
  have reg (a b : ℝ) (h0 : 0 < a) (h1 : a < X.m) (h2 : X.m < b) (s : ℝ) (hs : 0 < s) :
      regulatedPol (withPhoton X a b) s =
        ∫ t in quadrant, pairWeight (withPhoton X a b) t * loopDensity X t s :=
    (Euclid.euclideanForm X hX a b h0 h1 h2 s hs).2
  have w1 (a b : ℝ) (h0 : 0 < a) (h1 : a < X.m) (h2 : X.m < b) :
      ∀ t ∈ quadrant, |pairWeight (withPhoton X a b) t| ≤ 1 :=
    fun t ht => pairWeight_le hm h0 (h1.trans h2).le ht
  have one (a b : ℝ) (h0 : 0 < a) (h1 : a < X.m) (h2 : X.m < b) (s : ℝ) (hs : 0 < s) :
      regulatedPol (withPhoton X a b) s =
        ∑ i, ∫ p in allParams (m i), pairWeight (withPhoton X a b) p.1 * F i s p := by
    rw [reg a b h0 h1 h2 s hs]
    exact h.fubini hs (pairWeight_cont _) (w1 a b h0 h1 h2)
  have lim (s : ℝ) (hs : 0 < s) : Tendsto (fun p : ℝ × ℝ => regulatedPol (withPhoton X p.1 p.2) s)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∑ i, ∫ p in allParams (m i), F i s p)) := by
    refine (tendsto_finsetSum _ fun i _ => h.limit hm hs i).congr' ?_
    filter_upwards [small_large hm] with p hp
    exact (one _ _ hp.1 hp.2.1 hp.2.2 s hs).symm
  have dec (s : ℝ) (hs : 0 < s) : decoupledPol X s = ∑ i, ∫ p in allParams (m i), F i s p :=
    (lim s hs).limUnder_eq
  refine ⟨fun a b h0 h1 h2 s hs =>
    ⟨fun i => h.weighted hs (pairWeight_cont _) (w1 a b h0 h1 h2) i, one a b h0 h1 h2 s hs⟩,
    fun s hs => ⟨fun i => h.integrable hs i, lim s hs, dec s hs⟩, ?_⟩
  obtain ⟨hi, hb⟩ := h.sections
  refine ⟨loopDensity X, _, C, r, h.power, hi, fun s hs => ?_, hb,
    fun a b h0 h1 h2 s hs => reg a b h0 h1 h2 s hs, fun s hs => ?_⟩
  · have hF (i) := h.integrable hs i
    simp only [IntegrableOn, allParams_measure] at hF
    have hS : Integrable (fun t => ∑ i, ∫ α in posT (m i), F i s (t, α))
        (volume.restrict quadrant) :=
      integrable_finsetSum _ fun i _ => (hF i).integral_prod_left
    refine hS.aestronglyMeasurable.congr ?_
    filter_upwards [h.density] with t ht using (ht s hs).symm
  · rw [dec s hs]
    have := h.fubini hs (w := fun _ => 1) continuous_const (by simp)
    simpa only [one_mul] using this.symm

end

end QED.FourLoop.QuenchedLoop.Electron
end
