/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.FlowRotation
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The extension to tilted energies is determined by the real values

A function that is holomorphic on the closed rectangle of tilts and vanishes on its real edge
vanishes at every tilt. So the integrand at tilted energies does not depend on the way in which the
real integrand is extended.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

open Complex QED.PowerCounting QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop QED.TwoLoop

/-- The four quarter turns of a function about a point: if the function vanishes on the bottom edge
of a square and is holomorphic on it, then it vanishes at the centre. -/
theorem centre_zero {g : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hd : ∀ w : ℂ, |w.re| ≤ η → |w.im| ≤ η → DifferentiableAt ℂ g w)
    (h0 : ∀ w : ℂ, |w.re| ≤ η → w.im = -η → g w = 0) : g 0 = 0 := by
  set F : ℂ → ℂ := fun w => g w * g (I * w) * (g (-w) * g (-I * w))
  set U : Set ℂ := Set.Ioo (-η) η ×ℂ Set.Ioo (-η) η
  have hcl : closure U = Set.Icc (-η) η ×ℂ Set.Icc (-η) η := by
    rw [closure_reProdIm, closure_Ioo (by linarith)]
  have mem {w : ℂ} (hw : w ∈ closure U) : |w.re| ≤ η ∧ |w.im| ≤ η := by
    rw [hcl] at hw
    exact ⟨abs_le.2 hw.1, abs_le.2 hw.2⟩
  have hF : DifferentiableOn ℂ F (closure U) := fun w hw => by
    obtain ⟨h1, h2⟩ := mem hw
    have d1 := hd w h1 h2
    have d2 : DifferentiableAt ℂ (fun w => g (I * w)) w :=
      (hd (I * w) (by simpa using h2) (by simpa using h1)).comp w (by fun_prop)
    have d3 : DifferentiableAt ℂ (fun w => g (-w)) w :=
      (hd (-w) (by simpa using h1) (by simpa using h2)).comp w (by fun_prop)
    have d4 : DifferentiableAt ℂ (fun w => g (-I * w)) w :=
      (hd (-I * w) (by simpa using h2) (by simpa using h1)).comp w (by fun_prop)
    exact ((d1.mul d2).mul (d3.mul d4)).differentiableWithinAt
  have hb : Bornology.IsBounded U := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have ho : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hz : (0 : ℂ) ∈ U := ⟨by simpa using hη, by simpa using hη⟩
  have hf : ∀ w ∈ frontier U, ‖F w‖ ≤ 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := mem hw.1
    have h3 : w ∉ U := by
      have := hw.2
      rwa [ho.interior_eq] at this
    have h4 : w.im = -η ∨ w.re = -η ∨ w.im = η ∨ w.re = η := by
      by_contra hn
      simp only [not_or] at hn
      rw [abs_le] at h1 h2
      exact h3 ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm hn.2.1), lt_of_le_of_ne h1.2 hn.2.2.2⟩,
        ⟨lt_of_le_of_ne h2.1 (Ne.symm hn.1), lt_of_le_of_ne h2.2 hn.2.2.1⟩⟩
    refine le_of_eq (norm_eq_zero.2 ?_)
    rcases h4 with h | h | h | h
    · simp [F, h0 w h1 h]
    · simp [F, h0 (I * w) (by simpa using h2) (by simpa using h)]
    · simp [F, h0 (-w) (by simpa using h1) (by simpa using h)]
    · have := h0 (-I * w) (by simpa using h2) (by simpa using h)
      simp [F] at this ⊢
      simp [this]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hF.diffContOnCl hf (subset_closure hz)
  have h' : F 0 = 0 := norm_le_zero_iff.1 h
  simpa [F] using h'

/-- **Uniqueness from the real edge** of the rectangle of tilts. -/
theorem edge {g : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hd : ∀ z ∈ rotRect s, DifferentiableAt ℂ g z)
    (h0 : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → g x = 0) : g (1 + s * I) = 0 := by
  set U : Set ℂ := Set.Ioo (1 / 2) 2 ×ℂ Set.Ioo 0 s
  have hU : U ⊆ rotRect s := fun z hz => ⟨hz.1.1.le, hz.1.2.le, hz.2.1.le, hz.2.2.le⟩
  have ho : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have low (z : ℂ) (h1 : 1 / 2 ≤ z.re - z.im) (h2 : z.re + z.im ≤ 2) (h3 : 0 < z.im)
      (h4 : 2 * z.im ≤ s) : g z = 0 := by
    have h := centre_zero (g := fun w => g (z + w)) h3 (fun w hr hi => ?_) (fun w hr hi => ?_)
    · simpa using h
    · rw [abs_le] at hr hi
      refine (hd (z + w) ⟨?_, ?_, ?_, ?_⟩).comp w (by fun_prop) <;>
        simp only [add_re, add_im] <;> linarith
    · rw [abs_le] at hr
      have e : z + w = ((z.re + w.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hi]
      show g (z + w) = 0
      rw [e]
      exact h0 _ (by linarith) (by linarith)
  have han : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd z (hU hz)).differentiableWithinAt) ho
  have hpre : IsPreconnected U :=
    (((convex_Ioo (1 / 2 : ℝ) 2).linear_preimage reLm).inter
      ((convex_Ioo 0 s).linear_preimage imLm)).isPreconnected
  set η := min (s / 4) (1 / 8)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ s / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 8 := min_le_right _ _
  set z₀ : ℂ := ⟨1, η⟩
  have hz₀ : z₀ ∈ U := ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, ⟨hη, by simp only [z₀]; linarith⟩⟩
  have hev : g =ᶠ[𝓝 z₀] 0 := by
    have : {z : ℂ | 1 / 2 < z.re - z.im ∧ z.re + z.im < 2 ∧ 0 < z.im ∧ 2 * z.im < s} ∈ 𝓝 z₀ := by
      refine IsOpen.mem_nhds ?_ ⟨?_, ?_, hη, ?_⟩
      · have c1 : Continuous fun z : ℂ => z.re - z.im := continuous_re.sub continuous_im
        have c2 : Continuous fun z : ℂ => z.re + z.im := continuous_re.add continuous_im
        exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c2 continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter
            (isOpen_lt (continuous_const.mul continuous_im) continuous_const)))
      all_goals simp only [z₀]; linarith
    filter_upwards [this] with z hz
    exact low z hz.1.le hz.2.1.le hz.2.2.1 hz.2.2.2.le
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz₀ hev
  have hc : ContinuousAt g (1 + s * I) :=
    (hd _ (one_add_mem_rotRect hs.le le_rfl)).continuousAt
  have hmem : (1 + s * I : ℂ) ∈ closure U := by
    rw [closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo hs.ne]
    refine ⟨?_, ?_⟩ <;> simp [hs.le]
    norm_num
  have := mem_closure_iff_nhdsWithin_neBot.1 hmem
  exact tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hzero hz).symm))

variable {L : ℕ} {s : ℝ}

theorem tilt_real (x : ℝ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    tilt (x : ℂ) τ v = fun i => cv (Fin.cons (x * τ i) (v i) : Fin 4 → ℝ) := by
  have h := tilt_smul 1 τ v x
  rw [mul_one] at h
  rw [← h, tilt_one]
  rfl

/-- **The contour formula holds with every extension** that is holomorphic in the tilt. -/
theorem eval {f : Loops L → ℂ} (h : Rotates s f) (hs : 0 < s) {G : CLoops L → ℂ}
    (hr : ∀ ℓ : Loops L, G (fun i => cv (ℓ i)) = f ℓ)
    (hd : ∀ v τ, ∀ z ∈ rotRect s, DifferentiableAt ℂ G (tilt z τ v)) :
    Integrable (fun ℓ => G (tilted s ℓ)) ∧
      jointEnergyFirstIntegral L f = (1 + (s : ℂ) * I) ^ L * ∫ ℓ, G (tilted s ℓ) := by
  obtain ⟨-, G₀, hr₀, hd₀, hi, hv⟩ := h
  have e (ℓ : Loops L) : G (tilted s ℓ) = G₀ (tilted s ℓ) := by
    refine sub_eq_zero.1 (edge
      (g := fun z => G (tilt z (fun i => ℓ i 0) (fun i => Fin.tail (ℓ i))) -
        G₀ (tilt z (fun i => ℓ i 0) (fun i => Fin.tail (ℓ i)))) hs (fun z hz => ?_) fun x _ _ => ?_)
    · exact ((hd _ _ z hz).comp z (differentiableAt_tilt _ _ z)).sub
        ((hd₀ _ _ z hz).comp z (differentiableAt_tilt _ _ z))
    · simp only [tilt_real, hr, hr₀, sub_self]
  simp only [e]
  exact ⟨hi, hv⟩

end QED.FourLoop.DressedLoop.Nest

end
