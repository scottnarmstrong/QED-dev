/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Angular
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating the diagonal angular moments

The numerator consists of powers of the sum of the two angular logarithms.
For powers through two, the semicircular weight gives a continuous density
on the closed angular interval.
-/

public section

open Set Real Complex MeasureTheory Filter Topology

namespace QED.ThreeLoopD

/-- The diagonal angular logarithm. -/
@[expose] noncomputable def i5C2AngLog (k z : ℝ) : ℂ :=
  Complex.log (i5Dk k z) + (Real.log (1 - z ^ 2) : ℂ)

/-- Angular density with logarithm degree `n` and denominator degree `m`. -/
@[expose] noncomputable def i5C2AngDensity (k : ℝ) (n m : ℕ) (z : ℝ) : ℂ :=
  ((√(1 - z ^ 2) : ℝ) : ℂ) * i5C2AngLog k z ^ n / i5Dk k z ^ m

/-- Integral of the diagonal angular density. -/
@[expose] noncomputable def i5C2AngularPower (k : ℝ) (n m : ℕ) : ℂ :=
  ∫ z in Ioo (-1 : ℝ) 1, i5C2AngDensity k n m z

private theorem i5C2_continuous_sqLog_power :
    Continuous fun z : ℝ => √(1 - z ^ 2) * Real.log (1 - z ^ 2) ^ 2 := by
  have he (u : ℝ) : √u * Real.log u ^ 2 =
      16 * (√(√u) * Real.log (√(√u))) ^ 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [Real.log_sqrt (Real.sqrt_nonneg u), Real.log_sqrt hu, mul_pow,
        Real.sq_sqrt (Real.sqrt_nonneg u)]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, Real.sqrt_zero]
      ring
  simp_rw [he]
  exact ((Real.continuous_mul_log.comp (by fun_prop :
    Continuous fun z : ℝ => √(√(1 - z ^ 2)))).pow 2).const_mul 16

private theorem continuousOn_i5C2AngDensity {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, p.1 ^ 2 < 1) (n m : ℕ) (hn : n ≤ 2) :
    ContinuousOn (fun p => i5C2AngDensity p.1 n m p.2) K := by
  let S : ℝ × ℝ → ℂ := fun p => ((√(1 - p.2 ^ 2) : ℝ) : ℂ)
  let L : ℝ × ℝ → ℂ := fun p => (Real.log (1 - p.2 ^ 2) : ℂ)
  let D : ℝ × ℝ → ℂ := fun p => i5Dk p.1 p.2
  have cD : Continuous D := by unfold D i5Dk; fun_prop
  have cZ : ∀ p ∈ K, D p ≠ 0 := fun p hp => i5Dk_ne_zero (hK p hp) p.2
  have cH : ContinuousOn (fun p => Complex.log (D p)) K :=
    cD.continuousOn.clog fun p hp => mem_slitPlane_iff.mpr (Or.inl (by
      rw [show (D p).re = 1 - p.1 ^ 2 from re_i5Dk _ _]
      exact sub_pos.mpr (hK p hp)))
  have cS : Continuous S := by unfold S; fun_prop
  have cSL : Continuous (fun p => S p * L p) := by
    have h := (Complex.continuous_ofReal.comp continuous_i5SqLog).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    simpa only [S, L, Function.comp_def, Complex.ofReal_mul] using h
  have cSL2 : Continuous (fun p => S p * L p ^ 2) := by
    have h := (Complex.continuous_ofReal.comp i5C2_continuous_sqLog_power).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    simpa only [S, L, Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow] using h
  have he : ∀ p, i5C2AngDensity p.1 n m p.2 = S p * (Complex.log (D p) + L p) ^ n / D p ^ m :=
    fun _ => rfl
  simp_rw [he]
  apply ContinuousOn.div _ (cD.continuousOn.pow _) (fun p hp => pow_ne_zero _ (cZ p hp))
  have hs : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hs with rfl | rfl | rfl
  · simpa only [pow_zero, mul_one] using cS.continuousOn
  · simp only [pow_one, mul_add]
    exact (cS.continuousOn.mul cH).add cSL.continuousOn
  · have hh (p : ℝ × ℝ) : S p * (Complex.log (D p) + L p) ^ 2 =
        S p * Complex.log (D p) ^ 2 + 2 * Complex.log (D p) * (S p * L p) + S p * L p ^ 2 := by
      ring
    simp_rw [hh]
    exact ((cS.continuousOn.mul (cH.pow 2)).add
      ((continuousOn_const.mul cH).mul cSL.continuousOn)).add cSL2.continuousOn

theorem i5C2AngDensity_continuous {k : ℝ} (hk : k ^ 2 < 1) (n m : ℕ) (hn : n ≤ 2) :
    Continuous (i5C2AngDensity k n m) := by
  let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 < 1}
  let f (p : ℝ × ℝ) := i5C2AngDensity p.1 n m p.2
  let g (z : ℝ) := (k, z)
  have hc : ContinuousOn f K := continuousOn_i5C2AngDensity (K := K) (fun _ hp => hp) n m hn
  have hh : Continuous g := by unfold g; fun_prop
  have hK (z : ℝ) : g z ∈ K := hk
  change Continuous (f ∘ g)
  exact hc.comp_continuous hh hK

theorem integrableOn_i5C2AngDensity {k : ℝ} (hk : k ^ 2 < 1) (n m : ℕ) (hn : n ≤ 2) :
    IntegrableOn (i5C2AngDensity k n m) (Ioo (-1 : ℝ) 1) :=
  (i5C2AngDensity_continuous hk n m hn).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Derivative of the angular moment assembled from adjacent powers. -/
@[expose] noncomputable def i5C2AngularPowerD (k : ℝ) (n m : ℕ) : ℂ :=
  ((n : ℂ) * (i5C2AngularPower k (n - 1) m -
     (1 + (k : ℂ) ^ 2) * i5C2AngularPower k (n - 1) (m + 1)) -
    (m : ℂ) * (i5C2AngularPower k n m -
     (1 + (k : ℂ) ^ 2) * i5C2AngularPower k n (m + 1))) / (k : ℂ)

private noncomputable def i5C2AngDensityD (k : ℝ) (n m : ℕ) (z : ℝ) : ℂ :=
  ((n : ℂ) * (i5C2AngDensity k (n - 1) m z -
     (1 + (k : ℂ) ^ 2) * i5C2AngDensity k (n - 1) (m + 1) z) -
    (m : ℂ) * (i5C2AngDensity k n m z -
     (1 + (k : ℂ) ^ 2) * i5C2AngDensity k n (m + 1) z)) / (k : ℂ)

private theorem hasDerivAt_i5C2AngDensity_param {k : ℝ} (hk : k ∈ Ioo 0 1)
    (n m : ℕ) (z : ℝ) :
    HasDerivAt (fun x => i5C2AngDensity x n m z) (i5C2AngDensityD k n m z) k := by
  have hk0 := hk.1
  have hk1 := hk.2
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk0.ne'
  have hD := hasDerivAt_i5Dk k z
  have hd0 := i5Dk_ne_zero hk2 z
  have hslit : i5Dk k z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    exact Or.inl (by rw [re_i5Dk]; linarith)
  have he : -2 * (k : ℂ) - 2 * ((z : ℂ) * I) =
      (i5Dk k z - (1 + (k : ℂ) ^ 2)) / (k : ℂ) := by
    rw [i5Dk_eq]
    field_simp
    ring
  rw [he] at hD
  have hL : HasDerivAt (fun x => i5C2AngLog x z)
      ((i5Dk k z - (1 + (k : ℂ) ^ 2)) / (k : ℂ) / i5Dk k z) k :=
    (hD.clog_real hslit).add_const _
  have hDinv := hD.fun_inv hd0
  have h := (((hL.fun_pow n).mul (hDinv.fun_pow m)).const_mul ((√(1 - z ^ 2) : ℝ) : ℂ))
  have hf : (fun x => i5C2AngDensity x n m z) =
      fun x => ((√(1 - z ^ 2) : ℝ) : ℂ) * (i5C2AngLog x z ^ n * (i5Dk x z)⁻¹ ^ m) := by
    funext x
    rw [i5C2AngDensity, inv_pow, div_eq_mul_inv, mul_assoc]
  rw [hf]
  apply h.congr_deriv
  unfold i5C2AngDensityD i5C2AngDensity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, pow_zero, zero_mul, mul_zero, add_zero, div_one, sub_zero]
    field_simp
    ring
  · have hmp : (i5Dk k z)⁻¹ ^ (m - 1) =
        (i5Dk k z)⁻¹ ^ m * i5Dk k z := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      simp only [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    simp only [hmp, inv_pow, pow_succ]
    field_simp
    ring

private theorem continuousOn_i5C2AngDensityD {r b : ℝ} (hr : 0 < r) (hb : b < 1)
    (n m : ℕ) (hn : n ≤ 2) :
    ContinuousOn (fun p : ℝ × ℝ => i5C2AngDensityD p.1 n m p.2)
      (Icc r b ×ˢ Icc (-1 : ℝ) 1) := by
  let K := Icc r b ×ˢ Icc (-1 : ℝ) 1
  have hK (p : ℝ × ℝ) (hp : p ∈ K) : p.1 ^ 2 < 1 := by
    have hl := hr.trans_le hp.1.1
    have hu := hp.1.2.trans_lt hb
    nlinarith
  have hC : ContinuousOn (fun p : ℝ × ℝ => 1 + (p.1 : ℂ) ^ 2) K := by fun_prop
  have hc (j l : ℕ) (hj : j ≤ 2) :=
    continuousOn_i5C2AngDensity hK j l hj
  have hn' : n - 1 ≤ 2 := by omega
  unfold i5C2AngDensityD
  refine ContinuousOn.div ?_ (by fun_prop) fun p hp => ?_
  · exact (continuousOn_const.mul ((hc _ _ hn').sub (hC.mul (hc _ _ hn')))).sub
      (continuousOn_const.mul ((hc _ _ hn).sub (hC.mul (hc _ _ hn))))
  · exact ofReal_ne_zero.mpr (hr.trans_le hp.1.1).ne'

private theorem integral_i5C2AngDensityD {k : ℝ} (hk : k ^ 2 < 1) (n m : ℕ) (hn : n ≤ 2) :
    (∫ z in Ioo (-1 : ℝ) 1, i5C2AngDensityD k n m z) = i5C2AngularPowerD k n m := by
  have hn' : n - 1 ≤ 2 := by omega
  have h (j l : ℕ) (hj : j ≤ 2) := integrableOn_i5C2AngDensity hk j l hj
  let c : ℂ := 1 + (k : ℂ) ^ 2
  have i0 : IntegrableOn (fun z => i5C2AngDensity k (n - 1) m z -
      c * i5C2AngDensity k (n - 1) (m + 1) z) (Ioo (-1 : ℝ) 1) :=
    (h _ _ hn').sub ((h _ _ hn').const_mul c)
  have i1 : IntegrableOn (fun z => i5C2AngDensity k n m z -
      c * i5C2AngDensity k n (m + 1) z) (Ioo (-1 : ℝ) 1) :=
    (h _ _ hn).sub ((h _ _ hn).const_mul c)
  have hsum := integral_sub (i0.const_mul (n : ℂ)) (i1.const_mul (m : ℂ))
  have h0 := integral_sub (h (n - 1) m hn') ((h (n - 1) (m + 1) hn').const_mul c)
  have h1 := integral_sub (h n m hn) ((h n (m + 1) hn).const_mul c)
  unfold i5C2AngDensityD i5C2AngularPowerD i5C2AngularPower
  change (∫ z in Ioo (-1 : ℝ) 1, ((n : ℂ) * (i5C2AngDensity k (n-1) m z -
    c * i5C2AngDensity k (n-1) (m+1) z) - (m : ℂ) * (i5C2AngDensity k n m z -
    c * i5C2AngDensity k n (m+1) z)) / (k : ℂ)) = _
  rw [integral_div, hsum, integral_const_mul, integral_const_mul, h0, h1,
    integral_const_mul, integral_const_mul]

theorem hasDerivAt_i5C2AngularPower {k : ℝ} (hk : k ∈ Ioo 0 1) (n m : ℕ) (hn : n ≤ 2) :
    HasDerivAt (fun x => i5C2AngularPower x n m) (i5C2AngularPowerD k n m) k := by
  obtain ⟨r, hr, hrk⟩ := exists_between hk.1
  obtain ⟨b, hkb, hb⟩ := exists_between hk.2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_i5C2AngDensityD hr hb n m hn)
  let μ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hkI (x : ℝ) (hx : x ∈ Icc r b) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hr.trans_le hx.1, hx.2.trans_lt hb⟩
  have hk2 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hmeas : ∀ᶠ x in 𝓝 k, AEStronglyMeasurable (i5C2AngDensity x n m) μ := by
    filter_upwards [Icc_mem_nhds hrk hkb] with x hx using
      (integrableOn_i5C2AngDensity (hk2 x (hkI x hx)) n m hn).aestronglyMeasurable
  have hz : MapsTo (fun z : ℝ => (k, z)) (Ioo (-1 : ℝ) 1)
      (Icc r b ×ˢ Icc (-1 : ℝ) 1) :=
    fun z hz => ⟨⟨hrk.le, hkb.le⟩, Ioo_subset_Icc_self hz⟩
  have hcz : Continuous (fun z : ℝ => (k, z)) := by fun_prop
  let F (p : ℝ × ℝ) := i5C2AngDensityD p.1 n m p.2
  have hc : ContinuousOn (i5C2AngDensityD k n m) (Ioo (-1 : ℝ) 1) := by
    change ContinuousOn (F ∘ fun z => (k, z)) _
    exact (continuousOn_i5C2AngDensityD hr hb n m hn).comp hcz.continuousOn hz
  have hkM : AEStronglyMeasurable (i5C2AngDensityD k n m) μ :=
    hc.aestronglyMeasurable measurableSet_Ioo
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Icc r b) (F := fun x => i5C2AngDensity x n m)
    (F' := fun x => i5C2AngDensityD x n m) (Icc_mem_nhds hrk hkb)
    hmeas (integrableOn_i5C2AngDensity (hk2 k hk) n m hn) hkM
    ((ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun z hz x hx =>
      hB (x, z) ⟨hx, Ioo_subset_Icc_self hz⟩)
    (integrable_const B)
    ((ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun z _ x hx =>
      hasDerivAt_i5C2AngDensity_param (hkI x hx) n m z)
  have h' := h.2
  rw [integral_i5C2AngDensityD (hk2 k hk) n m hn] at h'
  exact h'

private theorem continuousAt_i5C2AngDensity_param_zero (n m : ℕ) (hn : n ≤ 2) (z : ℝ) :
    ContinuousAt (fun x => i5C2AngDensity x n m z) 0 := by
  let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 < 1}
  let f (p : ℝ × ℝ) := i5C2AngDensity p.1 n m p.2
  let g (x : ℝ) := (x, z)
  have hc : ContinuousOn f K := continuousOn_i5C2AngDensity (K := K) (fun _ hp => hp) n m hn
  have hh : Continuous g := by unfold g; fun_prop
  have hK : IsOpen K := isOpen_lt (by fun_prop) continuous_const
  have hmem : g 0 ∈ K := by change (0 : ℝ) ^ 2 < 1; norm_num
  change ContinuousAt (f ∘ g) 0
  exact (hc.continuousAt (hK.mem_nhds hmem)).comp hh.continuousAt

private theorem i5C2_sq_lt_one_of_mem_half {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    x ^ 2 < 1 := by
  have hl := hx.1
  have hu := hx.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem continuousAt_i5C2AngularPower_zero (n m : ℕ) (hn : n ≤ 2) :
    ContinuousAt (fun k => i5C2AngularPower k n m) 0 := by
  let K := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1
  have hc := continuousOn_i5C2AngDensity (K := K)
    (fun _ hp => i5C2_sq_lt_one_of_mem_half hp.1) n m hn
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let μ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hloc : Icc (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hM : ∀ᶠ x in 𝓝 (0 : ℝ), AEStronglyMeasurable (i5C2AngDensity x n m) μ := by
    filter_upwards [hloc] with x hx using
      (integrableOn_i5C2AngDensity (i5C2_sq_lt_one_of_mem_half hx) n m hn).aestronglyMeasurable
  have hb : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ᵐ z ∂μ, ‖i5C2AngDensity x n m z‖ ≤ B := by
    filter_upwards [hloc] with x hx
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun z hz =>
      hB (x, z) ⟨hx, Ioo_subset_Icc_self hz⟩)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun x => i5C2AngDensity x n m z) (𝓝 0)
      (𝓝 (i5C2AngDensity 0 n m z)) :=
    ae_of_all _ fun z => (continuousAt_i5C2AngDensity_param_zero n m hn z).tendsto
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) hM hb
    (integrable_const B) hl

end QED.ThreeLoopD
