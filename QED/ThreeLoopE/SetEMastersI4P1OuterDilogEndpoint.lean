/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterPolyEndpoint
public import QED.ThreeLoopE.SetEMastersI4P1OuterAlphabet

/-!
# Set (e), master I₄: endpoint values of the weighted dilogarithms

The dilogarithm alphabet is factored in the reciprocal coordinate.
Its endpoint expansion and the logarithmic product expansions give
the corresponding polynomials for the integrated terms.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

private theorem i4_endpoint_avoids_root {e r s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), e + s * u ≠ r := by
  by_cases h : e = r
  · subst r
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact fun h => mul_ne_zero hs hu.ne' (add_left_cancel (h.trans (add_zero e).symm))
  · have hd : ContinuousAt (fun u : ℝ => e + s * u) 0 := by fun_prop
    have h₀ : e + s * 0 ≠ r := by simpa only [mul_zero, add_zero] using h
    exact (hd.eventually_ne h₀).filter_mono nhdsWithin_le_nhds

private theorem i4_argument_data_coefficients (a : I4OuterArg) {z : ℝ}
    (hz : z ∈ Ioo 0 1) :
    (i4OuterArgData a z).1 ≠ 0 ∧ (i4OuterCompData a z).1 ≠ 0 := by
  have hz0 := hz.1.ne'
  have hc := (sub_pos.mpr hz.2).ne'
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2.ne
  cases a <;> simp [i4OuterArgData, i4OuterCompData, hz0, hc, hz1]

/-- The endpoint polynomial of a member of the reciprocal-coordinate dilogarithm alphabet. -/
noncomputable def i4OuterArgumentPolynomial (a : I4OuterArg) (z e s : ℝ) : Polynomial ℝ :=
  let v := i4OuterArgData a z
  i4OuterDilogFactorPolynomial v.1 v.2 e s

theorem i4_outer_argument_endpoint (a : I4OuterArg) {z : ℝ} (hz : z ∈ Ioo 0 1)
    (e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4RealDilog (i4OuterArgument a z (e + s * u)))
      (i4OuterArgumentPolynomial a z e s) := by
  let v := i4OuterArgData a z
  let w := i4OuterCompData a z
  obtain ⟨h₁, h₂⟩ := i4_argument_data_coefficients a hz
  have hP₀ : ∀ᶠ u in 𝓝[>] (0 : ℝ), e + s * u ≠ 0 := i4_endpoint_avoids_root hs
  have hP₁ : ∀ᶠ u in 𝓝[>] (0 : ℝ), e + s * u ≠ z := i4_endpoint_avoids_root hs
  have hP₂ : ∀ᶠ u in 𝓝[>] (0 : ℝ), e + s * u ≠ 1 - z := i4_endpoint_avoids_root hs
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), i4OuterArgument a z (e + s * u) =
      i4OuterFactor v.1 v.2 (e + s * u) := by
    filter_upwards [hP₀, hP₁, hP₂] with u h0 hz' hc'
    exact i4_outer_argument_eq a h0 hz.1.ne' (sub_pos.mpr hz.2).ne' hz' hc'
  have hf : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 - i4OuterArgument a z (e + s * u) =
      i4OuterFactor w.1 w.2 (e + s * u) := by
    filter_upwards [hP₀, hP₁, hP₂] with u h0 hz' hc'
    exact i4_outer_complement_eq a h0 hz.1.ne' (sub_pos.mpr hz.2).ne' hz' hc'
  have hL := i4_outer_log_expansion_factor (e := e) h₂ hs w.2
  have hM : I4OuterLogExpansion (𝓝[>] 0)
      (fun u => log (1 - i4OuterFactor v.1 v.2 (e + s * u)))
      (i4OuterLogFactorPolynomial w.1 w.2 e s) := by
    refine i4_outer_log_expansion_congr hL ?_
    filter_upwards [he, hf] with u ha hb
    rw [← ha, hb]
  exact i4_outer_log_expansion_congr (i4_outer_dilog_factor_expansion h₁ hs v.2 hM)
    (he.mono fun _ h => congrArg i4RealDilog h.symm)

/-- Endpoint polynomial for the product of the complement log and an affine log over a pole. -/
noncomputable def i4OuterLogTimesPolynomial (c₀ : ℝ) (v : List (ℝ × ℝ))
    (a b e s : ℝ) : Polynomial ℝ :=
  C c₀ * i4OuterLogPolePolynomial a b e s +
    (v.map fun q => C q.1 * i4OuterLogProductPolePolynomial a q.2 b e s).sum

private theorem i4_outer_logtimes_endpoint (c₀ : ℝ) (v : List (ℝ × ℝ)) (a b e : ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogTimesPrim c₀ v a b (e + s * u))
      (i4OuterLogTimesPolynomial c₀ v a b e s) :=
  i4_outer_log_expansion_add (i4_outer_log_expansion_mul_const
    (i4_outer_log_pole_endpoint a b e hs) c₀)
    (i4_outer_log_expansion_sum v _ _ fun q _ =>
      i4_outer_log_expansion_mul_const (i4_outer_log_product_endpoint a q.2 b e hs) q.1)

/-- The endpoint polynomial for the polynomial-weight integral of the complement log. -/
noncomputable def i4OuterLogSumPolyPolynomial (n : Bool) (c₀ : ℝ) (v : List (ℝ × ℝ))
    (b e s : ℝ) : Polynomial ℝ :=
  C c₀ * i4OuterPolyOverPolePolynomial n b e s +
    (v.map fun q => C q.1 * i4OuterLogPolyOverPolePolynomial n q.2 b e s).sum

private theorem i4_outer_logsum_poly_endpoint (n : Bool) (c₀ : ℝ) (v : List (ℝ × ℝ))
    (b e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogSumPolyPrim n c₀ v b (e + s * u))
      (i4OuterLogSumPolyPolynomial n c₀ v b e s) :=
  i4_outer_log_expansion_add (i4_outer_log_expansion_mul_const
    (i4_outer_poly_over_pole_endpoint b e n hs) c₀)
    (i4_outer_log_expansion_sum v _ _ fun q _ =>
      i4_outer_log_expansion_mul_const (i4_outer_log_poly_over_pole_endpoint q.2 b e n hs) q.1)

/-- Endpoint polynomial of a dilogarithm integrated against a simple pole. -/
noncomputable def i4OuterDilogPolePolynomial (a : I4OuterArg) (z b e s : ℝ) : Polynomial ℝ :=
  let u := i4OuterFactorPowers (i4OuterArgData a z).2
  let v := i4OuterFactorPowers (i4OuterCompData a z).2
  let c₀ := log (i4OuterCompData a z).1
  i4OuterAffineLogPolynomial b e s * i4OuterArgumentPolynomial a z e s +
    (u.map fun q => C q.1 * i4OuterLogTimesPolynomial c₀ v b q.2 e s).sum

theorem i4_outer_dilog_pole_endpoint (a : I4OuterArg) {z : ℝ} (hz : z ∈ Ioo 0 1)
    (b e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    let u := i4OuterFactorPowers (i4OuterArgData a z).2
    let v := i4OuterFactorPowers (i4OuterCompData a z).2
    let c₀ := log (i4OuterCompData a z).1
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => i4OuterDilogPrim (i4OuterArgument a z) c₀ u v b (e + s * t))
      (i4OuterDilogPolePolynomial a z b e s) :=
  i4_outer_log_expansion_add (i4_outer_log_expansion_mul
    (i4_outer_affine_log_endpoint b e hs) (i4_outer_argument_endpoint a hz e hs))
    (i4_outer_log_expansion_sum _ _ _ fun q _ =>
      i4_outer_log_expansion_mul_const (i4_outer_logtimes_endpoint _ _ b q.2 e hs) q.1)

/-- Endpoint polynomial of a dilogarithm integrated against a monomial. -/
noncomputable def i4OuterDilogPolyPolynomial (n : Bool) (a : I4OuterArg) (z e s : ℝ) :
    Polynomial ℝ :=
  let u := i4OuterFactorPowers (i4OuterArgData a z).2
  let v := i4OuterFactorPowers (i4OuterCompData a z).2
  let c₀ := log (i4OuterCompData a z).1
  C (i4OuterPolyPrim n e) * i4OuterArgumentPolynomial a z e s +
    (u.map fun q => C q.1 * i4OuterLogSumPolyPolynomial n c₀ v q.2 e s).sum

theorem i4_outer_dilog_poly_endpoint (n : Bool) (a : I4OuterArg) {z : ℝ} (hz : z ∈ Ioo 0 1)
    (e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    let u := i4OuterFactorPowers (i4OuterArgData a z).2
    let v := i4OuterFactorPowers (i4OuterCompData a z).2
    let c₀ := log (i4OuterCompData a z).1
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => i4OuterDilogPolyPrim n (i4OuterArgument a z) c₀ u v (e + s * t))
      (i4OuterDilogPolyPolynomial n a z e s) :=
  i4_outer_log_expansion_add (i4_outer_log_expansion_mul
    (i4_outer_poly_prim_endpoint n e s) (i4_outer_argument_endpoint a hz e hs))
    (i4_outer_log_expansion_sum _ _ _ fun q _ =>
      i4_outer_log_expansion_mul_const (i4_outer_logsum_poly_endpoint n _ _ q.2 e hs) q.1)

end QED.ThreeLoopE

end
