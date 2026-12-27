/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyTheorem

/-!
# Group I(d): the group theorem, conditional on bounds

**The theorems of this file are conditional.** Their only hypothesis is `Copies.Remainders`, the
bounds of the integrands at electron mass one. The group theorem without this hypothesis is in
`QED.FourLoop.SetOneD.GroupTheoremFinal`, where the bounds are proved.

Group I(d) consists of the one-loop vertex graphs whose photon carries a three-loop vacuum
polarization with a single closed electron loop, with their counterterm graphs at the shares of the
counterterms that belong to them. `isOrderNinePartsLimit_Id_of_remainders` puts the parts together:
the group is the nested vertex (`nestedVertexStatement`), the polarization has a spectral form
(`spectrumStatement`) and a limit at spacelike momentum (`valueStatement`), which is an integral
over the parameters of the two inner photons (`Euclid.euclideanForm`), and the bounds allow the
removal of the photon regulators and of the fermion regulators (`Copies.parameterGoal`,
`Copies.flavourGoal`).

The coefficient is `coefficientId`. It is the integral of the explicit density
`Copies.copyDensity 1`, and this integral converges absolutely
(`coefficientId_eq_integral_of_remainders`). No numerical value of it is proved here.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.Chain.ChainB (photonVar_pos)
open QED.FourLoop.QuenchedLoop.Copies

namespace QED.FourLoop.QuenchedLoop

/-! ### Joint measurability -/

/-- A family of functions of `s > 0` that is measurable in the parameter for every `s` and
continuous in `s` for almost every parameter is jointly measurable, up to a null set of
parameters. -/
theorem jointly_measurable {T : Type} [MeasurableSpace T] {μ : Measure T} {F : T → ℝ → ℝ}
    (hm : ∀ s, 0 < s → AEStronglyMeasurable (fun t => F t s) μ)
    (hc : ∀ᵐ t ∂μ, ContinuousOn (F t) (Ioi 0)) :
    ∃ K : T × ℝ → ℝ, StronglyMeasurable K ∧ ∀ᵐ t ∂μ, ∀ s, 0 < s → F t s = K (t, Real.log s) := by
  have hq (q : ℚ) := hm (Real.exp q) (Real.exp_pos _)
  obtain ⟨E, hE, hEm, hE0⟩ := (hc.and (ae_all_iff.mpr fun q : ℚ =>
    (hq q).ae_eq_mk)).exists_measurable_mem
  let K : T → ℝ → ℝ := fun t u => E.indicator (fun t => F t (Real.exp u)) t
  have hK (t : T) : Continuous (K t) := by
    by_cases ht : t ∈ E
    · have h : K t = fun u => F t (Real.exp u) := funext fun u => indicator_of_mem ht _
      rw [h]
      exact (hE0 t ht).1.comp_continuous Real.continuous_exp fun u => Real.exp_pos u
    · have h : K t = fun _ => 0 := funext fun u => indicator_of_notMem ht _
      rw [h]
      exact continuous_const
  have hKq (q : ℚ) : StronglyMeasurable fun t => K t q := by
    have h : (fun t => K t q) = E.indicator (hq q).mk := by
      funext t
      by_cases ht : t ∈ E
      · simp only [K, indicator_of_mem ht]
        exact (hE0 t ht).2 q
      · simp only [K, indicator_of_notMem ht]
    rw [h]
    exact (hq q).stronglyMeasurable_mk.indicator hEm
  have hKu (u : ℝ) : StronglyMeasurable fun t => K t u := by
    obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) u)
    choose p hpv using hv
    have hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 u) := by simpa only [hpv] using hvu
    exact stronglyMeasurable_of_tendsto atTop (fun n => hKq (p n))
      (tendsto_pi_nhds.mpr fun t => ((hK t).tendsto u).comp hp)
  refine ⟨fun p => K p.1 p.2, ?_, ?_⟩
  · exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun u t => K t u)
      hK hKu).comp_measurable measurable_swap
  · filter_upwards [hE] with t ht s hs
    simp only [K, indicator_of_mem ht, Real.exp_log hs]

/-! ### The coefficient -/

section Conditional

variable {φ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (h : Remainders φ G g)

include h in
/-- **The integral over all variables converges absolutely**: the parameter `y` of the outer loop
and the parameters `t` of the two inner photons. -/
theorem density_integrable_of_remainders : IntegrableOn
    (fun p : ℝ × (ℝ × ℝ) => (1 - p.1) * copyDensity 1 p.2 (photonVar p.1))
      (Ioo 0 1 ×ˢ quadrant) := by
  obtain ⟨H, hH, hb⟩ := copy_major h one_pos
  obtain ⟨K, hK, hF⟩ := jointly_measurable
    (fun s hs => (copy_value h one_pos hs).1.aestronglyMeasurable) (hb.mono fun _ ht => ht.1)
  have hp : Measurable photonVar := by
    unfold photonVar
    fun_prop
  have hfst : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict quadrant),
      p.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioo (0 : ℝ) 1)).ae
    (hb.and hF)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine Integrable.mono' (g := fun p => 1 * H p.2) ?_ ?_ ?_
  · have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      integrable_const 1
    exact h1.mul_prod hH
  · have hm : Measurable fun p : ℝ × (ℝ × ℝ) => (1 - p.1) * K (p.2, Real.log (photonVar p.1)) :=
      (measurable_const.sub measurable_fst).mul (hK.measurable.comp
        (measurable_snd.prodMk (Real.measurable_log.comp (hp.comp measurable_fst))))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hfst, hsnd] with p h1 h2
    rw [h2.2 _ (photonVar_pos h1)]
  · filter_upwards [hfst, hsnd] with p h1 h2
    have hs := photonVar_pos h1
    have h3 := h2.1.2 _ hs
    have h4 : 0 < 1 - p.1 := sub_pos.mpr h1.2
    have h5 : 0 ≤ H p.2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h3)
      (Real.sqrt_pos.mpr hs)
    have h6 : (1 - p.1) * √(photonVar p.1) ≤ 1 := by
      have e : (1 - p.1) * √(photonVar p.1) = √((1 - p.1) * p.1 ^ 2) := by
        rw [show (1 - p.1) * p.1 ^ 2 = (1 - p.1) ^ 2 * photonVar p.1 by
          rw [photonVar]
          field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le]
      have h7 : (1 - p.1) * p.1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2, sq_nonneg p.1]
      rw [e]
      exact (Real.sqrt_le_sqrt h7).trans Real.sqrt_one.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h4]
    calc _ ≤ (1 - p.1) * (√(photonVar p.1) * H p.2) := mul_le_mul_of_nonneg_left h3 h4.le
      _ = (1 - p.1) * √(photonVar p.1) * H p.2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 h5

include h

/-- **The coefficient as an explicit integral**, conditional on the bounds: over the parameter `y`
of the outer loop and the parameters `t` of the two inner photons, of the density `copyDensity 1`
at the momentum squared `y ^ 2 / (1 - y)`. It converges absolutely, by
`density_integrable_of_remainders`. -/
theorem coefficientId_eq_integral_of_remainders : coefficientId =
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ quadrant, (1 - p.1) * copyDensity 1 p.2 (photonVar p.1) := by
  have hR := photonLimit_of_parameterForm (parameterGoal φ G g h)
  obtain ⟨hU, hb⟩ := flavourGoal φ G g h
  rw [coefficientId_eq valueStatement hR (fermionLimit_of_flavours hU hb), value,
    Measure.volume_eq_prod, setIntegral_prod _ (density_integrable_of_remainders h)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  simp only
  rw [integral_const_mul]
  rfl

/-! ### The group theorem -/

/-- **Group I(d), conditional on the bounds.** The one-loop vertex graphs whose photon carries a
three-loop vacuum polarization with a single closed electron loop, with their counterterm graphs at
the shares of the counterterms that belong to them, have the coefficient `coefficientId` of
`(α/π)⁴`. -/
theorem isOrderNinePartsLimit_Id_of_remainders :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) coefficientId :=
  isOrderNinePartsLimit_Id_of_polarization valueStatement (parameterGoal φ G g h)
    ⟨parts φ, flavourGoal φ G g h⟩

/-- Group I(d) has no other coefficient, conditional on the bounds. -/
theorem coefficient_Id_iff_of_remainders {A : ℝ} :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) A ↔ A = coefficientId :=
  have key := isOrderNinePartsLimit_Id_of_remainders h
  ⟨fun k => k.unique key, fun k => k ▸ key⟩

end Conditional

end QED.FourLoop.QuenchedLoop

end
