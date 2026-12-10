/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2Moment
public import QED.ThreeLoopE.SetEMastersI4P2LMixed
public import QED.ThreeLoopE.SetEMastersI4P2MElementary
import QED.ThreeLoopE.SetEMastersI4P2MMixed

/-!
# Set (e), master I₄: the two bounded logarithmic integrals

The photon moment is quadratic in its log offset. The second bounded integral
therefore uses just the first two moments of `log x + log (1 - x)` between the
endpoints of the section in `QED/ThreeLoopE/SetEMastersI4P2Moment.lean`.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The photon moment after the unit-interval integration. -/
noncomputable def i4P2PhotonValue (A r : ℝ) : ℝ :=
  (A + 4) ^ 2 + 16 + 6 * ((1 - r) / r) *
    ((A + 4) * log (1 - r) - 2 * log (1 - r) ^ 2 - Li₂ r)

private theorem i4P2_integrableOn_log {lo hi : ℝ} (h : Ioo lo hi ⊆ Ioo 0 1) :
    IntegrableOn log (Ioo lo hi) := by
  apply IntegrableOn.mono_set _ h
  change Integrable log (volume.restrict (Ioo 0 1))
  rw [← integrable_norm_iff measurable_log.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, pow_one, IntegrableOn] using
    ParamHPL.integrableOn_abs_log_pow_Ioo 1

private theorem i4P2_integrableOn_log_sq {lo hi : ℝ} (h : Ioo lo hi ⊆ Ioo 0 1) :
    IntegrableOn (fun x => log x ^ 2) (Ioo lo hi) := by
  apply IntegrableOn.mono_set _ h
  simpa only [sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2

private theorem i4P2_continuousOn_affine_log {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun x : ℝ => log (1 - r + r * x)) (Icc 0 1) := by
  refine continuousOn_log.comp (by fun_prop) fun x hx => ?_
  exact mem_compl_singleton_iff.mpr
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hr1) (mul_nonneg hr.le hx.1)).ne'

private theorem i4P2_integral_add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    (∫ x in s, (f + g) x) = (∫ x in s, f x) + ∫ x in s, g x :=
  integral_add hf hg

private theorem i4P2_integral_sub {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    (∫ x in s, (f - g) x) = (∫ x in s, f x) - ∫ x in s, g x :=
  integral_sub hf hg

/-- The squared logarithmic photon moment, expressed using a dilogarithm. -/
theorem i4P2UnitMoment_eq (A : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    i4P2UnitMoment A r = i4P2PhotonValue A r := by
  have hc : IntegrableOn (fun _ : ℝ => A ^ 2) (Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hl := i4P2_integrableOn_log (lo := 0) (hi := 1) subset_rfl
  have hll := i4P2_integrableOn_log_sq (lo := 0) (hi := 1) subset_rfl
  have hg : IntegrableOn (fun x : ℝ => log (1 - r + r * x)) (Ioo 0 1) :=
    ((i4P2_continuousOn_affine_log hr hr1).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hgg : IntegrableOn (fun x : ℝ => log (1 - r + r * x) ^ 2) (Ioo 0 1) :=
    (((i4P2_continuousOn_affine_log hr hr1).pow 2).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨hlg, hlgval⟩ := i4P2_integral_mixed hr hr1
  unfold i4P2UnitMoment
  simp_rw [i4P2UnitIntegrand, show ∀ x y : ℝ, (A - x - 3 * y) ^ 2 =
    A ^ 2 + x ^ 2 + 9 * y ^ 2 - (2 * A) * x - (6 * A) * y + 6 * (x * y)
    from fun x y => by ring]
  let f₀ : ℝ → ℝ := fun _ => A ^ 2
  let f₁ : ℝ → ℝ := fun x => log x ^ 2
  let f₂ : ℝ → ℝ := fun x => 9 * log (1 - r + r * x) ^ 2
  let f₃ : ℝ → ℝ := fun x => (2 * A) * log x
  let f₄ : ℝ → ℝ := fun x => (6 * A) * log (1 - r + r * x)
  let f₅ : ℝ → ℝ := fun x => 6 * (log x * log (1 - r + r * x))
  change (∫ x in Ioo (0 : ℝ) 1, (f₀ + f₁ + f₂ - f₃ - f₄ + f₅) x) = _
  have h₀₁ : IntegrableOn (f₀ + f₁) (Ioo 0 1) := hc.add hll
  have h₂ : IntegrableOn f₂ (Ioo 0 1) := hgg.const_mul 9
  have h₃ : IntegrableOn f₃ (Ioo 0 1) := hl.const_mul _
  have h₄ : IntegrableOn f₄ (Ioo 0 1) := hg.const_mul _
  have h₅ : IntegrableOn f₅ (Ioo 0 1) := hlg.const_mul 6
  rw [i4P2_integral_add (((h₀₁.add h₂).sub h₃).sub h₄) h₅,
    i4P2_integral_sub ((h₀₁.add h₂).sub h₃) h₄, i4P2_integral_sub (h₀₁.add h₂) h₃,
    i4P2_integral_add h₀₁ h₂, i4P2_integral_add (show IntegrableOn f₀ (Ioo 0 1) from hc)
      (show IntegrableOn f₁ (Ioo 0 1) from hll)]
  dsimp only [f₀, f₁, f₂, f₃, f₄, f₅]
  simp only [integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [i4P2_integral_log_unit, i4P2_integral_log_sq_unit, i4P2_integral_log_affine hr hr1,
    i4P2_integral_log_sq_affine hr hr1, hlgval, i4P2PhotonValue]
  ring

/-- The first moment of the sum of the two section logarithms. -/
noncomputable def i4P2SectionLog (lo hi : ℝ) : ℝ :=
  (i4P2LogPrim hi - i4P2LogPrim lo) + (i4P2LogPrim (1 - lo) - i4P2LogPrim (1 - hi))

/-- The second moment of the sum of the two section logarithms. -/
noncomputable def i4P2SectionLogSq (lo hi : ℝ) : ℝ :=
  (i4P2LogSqPrim hi - i4P2LogSqPrim lo) +
    (i4P2LogSqPrim (1 - lo) - i4P2LogSqPrim (1 - hi)) +
    2 * (i4P2ReflectedMixedPrim hi - i4P2ReflectedMixedPrim lo)

/-- The photon moment integrated over a bounded section. -/
noncomputable def i4P2SectionValue (A r lo hi : ℝ) : ℝ :=
  (hi - lo) * i4P2PhotonValue A r -
    (2 * (A + 4) + 6 * ((1 - r) / r) * log (1 - r)) * i4P2SectionLog lo hi +
    i4P2SectionLogSq lo hi

theorem i4P2_integral_section {lo hi r : ℝ} (A : ℝ) (hlo : 0 ≤ lo) (h : lo < hi)
    (hhi : hi ≤ 1) (hr : 0 < r) (hr1 : r < 1) :
    ∫ x in Ioo lo hi, i4P2UnitMoment (A - log x - log (1 - x)) r =
      i4P2SectionValue A r lo hi := by
  let s := Ioo lo hi
  have hs : s ⊆ Ioo 0 1 := Ioo_subset_Ioo hlo hhi
  have hl := i4P2_integrableOn_log hs
  have hl' := i10_integrableOn_log_one_sub.mono_set hs
  have hll := i4P2_integrableOn_log_sq hs
  have hll' : IntegrableOn (fun x => log (1 - x) ^ 2) s := by
    simpa only [sq_abs] using (ParamHPL.integrableOn_abs_log_one_sub_pow_Ioo 2).mono_set hs
  have hm := (i10_ioo_of_interval intervalIntegrable_and_integral_log_mul_log_one_sub).1.mono_set hs
  have hc : IntegrableOn (fun _ : ℝ => i4P2PhotonValue A r) s :=
    integrableOn_const (by simp [s, Real.volume_Ioo])
  let B := 2 * (A + 4) + 6 * ((1 - r) / r) * log (1 - r)
  calc
    _ = ∫ x in s, i4P2PhotonValue A r - B * (log x + log (1 - x)) +
          (log x ^ 2 + log (1 - x) ^ 2 + 2 * (log x * log (1 - x))) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x _
        dsimp only
        rw [i4P2UnitMoment_eq _ hr hr1]
        unfold B i4P2PhotonValue
        ring
    _ = _ := by
        let g₁ : ℝ → ℝ := fun _ => i4P2PhotonValue A r
        let g₂ : ℝ → ℝ := fun x => B * (log + fun y => log (1 - y)) x
        let g₃ : ℝ → ℝ := fun x => log x ^ 2
        let g₄ : ℝ → ℝ := fun x => log (1 - x) ^ 2
        let g₅ : ℝ → ℝ := fun x => 2 * (log x * log (1 - x))
        change (∫ x in s, (g₁ - g₂ + (g₃ + g₄ + g₅)) x) = _
        have h₁ : IntegrableOn g₁ s := hc
        have h₂ : IntegrableOn g₂ s := (hl.add hl').const_mul B
        have h₃ : IntegrableOn g₃ s := hll
        have h₄ : IntegrableOn g₄ s := hll'
        have h₅ : IntegrableOn g₅ s := hm.const_mul 2
        rw [i4P2_integral_add (h₁.sub h₂) ((h₃.add h₄).add h₅), i4P2_integral_sub h₁ h₂,
          i4P2_integral_add (h₃.add h₄) h₅, i4P2_integral_add h₃ h₄]
        dsimp only [g₁, g₂, g₃, g₄, g₅]
        simp only [integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul, s]
        rw [i4P2_integral_add hl hl', i4P2_integral_log_subinterval hlo h hhi,
          i4P2_integral_log_reflect hlo h hhi, i4P2_integral_log_sq_subinterval hlo h hhi,
          i4P2_integral_log_sq_reflect hlo h hhi, i4P2_integral_reflected_mixed hlo h hhi]
        rfl

/-- The scaled kernel after integrating both bounded coordinates. -/
noncomputable def i4P2TauClosed (a c τ : ℝ) : ℝ :=
  let k := 1 - a
  let N := c + k * τ
  if 0 < k * (a + c) * τ + c ^ 2 then
    let lo := if 0 ≤ τ then 0 else -(k * τ / c)
    let hi := if 0 < a - c - k * τ then N / a else 1
    ((1 + τ) * (c + τ) * k * N)⁻¹ *
      i4P2SectionValue (log (k * N * (c + τ))) ((c + τ) / (1 + τ)) lo hi
  else 0

theorem i4P2TauReduced_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (τ : ℝ) :
    i4P2TauReduced i4P2UnitMoment a c τ = i4P2TauClosed a c τ := by
  unfold i4P2TauReduced i4P2TauClosed
  dsimp only
  by_cases hτ : 0 < (1 - a) * (a + c) * τ + c ^ 2
  · obtain ⟨⟨hlo, h, hhi⟩, hr, hr1⟩ := i4P2_tau_domain ha hc hac hτ
    rw [ite_eq_left hτ, ite_eq_left hτ, i4P2_integral_section _ hlo h hhi hr hr1]
  · rw [ite_eq_right hτ, ite_eq_right hτ]

/-- The second derivative as an iterated integral of the explicit scaled kernel. -/
theorem i4P2_TauClosed :
    (∀ᵐ q ∂(volume.restrict i4STri),
      Integrable (i4P2TauClosed q.1 (1 - q.1 - q.2))) ∧
    IntegrableOn (fun q : ℝ × ℝ =>
      ∫ τ, i4P2TauClosed q.1 (1 - q.1 - q.2) τ) i4STri ∧
    iteratedDeriv 2 i4PInt 0 =
      ((∫ q in i4STri, ∫ τ, i4P2TauClosed q.1 (1 - q.1 - q.2) τ : ℝ) : ℂ) := by
  obtain ⟨hae, hI, hE⟩ := i4P2_Tau
  have he : ∀ᵐ q ∂(volume.restrict i4STri),
      i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2) =
        i4P2TauClosed q.1 (1 - q.1 - q.2) := by
    filter_upwards [ae_restrict_mem measurableSet_i4STri] with q hq
    obtain ⟨ha, hb, hab⟩ := hq
    exact funext (i4P2TauReduced_eq ha (by linarith) (by linarith))
  refine ⟨?_, hI.congr_fun_ae (he.mono fun _ eq => by dsimp only; rw [eq]), ?_⟩
  · filter_upwards [hae, he] with q hi eq
    rwa [eq] at hi
  · rw [hE]
    exact congrArg Complex.ofReal (integral_congr_ae (he.mono fun _ eq => by dsimp only; rw [eq]))

end QED.ThreeLoopE

end
