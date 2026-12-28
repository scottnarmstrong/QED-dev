/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.MassIntegral
public import QED.TotalProof.LblPhoton
import QED.FourLoop.LoopA.OuterExchange
import QED.FourLoop.SetFour.OpenLoopBound
import QED.FourLoop.SetFour.OpenMeasurable
import QED.FourLoop.SetFour.OuterLimitB
import QED.TotalProof.LblForm
import QED.TotalProof.LblRedMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Euclidean form of the integral with one massive photon

The light-by-light integral with one massive and two massless photons as an integral over the two
Euclidean photon momenta. The closed loop vanishes with each photon momentum and decays at large
momenta (`loopTensor_bound`), so that massless photons need no regulator.

* `integrable_euclidWith_massless`: the Euclidean integral converges absolutely for every photon
  function that is at most a multiple of three massless propagators;
* `heavyPhotons T`: three massless propagators times the sum of the factors `s / (s + T)`;
* `heavyLbl_eq_euclid`: **`heavyLbl T` is the Euclidean integral with `heavyPhotons T`**;
* `integral_euclidWith_swap`: the outer photons can be exchanged in the photon function;
* `heavyLbl_eq_outer_middle`: `heavyLbl T` is twice the integral with the mass on an outer photon
  plus the integral with the mass on the middle photon.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopA

/-- Three massless propagators times the sum of the factors which give one photon the squared mass
`T`; `s₀` and `s₂` belong to the outer photons. -/
noncomputable def heavyPhotons (T s₀ s₁ s₂ : ℝ) : ℝ :=
  1 / (s₀ * s₁ * s₂) * (massPhoton T s₀ + massPhoton T s₁ + massPhoton T s₂)

theorem measurable_heavyPhotons (T : ℝ) :
    Measurable fun s : ℝ × ℝ × ℝ => heavyPhotons T s.1 s.2.1 s.2.2 := by
  unfold heavyPhotons massPhoton; fun_prop

theorem massPhoton_le_one {T s : ℝ} (hT : 0 ≤ T) (hs : 0 < s) : massPhoton T s ≤ 1 :=
  (div_le_one (by positivity)).2 (by linarith)

/-! ### The closed loop -/

private theorem tensorBound_loop : ∃ C : ℝ, 0 ≤ C ∧ LoopB.TensorBound C (3 / 4) loopTensor := by
  obtain ⟨C, h⟩ := OpenPhoton.loopTensor_bound
  refine ⟨|C|, abs_nonneg _, fun k₁ k₃ a u ρ => (h k₁ k₃ a u ρ).trans ?_⟩
  have m0 : 0 ≤ min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) := by positivity
  have m1 : min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) ≤ ‖k₁‖ := min_le_left _ _
  have n1 := norm_nonneg k₁
  have n3 := norm_nonneg k₃
  have hx : min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ≤ min 1 (‖k₁‖ + ‖k₃‖) ^ (3 / 4 : ℝ) := by
    calc _ ≤ min 1 (‖k₁‖ + ‖k₃‖) := min_le_min le_rfl (by linarith)
      _ = min 1 (‖k₁‖ + ‖k₃‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (by positivity) (min_le_left _ _) (by norm_num)
        (by norm_num)
  have hy : (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ) ≤
      (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  unfold LoopB.softSize
  rw [mul_assoc]
  gcongr
  exact le_abs_self C

/-! ### Absolute convergence -/

variable {G : ℝ → ℝ → ℝ → ℝ} {C m : ℝ}

/-- **The Euclidean integral with massless photons converges absolutely.** -/
theorem integrable_euclidWith_massless (hm : 0 < m)
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hG : ∀ s₀ s₁ s₂, 0 < s₀ → 0 < s₁ → 0 < s₂ → |G s₀ s₁ s₂| ≤ C * (s₀ * s₁ * s₂)⁻¹) :
    Integrable (euclidWith G m) := by
  obtain ⟨K, hK, hb⟩ := tensorBound_loop
  have c0 : 0 < |C| + 1 := by positivity
  have hs : Measurable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      (sqE k.1, sqE (k.2 - k.1), sqE k.2) := by unfold sqE; fun_prop
  have h := (LoopB.integrable_contraction (W := loopTensor)
    (Φ := fun k => (|C| + 1)⁻¹ * G (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2))
    hK (by norm_num) ((hGm.comp hs).const_mul _) (fun k hk => ?_)
    (fun a u ρ => OpenPhoton.loopTensor_measurable a u ρ) hb hm).const_mul (|C| + 1)
  · refine h.congr (.of_forall fun k => ?_)
    change (|C| + 1) * ((|C| + 1)⁻¹ * G (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) *
      (euclidContraction m k.1 k.2).re) = _
    rw [euclidWith, mul_assoc, mul_inv_cancel_left₀ c0.ne']
  · have p1 := LoopB.sqE_pos hk.1
    have p3 := LoopB.sqE_pos hk.2.1
    have p2 := LoopB.sqE_pos hk.2.2
    rw [abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0]
    refine (hG _ _ _ p1 p2 p3).trans ?_
    gcongr
    linarith [le_abs_self C]

theorem abs_photonFactor_le_massless
    (hG : ∀ s₀ s₁ s₂, 0 < s₀ → 0 < s₁ → 0 < s₂ → |G s₀ s₁ s₂| ≤ C * (s₀ * s₁ * s₂)⁻¹)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) : |photonFactor G q| ≤ C := by
  have s1 : 0 < q.1 ^ 2 := pow_pos hq.1 2
  have s2 : 0 < q.2.1 ^ 2 := pow_pos hq.2.1 2
  have s3 := thirdSq_pos hq.1 hq.2.1 hq.2.2.1
  unfold photonFactor
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 *
        (C * (q.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 * q.2.1 ^ 2)⁻¹) := by
        gcongr
        exact hG _ _ _ s1 s3 s2
    _ = C * ((q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2) *
        (q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2)⁻¹) := by ring
    _ = C := by rw [mul_inv_cancel₀ (by positivity), mul_one]

/-- **The reduction to three variables** for massless photons. -/
theorem euclid_eq_lblWith_massless (hm : 0 < m)
    (hGm : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2)
    (hsymm : ∀ a b c, G a b c = G c b a)
    (hG : ∀ s₀ s₁ s₂, 0 < s₀ → 0 < s₁ → 0 < s₂ → |G s₀ s₁ s₂| ≤ C * (s₀ * s₁ * s₂)⁻¹) :
    -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidWith G m k = lblWith G m := by
  refine euclidWith_eq_lblWith traceForm certForm hm hGm hsymm
    (integrable_euclidWith_massless hm hGm hG)
    (Integrable.bdd_mul (c := C) (integrableOn_lblMaster hm)
      (?_ : Measurable (photonFactor G)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_domain fun q hq =>
        abs_photonFactor_le_massless hG hq))
  have h : Measurable fun q : ℝ × ℝ × ℝ => (q.1 ^ 2, thirdSq q.1 q.2.1 q.2.2, q.2.1 ^ 2) := by
    unfold thirdSq; fun_prop
  have h' : Measurable fun q : ℝ × ℝ × ℝ => q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 := by
    unfold thirdSq; fun_prop
  exact h'.mul (hGm.comp h)

/-! ### One massive photon -/

theorem abs_heavyPhotons_le {T : ℝ} (hT : 0 ≤ T) (s₀ s₁ s₂ : ℝ) (h0 : 0 < s₀) (h1 : 0 < s₁)
    (h2 : 0 < s₂) : |heavyPhotons T s₀ s₁ s₂| ≤ 3 * (s₀ * s₁ * s₂)⁻¹ := by
  have a0 := massPhoton_nonneg hT h0.le
  have a1 := massPhoton_nonneg hT h1.le
  have a2 := massPhoton_nonneg hT h2.le
  have b0 := massPhoton_le_one hT h0
  have b1 := massPhoton_le_one hT h1
  have b2 := massPhoton_le_one hT h2
  unfold heavyPhotons
  rw [abs_of_nonneg (by positivity), one_div, mul_comm]
  gcongr
  linarith

theorem integrable_euclidWith_heavyPhotons {T : ℝ} (hT : 0 ≤ T) :
    Integrable (euclidWith (heavyPhotons T) 1) :=
  integrable_euclidWith_massless one_pos (measurable_heavyPhotons T) (abs_heavyPhotons_le hT)

/-- **The Euclidean form** of the integral with one photon of squared mass `T`. -/
theorem heavyLbl_eq_euclid {T : ℝ} (hT : 0 ≤ T) :
    heavyLbl T = -(1 / (3072 * Real.pi ^ 4)) * ∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ),
      euclidWith (heavyPhotons T) 1 k := by
  have h := euclid_eq_lblWith_massless one_pos (measurable_heavyPhotons T)
    (fun a b c => by unfold heavyPhotons; ring) (abs_heavyPhotons_le hT)
  rw [mul_one] at h
  rw [h, heavyLbl, lblWith]
  congr 1
  refine setIntegral_congr_fun measurableSet_domain fun q hq => ?_
  have s1 : 0 < q.1 ^ 2 := pow_pos hq.1 2
  have s2 : 0 < q.2.1 ^ 2 := pow_pos hq.2.1 2
  have s3 := thirdSq_pos hq.1 hq.2.1 hq.2.2.1
  have e : q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 *
      (1 / (q.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 * q.2.1 ^ 2)) = 1 := by
    rw [mul_right_comm (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2)]
    exact mul_one_div_cancel (by positivity)
  simp only [photonFactor, heavyPhotons, photonSum]
  rw [← mul_assoc (q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2), e]
  ring

/-! ### The position of the massive photon -/

/-- The propagators with the squared mass `T` on the first outer photon. -/
noncomputable def heavyOuter (T s₀ s₁ s₂ : ℝ) : ℝ := 1 / ((s₀ + T) * s₁ * s₂)

/-- The propagators with the squared mass `T` on the middle photon. -/
noncomputable def heavyMiddle (T s₀ s₁ s₂ : ℝ) : ℝ := 1 / (s₀ * (s₁ + T) * s₂)

theorem integrable_euclidWith_heavyOuter {T : ℝ} (hT : 0 ≤ T) :
    Integrable (euclidWith (heavyOuter T) 1) := by
  refine integrable_euclidWith_massless (C := 1) one_pos (by unfold heavyOuter; fun_prop)
    fun s₀ s₁ s₂ h0 h1 h2 => ?_
  unfold heavyOuter
  rw [abs_of_nonneg (by positivity), one_mul, one_div]
  gcongr
  linarith

theorem integrable_euclidWith_heavyMiddle {T : ℝ} (hT : 0 ≤ T) :
    Integrable (euclidWith (heavyMiddle T) 1) := by
  refine integrable_euclidWith_massless (C := 1) one_pos (by unfold heavyMiddle; fun_prop)
    fun s₀ s₁ s₂ h0 h1 h2 => ?_
  unfold heavyMiddle
  rw [abs_of_nonneg (by positivity), one_mul, one_div]
  gcongr
  linarith

/-- The integrand with the outer photons exchanged. -/
theorem euclidWith_swap (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    euclidWith (fun s₀ s₁ s₂ => G s₂ s₁ s₀) m k = euclidWith G m k.swap := by
  have e : sqE (k.2 - k.1) = sqE (k.1 - k.2) := by
    simp only [sqE, Pi.sub_apply]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [euclidWith, euclidWith, Prod.fst_swap, Prod.snd_swap, e, euclidContraction_swap]

/-- **The exchange of the outer photons.** -/
theorem integral_euclidWith_swap (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) :
    ∫ k, euclidWith (fun s₀ s₁ s₂ => G s₂ s₁ s₀) m k = ∫ k, euclidWith G m k := by
  simp only [euclidWith_swap]
  rw [Measure.volume_eq_prod]
  exact integral_prod_swap (euclidWith G m)

/-- **Twice the outer photon plus the middle photon.** -/
theorem heavyLbl_eq_outer_middle {T : ℝ} (hT : 0 ≤ T) :
    heavyLbl T = -(1 / (3072 * Real.pi ^ 4)) *
      (2 * (∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ), euclidWith (heavyOuter T) 1 k) +
        ∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ), euclidWith (heavyMiddle T) 1 k) := by
  have i0 := integrable_euclidWith_heavyOuter hT
  have i1 := integrable_euclidWith_heavyMiddle hT
  have i01 : Integrable fun k => euclidWith (heavyOuter T) 1 k + euclidWith (heavyMiddle T) 1 k :=
    i0.add i1
  have i2 : Integrable (euclidWith (fun s₀ s₁ s₂ => heavyOuter T s₂ s₁ s₀) 1) := by
    simp only [funext (euclidWith_swap (heavyOuter T) 1)]
    rw [Measure.volume_eq_prod] at i0 ⊢
    exact i0.swap
  rw [heavyLbl_eq_euclid hT, two_mul, add_right_comm]
  congr 1
  nth_rw 2 [← integral_euclidWith_swap (heavyOuter T) 1]
  rw [← integral_add i0 i1, ← integral_add i01 i2]
  refine integral_congr_ae ?_
  filter_upwards [LoopB.ae_axes] with k hk
  have p1 := LoopB.sqE_pos hk.1
  have p3 := LoopB.sqE_pos hk.2.1
  have p2 := LoopB.sqE_pos hk.2.2
  have e (s₀ s₁ s₂ : ℝ) (h0 : 0 < s₀) (h1 : 0 < s₁) (h2 : 0 < s₂) : heavyPhotons T s₀ s₁ s₂ =
      heavyOuter T s₀ s₁ s₂ + heavyMiddle T s₀ s₁ s₂ + heavyOuter T s₂ s₁ s₀ := by
    unfold heavyPhotons heavyOuter heavyMiddle massPhoton
    have := (add_pos_of_pos_of_nonneg h0 hT).ne'
    have := (add_pos_of_pos_of_nonneg h1 hT).ne'
    have := (add_pos_of_pos_of_nonneg h2 hT).ne'
    field_simp
  simp only [euclidWith, e _ _ _ p1 p2 p3, add_mul]

end QED.FourLoop.LoopA
end
