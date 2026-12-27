/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkGain
public import QED.FourLoop.SetFour.RingGroup
public import QED.TwoLoop.VPHalfAtInner
import QED.GradedProof.LevelOnePhoton
import QED.LeptonProof.EmbedRelabel
import QED.WickModel.TwoPointClassification
import QED.FourLoop.SetOne.DispLink
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The metric and the longitudinal part of the renormalized photon

`renormalizedPhoton_split` writes the propagator with the renormalized one-loop vacuum polarization
at a positive prescription as the regulated propagator times the function `gainC` of the square of
the momentum, plus a multiple of `k_a k_b`. The functions are defined in
`QED.FourLoop.SetFour.LinkGain`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

namespace QED.FourLoop.Link

open QED.WickModel QED.OrderNine QED.ChainPilot QED.ChainPilot.KS QED.Graded
open QED.ChainPilot.Mixed (light Id)
open QED.FourLoop.Ring (renormalizedPhoton)
open QED.TwoLoop.VPHalfAt

/-! ### Logarithms as integrals over the mass -/

theorem log_sub_log {A d ε : ℝ} (h : 0 < ε ∨ ε = 0 ∧ 0 < A ∧ 0 < A + d) :
    ∫ t in (0 : ℝ)..1, (d : ℂ) * (((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹ =
      log (((A + d : ℝ) : ℂ) - (ε : ℂ) * I) - log ((A : ℂ) - (ε : ℂ) * I) := by
  have hs : ∀ t ∈ uIcc (0 : ℝ) 1, ((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I ∈ slitPlane := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rcases h with h | ⟨h, h1, h2⟩
    · exact mem_slitPlane_of_im_neg (by simp [h])
    · refine .inl ?_
      have : 0 < A + t * d := by
        rcases le_or_gt 0 d with hd | hd
        · nlinarith [mul_nonneg ht.1 hd]
        · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 hd.le)]
      simpa [h] using this
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => log (((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I))
        ((d : ℂ) * (((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹) t := by
    have h1 : HasDerivAt (fun t : ℝ => ((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I) (d : ℂ) t := by
      have := (((hasDerivAt_id t).mul_const d).const_add A).ofReal_comp.sub_const ((ε : ℂ) * I)
      simpa using this
    simpa [div_eq_mul_inv] using h1.clog_real (hs t ht)
  have hc : ContinuousOn (fun t : ℝ => (d : ℂ) * (((A + t * d : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹)
      (uIcc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    exact slitPlane_ne_zero (hs t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

section Real

variable {X : Params} {M ε s : ℝ} {w : ℝ → ℝ}

theorem sideDen_real (z : ℝ × ℝ) : sideDen X M ε s z =
    (((X.m ^ 2 + z.1 * (1 - z.1) * s) + z.2 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ) - (ε : ℂ) * I := by
  unfold sideDen
  push_cast
  ring

theorem hump_real (hw : Continuous w) (hm : 0 < X.m) (hM : 0 < M) (h : 0 < ε ∨ ε = 0 ∧ 0 ≤ s) :
    hump X M w ε s = ∫ x in (0 : ℝ)..1, (w x : ℂ) *
      (log ((vacuumPolarizationFeynmanMass M s x : ℂ) - ε * I) -
        log ((vacuumPolarizationFeynmanMass X.m s x : ℂ) - ε * I)) := by
  have hz : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, sideDen X M ε s z ≠ 0 := by
    intro z hz h0
    rw [sideDen_real] at h0
    rcases h with h | ⟨h, hs⟩
    · have := congrArg Complex.im h0
      simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, zero_im] at this
      linarith
    · have := congrArg Complex.re h0
      rw [h] at this
      simp only [ofReal_re, ofReal_zero, zero_mul, zero_re, sub_zero] at this
      have h1 := mul_nonneg (mul_nonneg hz.1.1 (sub_nonneg.2 hz.1.2)) hs
      have h2 := mul_nonneg hz.2.1 (sq_nonneg M)
      have h3 := mul_nonneg (sub_nonneg.2 hz.2.2) (sq_nonneg X.m)
      have h4 := pow_pos hm 2
      have h5 := pow_pos hM 2
      rcases hz.2.1.eq_or_lt with h6 | h6
      · rw [← h6] at this
        linarith
      · nlinarith [mul_pos h6 h5]
  have hc : ContinuousOn (fun z : ℝ × ℝ => ((w z.1 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ) *
      (sideDen X M ε s z)⁻¹) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ ?_ hz)
    unfold sideDen
    fun_prop
  have hi : IntegrableOn _ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hump, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_prod _ hi).trans (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
  have h1 := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have h2 := log_sub_log (A := X.m ^ 2 + x * (1 - x) * s) (d := M ^ 2 - X.m ^ 2) (ε := ε)
    (h.imp id fun ⟨h, hs⟩ => ⟨h, by positivity, by
      have := mul_nonneg h1 hs
      have := pow_pos hM 2
      linarith⟩)
  beta_reduce
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [sideDen_real, ofReal_mul (w x), mul_assoc (w x : ℂ)]
  rw [intervalIntegral.integral_const_mul, h2]
  unfold vacuumPolarizationFeynmanMass
  congr 5
  push_cast
  ring

/-- The flavour sum of the logarithms in terms of the two differences. -/
theorem logs_eq (h : 1 + X.c₁ + X.c₂ = 0) (l : ℝ → ℂ) :
    ∑ f, (X.loopCoeff f : ℂ) * l (X.mass f) =
      (X.c₁ : ℂ) * (l X.M₁ - l X.m) + (X.c₂ : ℂ) * (l X.M₂ - l X.m) := by
  have h' : (1 : ℂ) + X.c₁ + X.c₂ = 0 := by exact_mod_cast h
  simp only [Fin.sum_univ_three, Params.loopCoeff, Params.mass]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination l X.m * h'

theorem continuous_logs (hε : 0 < ε) (M s : ℝ) : Continuous fun x : ℝ =>
    log ((vacuumPolarizationFeynmanMass M s x : ℂ) - ε * I) := by
  refine Continuous.clog (by unfold vacuumPolarizationFeynmanMass; fun_prop) fun x => ?_
  exact mem_slitPlane_of_im_neg (by simp [hε])

theorem hump_sum (h : Physical X) (hε : 0 < ε) (hw : Continuous w) :
    (X.c₁ : ℂ) * hump X X.M₁ w ε s + (X.c₂ : ℂ) * hump X X.M₂ w ε s =
      ∫ x in (0 : ℝ)..1, (w x : ℂ) * vpLogSum X ε s x := by
  have hc (M : ℝ) : Continuous fun x : ℝ => (w x : ℂ) *
      (log ((vacuumPolarizationFeynmanMass M s x : ℂ) - ε * I) -
        log ((vacuumPolarizationFeynmanMass X.m s x : ℂ) - ε * I)) :=
    (continuous_ofReal.comp hw).mul ((continuous_logs hε M s).sub (continuous_logs hε X.m s))
  rw [hump_real hw h.hm (h.hm.trans h.h₁) (.inl hε), hump_real hw h.hm (h.hm.trans h.h₂) (.inl hε),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (((hc _).const_mul _).intervalIntegrable _ _)
      (((hc _).const_mul _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  rw [vpLogSum, logs_eq h.ha fun M => log ((vacuumPolarizationFeynmanMass M s x : ℂ) - ε * I)]
  ring

end Real

variable {P : Params} {D : Ct}

theorem transC_eq (h : Physical P) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    transC P D ε s = vpLoopEps P ε s - ((P.e ^ 2 * D.d₃ 0 : ℝ) : ℂ) := by
  rw [transC, hump_sum h hε (by fun_prop), vpLoopEps]

theorem restC_eq (h : Physical P) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    restC P ε s = vpExtraEps P ε s := by
  rw [restC, hump_sum h hε (by fun_prop), vpExtraEps]
  simp only [ofReal_one, one_mul]

/-! ### The split -/

/-- The first vacuum polarization at a positive prescription. -/
theorem vp_eq (h : Physical P) (hd : lower P D) {ε : ℝ} (hε : 0 < ε) (k : Momentum) (u v : Id) :
    vp P D 1 ε k u v = transC P D ε (Minkowski.dot k k) *
        ((Minkowski.dot k k * Minkowski.metric u v - k u * k v : ℝ) : ℂ) -
      (ε : ℂ) * I * restC P ε (Minkowski.dot k k) * (Minkowski.metric u v : ℂ) := by
  let Y := update₃ P D
  have ha : ChainProof.ChainAdmissible Y := h.chain hd
  unfold vp vacuumPolarizationPart
  rw [show 2*1 = 2 from rfl, GradedProof.onePIPart_two_photon]
  change _ * Lepton.onePIFunction₂ { Y with ε } (Lepton.leptonFlavors Y noHeavy)
    0 2 2 ![] ![] ![k,-k] ![] ![] ![u,v] = _
  rw [Lepton.Proof.onePIFunction₂_leptonFlavors_zero_polarization,
    onePIFunction_vacuumPolarization]
  have hv := energyFirstIntegral_vacuumPolarizationIntegrand_eq
    (P := {Y with ε}) ha.hm ha.hM₁ ha.hM₂ ha.hPV₁ ha.hPV₂ hε k u v
  rw [hv, transC_eq h hε, restC_eq h hε]
  change (1/I) * (-I * ((P.e ^ 2 * D.d₃ 0 * (Minkowski.dot k k *
      Minkowski.metric u v - k u * k v) : ℝ) : ℂ) +
    (I * vpLoopEps P ε (Minkowski.dot k k) *
      ((Minkowski.dot k k * Minkowski.metric u v - k u * k v : ℝ) : ℂ) +
     (ε:ℂ) * vpExtraEps P ε (Minkowski.dot k k) * (Minkowski.metric u v:ℂ))) = _
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem light_eq (P : Params) (k : Momentum) (a b : Id) :
    light P k a b = (1 / I) * ((Minkowski.metric a b : ℂ) * photC P P.ε (Minkowski.dot k k)) := by
  unfold light photC OneLoop.photonPropagator
  push_cast
  rfl

/-- The part of the renormalized photon proportional to `k_a k_b`. -/
noncomputable def longPhoton (P : Params) (D : Ct) (k : Momentum) (a b : Id) : ℂ :=
  I * photC P P.ε (Minkowski.dot k k) ^ 2 * transC P D P.ε (Minkowski.dot k k) *
    ((Minkowski.lower k a : ℂ) * (Minkowski.lower k b : ℂ))

/-- **The metric and the longitudinal part of the renormalized photon.** -/
theorem renormalizedPhoton_split (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (k : Momentum)
    (a b : Id) :
    renormalizedPhoton P D k a b =
      light P k a b * gainC P D P.ε (Minkowski.dot k k) + longPhoton P D k a b := by
  unfold renormalizedPhoton Ring.dressed longPhoton gainC
  simp only [vp_eq h hd hε, light_eq, Fintype.sum_prod_type]
  set A := transC P D P.ε (Minkowski.dot k k)
  set B := restC P P.ε (Minkowski.dot k k)
  set F := photC P P.ε (Minkowski.dot k k)
  set s := Minkowski.dot k k
  have hI : (1 / I : ℂ) = -I := by simp
  rw [hI]
  simp only [Minkowski.lower]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, Minkowski.metric] <;> ring_nf <;>
    simp only [I_sq, I_pow_three, I_pow_four] <;> ring

end QED.FourLoop.Link

end
