/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftWard
public import QED.FourLoop.SetOneD.ShiftLight
public import QED.FourLoop.SetOneD.ValueAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon counterterm is the subtraction at zero momentum

`subtraction`: the photon counterterm of the graphs with a single closed loop is the integral of
half the second derivative at zero of `tensorDensity`. Together with `euclideanForm_of_subtraction`
this proves `EuclideanForm` (`euclideanForm`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.WickModel QED.OrderNine QED.PowerCounting
open QED.Numerical.Level QED.FourLoop.Nested
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetANestedAt (spVec)
open QED.FourLoop.QuenchedLoop.Rows

namespace QED.FourLoop.QuenchedLoop.Euclid

noncomputable section

variable {X : Params}

/-! ### The terms of the density -/

/-- The four terms of the density, integrated term by term. -/
theorem combine (hX : Physical X) {p : ℝ × ℝ → ℝ} {q : ℝ → ℝ} (c d : ℝ)
    (hp : IntegrableOn (fun t => pairWeight X t * p t) quadrant)
    (hq : IntegrableOn (fun a => photonWeight X a * q a) (Ioi 0)) :
    IntegrableOn (fun t : ℝ × ℝ => pairWeight X t * (p t +
      (QuenchedLoop.massOne t.1 * q t.2 + QuenchedLoop.massOne t.2 * q t.1) / 2 +
      (QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2 * c +
      QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2 * d)) quadrant ∧
    ∫ t in quadrant, pairWeight X t * (p t +
      (QuenchedLoop.massOne t.1 * q t.2 + QuenchedLoop.massOne t.2 * q t.1) / 2 +
      (QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2 * c +
      QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2 * d) =
        (∫ t in quadrant, pairWeight X t * p t) +
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) *
          (∫ a in Ioi 0, photonWeight X a * q a) +
        (∫ t in quadrant, photonWeight X t.1 * photonWeight X t.2 *
          QuenchedLoop.massTwo t.1 t.2) * c +
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) ^ 2 * d := by
  have hm := massOne_integrable hX
  have h3 := (shiftOne_photon hX (someLower_spec hX.toRegulated)).1
  have j2 : IntegrableOn (fun t : ℝ × ℝ => (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * q t.2)) quadrant := by
    rw [IntegrableOn, quadrant_prod]
    exact hm.mul_prod hq
  have j4 : IntegrableOn (fun t : ℝ × ℝ => (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * QuenchedLoop.massOne t.2)) quadrant := by
    rw [IntegrableOn, quadrant_prod]
    exact hm.mul_prod hm
  have v2 : ∫ t in quadrant, (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * q t.2) =
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) *
          ∫ a in Ioi 0, photonWeight X a * q a := by
    rw [quadrant_prod]
    exact integral_prod_mul (fun a => photonWeight X a * QuenchedLoop.massOne a)
      (fun a => photonWeight X a * q a)
  have v4 : ∫ t in quadrant, (photonWeight X t.1 * QuenchedLoop.massOne t.1) *
      (photonWeight X t.2 * QuenchedLoop.massOne t.2) =
        (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) ^ 2 := by
    rw [quadrant_prod, sq]
    exact integral_prod_mul (fun a => photonWeight X a * QuenchedLoop.massOne a)
      (fun a => photonWeight X a * QuenchedLoop.massOne a)
  obtain ⟨s2, w2⟩ := quadrant_swap j2
  obtain ⟨s3, w3⟩ := quadrant_swap h3
  have e : (fun t : ℝ × ℝ => pairWeight X t * (p t +
      (QuenchedLoop.massOne t.1 * q t.2 + QuenchedLoop.massOne t.2 * q t.1) / 2 +
      (QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2 * c +
      QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2 * d)) = fun t : ℝ × ℝ =>
      ((pairWeight X t * p t +
        1 / 2 * ((photonWeight X t.1 * QuenchedLoop.massOne t.1) * (photonWeight X t.2 * q t.2) +
          (photonWeight X t.swap.1 * QuenchedLoop.massOne t.swap.1) *
            (photonWeight X t.swap.2 * q t.swap.2))) +
        (c / 2) * (photonWeight X t.1 * photonWeight X t.2 *
          QuenchedLoop.massTwo t.1 t.2 + photonWeight X t.swap.1 * photonWeight X t.swap.2 *
            QuenchedLoop.massTwo t.swap.1 t.swap.2)) +
        d * ((photonWeight X t.1 * QuenchedLoop.massOne t.1) *
          (photonWeight X t.2 * QuenchedLoop.massOne t.2)) := by
    funext t
    simp only [pairWeight, Prod.fst_swap, Prod.snd_swap]
    ring
  have i2 := (j2.add s2).const_mul (1 / 2)
  have i3 := (h3.add s3).const_mul (c / 2)
  have i4 := j4.const_mul d
  rw [e]
  refine ⟨((hp.add i2).add i3).add i4, ?_⟩
  refine (integral_add ((hp.add i2).add i3) i4).trans ?_
  have a1 := integral_add (hp.add i2) i3
  have a2 := integral_add hp i2
  have a3 := integral_add j2 s2
  have a4 := integral_add h3 s3
  simp only [Pi.add_apply] at a1 a2 a3 a4 ⊢
  rw [a1, a2, integral_const_mul, integral_const_mul, integral_const_mul, a3, a4, w2, w3, v2, v4]
  ring

/-- The second derivative of the density at zero momentum. -/
theorem density_second (hX : Physical X) (a : Fin 4) :
    ∀ᵐ t ∂(volume.restrict quadrant), iteratedDeriv 2 (tensorDensityAt a X t) 0 =
      iteratedDeriv 2 (loopTensorAt a X 2 0 ![t.1, t.2]) 0 +
      (QuenchedLoop.massOne t.1 * iteratedDeriv 2 (loopTensorAt a X 1 1 ![t.2]) 0 +
        QuenchedLoop.massOne t.2 * iteratedDeriv 2 (loopTensorAt a X 1 1 ![t.1]) 0) / 2 +
      (QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2 *
        iteratedDeriv 2 (loopTensorAt a X 0 1 ![]) 0 +
      QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2 *
        iteratedDeriv 2 (loopTensorAt a X 0 2 ![]) 0 := by
  have h2 := (one_photon_jet hX a).2.1
  have hr := hX.toRegulated
  have f1 : ∀ᵐ t : ℝ × ℝ ∂(volume.restrict quadrant), Jet (loopTensorAt a X 1 1 ![t.1])
      (iteratedDeriv 2 (loopTensorAt a X 1 1 ![t.1]) 0) := by
    rw [quadrant_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h2
  have f2 : ∀ᵐ t : ℝ × ℝ ∂(volume.restrict quadrant), Jet (loopTensorAt a X 1 1 ![t.2])
      (iteratedDeriv 2 (loopTensorAt a X 1 1 ![t.2]) 0) := by
    rw [quadrant_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [(two_photon_jet hX a).2.1, f1, f2] with t j j1 j2
  have j3 := (no_photon_jet hr a (r := 1) (.inl rfl)).2
  have j4 := (no_photon_jet hr a (r := 2) (.inr rfl)).2
  have key := ((j.add (((j2.const_mul (QuenchedLoop.massOne t.1)).add
    (j1.const_mul (QuenchedLoop.massOne t.2))).const_mul (1 / 2))).add
      (j3.const_mul ((QuenchedLoop.massTwo t.1 t.2 + QuenchedLoop.massTwo t.2 t.1) / 2))).add
        (j4.const_mul (QuenchedLoop.massOne t.1 * QuenchedLoop.massOne t.2))
  have e := (key.congr (g := tensorDensityAt a X t) (Eventually.of_forall fun κ => by
    rw [tensorDensityAt]
    ring)).second
  rw [e]
  ring

/-- **The integrated density near zero momentum.** -/
theorem density_jet (hX : Physical X) (a : Fin 4) :
    IntegrableOn (fun t => pairWeight X t * iteratedDeriv 2 (tensorDensityAt a X t) 0) quadrant ∧
      ∃ F : ℝ → ℝ, Jet F (∫ t in quadrant, pairWeight X t *
          iteratedDeriv 2 (tensorDensityAt a X t) 0) ∧
        ∀ κ, 0 < κ → F κ = ∫ t in quadrant, pairWeight X t * tensorDensityAt a X t κ := by
  obtain ⟨-, -, i1, J1⟩ := two_photon_jet hX a
  obtain ⟨-, -, i2, J2⟩ := one_photon_jet hX a
  have hr := hX.toRegulated
  have J3 := (no_photon_jet hr a (r := 1) (.inl rfl)).2
  have J4 := (no_photon_jet hr a (r := 2) (.inr rfl)).2
  obtain ⟨hi, hv⟩ := combine hX (iteratedDeriv 2 (loopTensorAt a X 0 1 ![]) 0)
    (iteratedDeriv 2 (loopTensorAt a X 0 2 ![]) 0) i1 i2
  have hd : ∀ᵐ t ∂(volume.restrict quadrant), _ :=
    (density_second hX a).mono fun t ht => congrArg (pairWeight X t * ·) ht
  refine ⟨hi.congr (hd.mono fun t ht => ht.symm), _, ?_, fun κ hκ =>
    (density_integral a hX hκ).2.symm⟩
  rw [integral_congr_ae hd, hv]
  have key := ((J1.add (J2.const_mul
    (∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a))).add (J3.const_mul
      (∫ t in quadrant, photonWeight X t.1 * photonWeight X t.2 *
        QuenchedLoop.massTwo t.1 t.2))).add (J4.const_mul
          ((∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a) ^ 2))
  exact key

/-- **The component along the external momentum vanishes**, integrated over the photons. -/
theorem density_leg (hX : Physical X) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 4) :
    ∫ t in quadrant, pairWeight X t * tensorDensityAt 1 X t κ = 0 := by
  have hr := hX.toRegulated
  have ha : |κ| < 1 / 4 := by rwa [abs_of_pos h0]
  have z1 : ∫ t in quadrant, pairWeight X t * loopTensorAt 1 X 2 0 ![t.1, t.2] κ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(two_photon_jet hX 1).1] with t ht
    rw [leg_zero hr inserts_two (plainLoop_long hr long_two) h0.ne' (ht κ ha), mul_zero,
      Pi.zero_apply]
  have z2 : ∫ a in Ioi 0, photonWeight X a * loopTensorAt 1 X 1 1 ![a] κ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(one_photon_jet hX 1).1] with t ht
    rw [leg_zero hr inserts_one (plainLoop_long hr long_one) h0.ne' (ht κ ha), mul_zero,
      Pi.zero_apply]
  have z3 := leg_zero hr inserts_mass (plainLoop_mass hr) h0.ne'
    ((no_photon_jet hr 1 (r := 1) (.inl rfl)).1 κ ha)
  have z4 := leg_zero hr inserts_masses (plainLoop_masses hr) h0.ne'
    ((no_photon_jet hr 1 (r := 2) (.inr rfl)).1 κ ha)
  rw [(density_integral 1 hX h0).2, z1, z2, z3, z4]
  ring

/-! ### The counterterm -/

theorem limitAt_eq (hX : Physical X) {D : Ct} (hD : lower X D) {K : ℝ} (hK : 0 ≤ K)
    (μ ν : Fin 4) : limitAt X D (spVec K) μ ν = Complex.I * loopSum X D (spVec K) μ ν -
      ((X.e ^ 6 * (quenchedShare X D).2 : ℝ) : ℂ) * GradedProof.VP2.vpT (spVec K) μ ν := by
  refine tendsto_nhds_unique (limitAt_tendsto hX hD ?_ μ ν) (quenched_limit hX hD ?_)
  · rw [ChainProof.SetANestedAt.dot_spVec hK]
    exact hK
  · simpa [spVec] using hX.hm

/-- **The photon counterterm is the subtraction at zero momentum.** -/
theorem subtraction (hX : Physical X) : Subtraction X := by
  have hD := someLower_spec hX.toRegulated
  have hm := hX.hm
  have he : X.e ≠ 0 := hX.toRegulated.he
  have hu : coupling X ≠ 0 := by
    unfold coupling
    have := Real.pi_ne_zero
    positivity
  set d := X.e ^ 6 * (quenchedShare X (someLower X)).2 with hd
  obtain ⟨hi, F, hF, hv⟩ := density_jet hX 2
  have ht (t : ℝ × ℝ) : tensorDensityAt 2 X t = tensorDensity X t :=
    funext (tensorDensityAt_two X t)
  simp only [ht] at hi hF hv
  have t1 {K : ℝ} (hK : 0 ≤ K) : GradedProof.VP2.vpT (spVec K) 1 1 = 0 := by
    rw [GradedProof.VP2.vpT, ChainProof.SetANestedAt.dot_spVec hK]
    simp [spVec, Minkowski.metric, Real.mul_self_sqrt hK]
  have t2 {K : ℝ} (hK : 0 ≤ K) : GradedProof.VP2.vpT (spVec K) 2 2 = (K : ℂ) := by
    rw [GradedProof.VP2.vpT, ChainProof.SetANestedAt.dot_spVec hK]
    simp [spVec, Minkowski.metric]
  have hs : ∀ᶠ K : ℝ in 𝓝[>] 0, (limitAt X (someLower X) (spVec K) 1 1).re = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < (X.m / 4) ^ 2 by positivity)] with K hK
    have hκ : 0 < √K / X.m := div_pos (Real.sqrt_pos.mpr hK.1) hm
    have hκ' : √K / X.m < 1 / 4 := by
      rw [div_lt_iff₀ hm]
      have := (Real.sqrt_lt' (by positivity)).mpr hK.2
      linarith
    have v := (total_value 1 hX hD hκ).2
    have e : X.m ^ 2 * (√K / X.m) ^ 2 = K := by
      rw [div_pow, Real.sq_sqrt hK.1.le]
      field_simp
    rw [density_leg hX hκ hκ', mul_zero, e] at v
    rw [limitAt_eq hX hD hK.1.le, t1 hK.1.le, mul_zero, sub_zero, v]
  have hl := light_small hX hD hs
  have hk : Tendsto (fun κ : ℝ => X.m ^ 2 * κ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun κ : ℝ => X.m ^ 2 * κ ^ 2) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
      exact mul_pos (pow_pos hm 2) (pow_pos hκ 2)
  have hq : Tendsto (fun κ : ℝ => F κ / κ ^ 2) (𝓝[>] 0) (𝓝 (d / coupling X ^ 3)) := by
    have h1 := ((hl.comp hk).add_const d).div_const (coupling X ^ 3)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have hK : 0 ≤ X.m ^ 2 * κ ^ 2 := by positivity
    have v := (total_value 2 hX hD hκ).2
    simp only [tensorDensityAt_two] at v
    rw [Function.comp_apply, limitAt_eq hX hD hK, t2 hK, Complex.sub_re, v, ← hv κ hκ,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
    ring
  have hC := hF.of_quotient hq
  refine ⟨hi, fun s hs => ?_⟩
  have hK : 0 ≤ X.m ^ 2 * s := by positivity
  rw [t2 hK, ← Complex.ofReal_mul, Complex.ofReal_re, hC]
  field_simp
  rw [hd]

/-- **The Euclidean form of the regulated polarization with a single closed loop.** -/
theorem euclideanForm : EuclideanForm :=
  euclideanForm_of_subtraction fun _ hX => subtraction hX

end

end QED.FourLoop.QuenchedLoop.Euclid
end
