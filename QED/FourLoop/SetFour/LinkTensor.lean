/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkMetric

/-!
# The amplitude with one renormalized photon near the prescription zero

At the pair `boostMomentum X.m Q`, `restMomentum X.m`, the Ward identity turns the metric part of
`photonAmplitude` into the light-by-light tensor contracted with the momentum transfer, a remainder
proportional to the prescription, and the total derivative of the triangles.
`tendsto_amplitude` gives the limit of the amplitude under two conditions on the diagrams: the total
derivative integrates to zero (`TotalZero`), and the longitudinal parts are integrable and add up
to a family with the limit zero (`LongZero`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul jointEnergyFirstIntegral_add
  jointEnergyFirstIntegral_const_mul)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.GradedProof.SE2 (jointEnergyFirstIntegral_sum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine QED.FourLoop.Ring

variable {X : Params} {D : Ct}

/-! ### The tensor and the remainder as rotated families -/

/-- The tensor with one renormalized photon, for complex loop momenta. -/
noncomputable def tensorFam (X : Params) (D : Ct) (μ ρ α β : Fin 4) (ω : Corner (topQ X))
    (w : CLoops) : ℂ :=
  (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * (tensorKer X.m (X.mass f) ω.1.1 (restMomentum X.m)
    (shellQ X.m ω.1.2) μ ρ α β w * dressing X D ω w)

/-- The remainder of the Ward identity with one renormalized photon. -/
noncomputable def remainderFam (X : Params) (D : Ct) (ρ α β : Fin 4) (ω : Corner (topQ X))
    (w : CLoops) : ℂ :=
  sdModelNorm X * ∑ f, (X.loopCoeff f : ℂ) * (remainderKer X.m (X.mass f) ω.1.1 (restMomentum X.m)
    (shellQ X.m ω.1.2) (sdRaisedDirection ρ) α β w * dressing X D ω w)

theorem rotates_tensorFam (h : Physical X) (D : Ct) (μ ρ α β : Fin 4) :
    Rotates (shellRoute X) (tensorFam X D μ ρ α β) :=
  Rotates.const_mul (Rotates.sum _ fun f _ => (rotates_derivative h D f μ ρ α β).const_mul _) _

theorem rotates_remainderFam (h : Physical X) (D : Ct) (ρ α β : Fin 4) :
    Rotates (shellRoute X) (remainderFam X D ρ α β) :=
  Rotates.const_mul (Rotates.sum _ fun f _ =>
    (rotates_remainder h (mass_ge h f) _ α β (tilt_dressing h D)).const_mul _) _

theorem limitTensor_eq (h : Physical X) (D : Ct) (Q : ℝ) (μ ρ α β : Fin 4) :
    I ^ 3 * ∫ ℓ, turned (shellRoute X) (tensorFam X D μ ρ α β) (corner h 0 Q) ℓ =
      limitTensor h D Q μ ρ α β := by
  have e : turned (shellRoute X) (tensorFam X D μ ρ α β) (corner h 0 Q) = fun ℓ =>
      (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * turned (shellRoute X) (fun ω w =>
        tensorKer X.m (X.mass f) ω.1.1 (restMomentum X.m) (shellQ X.m ω.1.2) μ ρ α β w *
          dressing X D ω w) (corner h 0 Q) ℓ := rfl
  rw [e, integral_const_mul, integral_finsetSum _ fun f _ =>
    ((rotates_derivative h D f μ ρ α β).flat _).const_mul _]
  simp only [integral_const_mul, limitTensor, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-! ### The Ward identity -/

theorem sum_fields (A : ℝ → ℂ) (ε : ℝ) :
    ∑ f, ((flavors { X with ε }).coeff f : ℂ) * A ((flavors { X with ε }).mass f) =
      ∑ f, (X.loopCoeff f : ℂ) * A (X.mass f) := by
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

section Ward

variable (h : Physical X) {ε Q : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hQ : Q ∈ Icc 0 (topQ X))
include h hε hQ

theorem derivative_fam (μ ρ α β : Fin 4) (ℓ : Fin 3 → Momentum) :
    sdModelDerivative { X with ε } (flavors { X with ε }) (restMomentum X.m) (shellQ X.m Q)
        (sdRaisedDirection ρ) α β (Dirac.gamma μ) ℓ *
      gainSum X D ε (shellQ X.m Q) (fun s => cv (ℓ s)) =
      (1 / I) * tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s) := by
  have hc := corner_eq h ⟨hε.1.le, hε.2⟩ hQ
  have e := derivative_eq (flavors { X with ε }) X hε.1 (restMomentum X.m) (shellQ X.m Q) μ ρ α β ℓ
  rw [sum_fields (fun M => tensorKer _ M ε (restMomentum X.m) (shellQ X.m Q) μ ρ α β
    (fun s => cv (ℓ s)) * photonLines X ε (shellQ X.m Q) fun s => cv (ℓ s))] at e
  have t : tensorFam X D μ ρ α β (corner h ε Q) (fun s => cv (ℓ s)) =
      (-(1 / I) * sdModelDerivative { X with ε } (flavors { X with ε }) (restMomentum X.m)
        (shellQ X.m Q) (sdRaisedDirection ρ) α β (Dirac.gamma μ) ℓ) *
        gainSum X D ε (shellQ X.m Q) (fun s => cv (ℓ s)) := by
    rw [e]
    simp only [tensorFam, dressing, hc, mul_assoc, Finset.sum_mul]
    rfl
  have hI : (1 / I : ℂ) = -I := by simp
  rw [t, hI]
  linear_combination (sdModelDerivative { X with ε } (flavors { X with ε }) (restMomentum X.m)
    (shellQ X.m Q) (sdRaisedDirection ρ) α β (Dirac.gamma μ) ℓ *
      gainSum X D ε (shellQ X.m Q) (fun s => cv (ℓ s))) * I_mul_I

theorem remainder_fam (ρ α β : Fin 4) (ℓ : Fin 3 → Momentum) :
    sdModelRemainder { X with ε } (flavors { X with ε }) (restMomentum X.m) (shellQ X.m Q)
        (sdRaisedDirection ρ) α β ℓ * gainSum X D ε (shellQ X.m Q) (fun s => cv (ℓ s)) =
      remainderFam X D ρ α β (corner h ε Q) fun s => cv (ℓ s) := by
  have hc := corner_eq h ⟨hε.1.le, hε.2⟩ hQ
  rw [remainder_eq (flavors { X with ε }) X hε.1,
    sum_fields (fun M => remainderKer _ M ε (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ)
    α β (fun s => cv (ℓ s)) * photonLines X ε (shellQ X.m Q) fun s => cv (ℓ s))]
  simp only [remainderFam, dressing, hc, mul_assoc, Finset.sum_mul]
  rfl

/-- **The Ward identity** for the metric part. -/
theorem metric_ward (ρ α β : Fin 4) (ℓ : Fin 3 → Momentum) :
    metricPart { X with ε } D (restMomentum X.m) (shellQ X.m Q) α β ρ ℓ =
      (∑ μ, (I * (Minkowski.lower (shellQ X.m Q) μ : ℂ)) *
        tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s)) +
      (-1) * (sdModelTotalDerivative { X with ε } (flavors X) (restMomentum X.m) (shellQ X.m Q)
        (sdRaisedDirection ρ) α β ℓ * gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) +
      ((ε : ℂ) * I) * remainderFam X D ρ α β (corner h ε Q) fun s => cv (ℓ s) := by
  have w := sd_wardModelKernels { X with ε } (flavors { X with ε }) hε.1 (restMomentum X.m)
    (shellQ X.m Q) (sdRaisedDirection ρ) ℓ α β
  rw [show Dirac.slash (sdRaisedDirection ρ) = Dirac.gamma ρ from sd_slash_raisedDirection ρ] at w
  have s := sd_modelDerivative_slash { X with ε } (flavors { X with ε }) hε.1 (restMomentum X.m)
    (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ
  have hd : (∑ μ, (I * (Minkowski.lower (shellQ X.m Q) μ : ℂ)) *
        tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s)) =
      -(sdModelDerivative { X with ε } (flavors { X with ε }) (restMomentum X.m) (shellQ X.m Q)
        (sdRaisedDirection ρ) α β (Dirac.slash (shellQ X.m Q)) ℓ *
          gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) := by
    rw [s, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_assoc (Minkowski.lower _ _ : ℂ), derivative_fam h hε hQ]
    have hI : (1 / I : ℂ) = -I := by simp
    rw [hI]
    ring
  rw [hd, ← remainder_fam h hε hQ, metricPart]
  refine (congrArg (· * _) w).trans ?_
  change (-sdModelDerivative _ _ _ _ _ _ _ _ _ - sdModelTotalDerivative _ _ _ _ _ _ _ _ +
    (ε : ℂ) * I * sdModelRemainder _ _ _ _ _ _ _ _) * gainSum X D ε (shellQ X.m Q) _ = _
  change _ = _ + (-1) * (sdModelTotalDerivative { X with ε } (flavors { X with ε }) _ _ _ _ _ _ * _)
    + _
  ring

end Ward

/-! ### The limit -/

/-- The total derivative of the triangles, times the factor of the photons, integrates to zero. -/
def TotalZero (X : Params) (D : Ct) (ε Q : ℝ) : Prop := ∀ ρ α β : Fin 4,
  jointEnergyFirstIntegrable 3 (fun ℓ => sdModelTotalDerivative { X with ε } (flavors X)
    (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ *
      gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) →
  jointEnergyFirstIntegral 3 (fun ℓ => sdModelTotalDerivative { X with ε } (flavors X)
    (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ *
      gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) = 0

/-- The longitudinal parts are integrable, and their sum tends to zero. -/
def LongZero (X : Params) (D : Ct) (p' p : Momentum) : Prop := ∀ t,
  (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i j, jointEnergyFirstIntegrable 3
    (onPhoton { X with ε } D i j (longPhoton { X with ε } D) p' p t)) ∧
  Tendsto (fun ε => ∑ i, ∑ j, jointEnergyFirstIntegral 3
    (onPhoton { X with ε } D i j (longPhoton { X with ε } D) p' p t)) (𝓝[>] 0) (𝓝 0)

theorem physical_eps (h : Physical X) (ε : ℝ) : Physical { X with ε } :=
  ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩

theorem amplitude_eq (h : Physical X) (hd : lower X D) {ε Q : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hQ : Q ∈ Icc 0 (topQ X)) (hT : TotalZero X D ε Q)
    (hL : LongZero X D (boostMomentum X.m Q) (restMomentum X.m)) (ρ α β : Fin 4) :
    photonAmplitude X D (boostMomentum X.m Q) (restMomentum X.m) ε ρ α β =
      (∑ μ, -(Minkowski.lower (shellQ X.m Q) μ : ℂ) * jointEnergyFirstIntegral 3 fun ℓ =>
        tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s)) -
      (ε : ℂ) * jointEnergyFirstIntegral 3 (fun ℓ =>
        remainderFam X D ρ α β (corner h ε Q) fun s => cv (ℓ s)) +
      (1 / I) * ∑ i, ∑ j, jointEnergyFirstIntegral 3 (onPhoton { X with ε } D i j
        (longPhoton { X with ε } D) (boostMomentum X.m Q) (restMomentum X.m) (α, β, ρ)) := by
  have h' := physical_eps h ε
  have hd' : lower { X with ε } D := hd
  have hl := (hL (α, β, ρ)).1 ε hε
  have hp : 0 < (shellRoute X).ε (corner h ε Q) :=
    hε.1.trans_eq (congrArg Prod.fst (corner_eq h ⟨hε.1.le, hε.2⟩ hQ)).symm
  have iM : jointEnergyFirstIntegrable 3
      (metricPart { X with ε } D (restMomentum X.m) (shellQ X.m Q) α β ρ) :=
    metric_integrable h' hd' hε.1 hε.2 _ _ α β ρ hl
  have iF (μ : Fin 4) := (rotates_tensorFam h D μ ρ α β).integrable _ hp
  have iF' := jointEnergyFirstIntegrable_sum' Finset.univ fun μ _ =>
    jointEnergyFirstIntegrable_const_mul (I * (Minkowski.lower (shellQ X.m Q) μ : ℂ)) (iF μ)
  have iR := jointEnergyFirstIntegrable_const_mul ((ε : ℂ) * I)
    ((rotates_remainderFam h D ρ α β).integrable _ hp)
  have iT : jointEnergyFirstIntegrable 3 fun ℓ => sdModelTotalDerivative { X with ε } (flavors X)
      (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ *
      gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s) := by
    refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun ℓ => ?_)).mp
      (jointEnergyFirstIntegrable_add (jointEnergyFirstIntegrable_add
        (jointEnergyFirstIntegrable_const_mul (-1) iM) iF') iR)
    rw [metric_ward h hε hQ]
    ring
  have key : jointEnergyFirstIntegral 3
      (metricPart { X with ε } D (restMomentum X.m) (shellQ X.m Q) α β ρ) =
      (∑ μ, (I * (Minkowski.lower (shellQ X.m Q) μ : ℂ)) * jointEnergyFirstIntegral 3 fun ℓ =>
        tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s)) +
      ((ε : ℂ) * I) * jointEnergyFirstIntegral 3 (fun ℓ =>
        remainderFam X D ρ α β (corner h ε Q) fun s => cv (ℓ s)) := by
    rw [show metricPart { X with ε } D (restMomentum X.m) (shellQ X.m Q) α β ρ = _ from
      funext (metric_ward h hε hQ ρ α β),
      jointEnergyFirstIntegral_add (jointEnergyFirstIntegrable_add iF'
        (jointEnergyFirstIntegrable_const_mul (-1) iT)) iR,
      jointEnergyFirstIntegral_add iF' (jointEnergyFirstIntegrable_const_mul (-1) iT),
      jointEnergyFirstIntegral_sum _ _ _ fun μ _ => iF μ, jointEnergyFirstIntegral_const_mul,
      jointEnergyFirstIntegral_const_mul, hT ρ α β iT, mul_zero, add_zero]
  have e := metric_sum h' hd' hε.1 hε.2 (boostMomentum X.m Q) (restMomentum X.m) α β ρ hl
  rw [photonAmplitude, Matrix.of_apply, e]
  change (1 / I) * (-jointEnergyFirstIntegral 3
    (metricPart { X with ε } D (restMomentum X.m) (shellQ X.m Q) α β ρ) + _) = _
  have hI : (1 / I : ℂ) = -I := by simp
  have hs : I * ∑ μ, (I * (Minkowski.lower (shellQ X.m Q) μ : ℂ)) * (jointEnergyFirstIntegral 3
      fun ℓ => tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s)) =
      ∑ μ, -(Minkowski.lower (shellQ X.m Q) μ : ℂ) * jointEnergyFirstIntegral 3 fun ℓ =>
        tensorFam X D μ ρ α β (corner h ε Q) fun s => cv (ℓ s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc, ← mul_assoc, I_mul_I, neg_one_mul]
  rw [key, hI, ← hs]
  linear_combination ((ε : ℂ) * jointEnergyFirstIntegral 3 (fun ℓ =>
        remainderFam X D ρ α β (corner h ε Q) fun s => cv (ℓ s))) * I_mul_I

/-- **The limit of the amplitude** when the prescription tends to zero. -/
theorem tendsto_amplitude (h : Physical X) (hd : lower X D) {Q : ℝ} (hQ : Q ∈ Icc 0 (topQ X))
    (hT : ∀ ε ∈ Ioc (0 : ℝ) 1, TotalZero X D ε Q)
    (hL : LongZero X D (boostMomentum X.m Q) (restMomentum X.m)) :
    Approaches (photonAmplitude X D (boostMomentum X.m Q) (restMomentum X.m)) fun ρ =>
      ∑ μ, (-(Minkowski.lower (boostMomentum X.m Q - restMomentum X.m) μ : ℂ)) •
        limitTensor h D Q μ ρ := by
  intro ρ α β
  have tF (μ : Fin 4) := (rotates_tensorFam h D μ ρ α β).tendsto h Q
  simp only [limitTensor_eq] at tF
  have t0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have t := ((tendsto_finsetSum Finset.univ fun μ _ => (tF μ).const_mul
    (-(Minkowski.lower (shellQ X.m Q) μ : ℂ))).sub
      (t0.mul ((rotates_remainderFam h D ρ α β).tendsto h Q))).add
      ((hL (α, β, ρ)).2.const_mul (1 / I))
  rw [zero_mul, sub_zero, mul_zero, add_zero] at t
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine t.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  exact (amplitude_eq h hd hε hQ (hT ε hε) hL ρ α β).symm

end QED.FourLoop.Link

end
