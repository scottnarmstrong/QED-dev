/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkLimit
public import QED.FourLoop.SetFour.RingSeparated
public import QED.FourLoop.SetFour.RingValue
import QED.FourLoop.SetFour.LinkKernel
import QED.FourLoop.Groups.LabelsL
import QED.FourLoop.Roster.SoftPhysical
import QED.FourLoop.Statement.KsProduct
import QED.ChainProof.SetDPauliDerivative

/-!
# The coefficient of group IV(a) from the limit at vanishing prescription

`TensorLimit X D h` says that the light-by-light diagrams with one renormalized photon converge,
at the pair `boostMomentum X.m Q`, `restMomentum X.m`, to the momentum transfer times `limitTensor`
when the prescription tends to zero. The Pauli projection of `limitTensor` at `Q = 0` is `ringValue`
(`limitTensor_zero`, `limitTensor_pauli`). By covariance and reality of the diagrams the projection
at every pair of momenta near the mass shell is then close to `ringValue`
(`photonAmplitude_value_of`), and the limit of the regulators gives the coefficient of the group
(`isOrderNineLimit_IVa_of`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace QED.FourLoop.Link

open QED.ChainProof QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest QED.ChainProof.SetDPauli
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.ChainPilot QED.ChainPilot.KS
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.FourLoop.Ring
open QED.TotalProof.Lbl (a1EightSetIVa)

variable {X : Params} {D : Ct}

/-- The limit of the light-by-light diagrams with one renormalized photon at the pair
`boostMomentum X.m Q`, `restMomentum X.m` is the momentum transfer times `limitTensor`. -/
def TensorLimit (X : Params) (D : Ct) (h : Physical X) : Prop :=
  ∀ Q, 0 < Q → Q < topQ X →
    Approaches (photonAmplitude X D (boostMomentum X.m Q) (restMomentum X.m)) fun ρ =>
      ∑ μ, (-(Minkowski.lower (boostMomentum X.m Q - restMomentum X.m) μ : ℂ)) •
        limitTensor h D Q μ ρ

/-- **The limit tensor at vanishing momentum transfer** in terms of the kernel at rest. -/
theorem limitTensor_zero (h : Physical X) (D : Ct) :
    limitTensor h D 0 = fun μ ρ => Matrix.of fun α β =>
      (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * ∫ ℓ, softTensor X (X.mass f) ℓ μ ρ α β *
        weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ) := by
  have hc := corner_eq h (ε := 0) (Q := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, (topQ_pos h).le⟩
  funext μ ρ
  ext α β
  simp only [limitTensor, Matrix.of_apply]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => congrArg _ ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ℓ => ?_)
  simp only [turned, path_eq, dressing, hc, shellQ_rest, photonLines, gainSum, photonSq,
    Fin.prod_univ_three, Fin.sum_univ_three, softTensor, Matrix.of_apply, weightC, softSq]
  ring

/-- The real part of the Pauli projection of the limit tensor at vanishing momentum transfer. -/
theorem limitTensor_pauli (h : Physical X) (hd : lower X D) :
    256 * π ^ 8 / X.e ^ 8 * (derivativePauliValue X.e X.m (limitTensor h D 0)).re =
      ringValue X := by
  rw [limitTensor_zero]
  exact ringValue_eq_softTensor h hd

/-- Covariance, mirror symmetry and reality of the light-by-light diagrams with one renormalized
photon. -/
theorem photonAmplitude_law (h : Physical X) (hd : lower X D) : Soft.Law photonAmplitude X D := by
  have hr : Soft.relation photonAmplitude X D =
      Soft.relation (raw (lookup Ledger.roster) .IVa) X D := by
    funext p' p V
    refine forall_congr fun μ => forall_congr fun i => forall_congr fun j => propext ?_
    refine tendsto_congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    rw [raw_IVa, shapeAmplitude_IVa h hd hε.1 hε.2]
  have H := Soft.job h.toRegulated hd (j := .IVa) (by decide) (by decide)
  exact ⟨hr ▸ H.cov, hr ▸ H.mirror, hr ▸ H.fixed⟩

/-- The Pauli projection at the pair `boostMomentum X.m Q`, `restMomentum X.m` converges to that of
the limit tensor when the momentum transfer tends to zero. -/
theorem tendsto_projection (h : Physical X) (hd : lower X D) (H : TensorLimit X D h) :
    Tendsto (Soft.projected photonAmplitude X D) (𝓝[>] 0)
      (𝓝 (derivativePauliValue X.e X.m (limitTensor h D 0))) := by
  refine tendsto_pauliAtCanonical_of_derivative h.he (photonAmplitude_law h hd).cov
    (continuous_limitTensor h D).continuousAt ?_
  filter_upwards [Ioo_mem_nhdsGT (topQ_pos h)] with Q hQ V hV ρ
  exact congrFun (Soft.unique hV (H Q hQ.1 hQ.2)) ρ

/-- The Pauli projection of the limit tensor at vanishing momentum transfer is real. -/
theorem limitTensor_real (h : Physical X) (hd : lower X D) (H : TensorLimit X D h) :
    (derivativePauliValue X.e X.m (limitTensor h D 0)).im = 0 := by
  have L := photonAmplitude_law h hd
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_projection h hd H)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q)
  have hf := L.fixed _ _ (L.cov.isPairQ_canonical hQ) _ (L.cov.lim_canonicalLimit hQ)
  have hu := QED.ChainProof.SetCPauli.re_formFactorProj₂_of_sharp (m := X.m)
    (p' := boostMomentum X.m Q) (p := restMomentum X.m)
    (Y := I • CovFamily.canonicalLimit (Soft.relation photonAmplitude X D) X.m Q) X.e
    (fun μ => by
      rw [Pi.smul_apply, QED.GradedProof.SE2Real.sharp_smul, hf, conj_I, neg_smul])
  rw [QED.ChainProof.SetCPauli.formFactorProj₂_const_smul, I_mul_re, neg_eq_zero] at hu
  exact hu.symm

/-- The Pauli projection of the limit tensor at vanishing momentum transfer, in the normalization of
the eighth-order coefficient, is `ringValue`. -/
theorem limitTensor_value (h : Physical X) (hd : lower X D) (H : TensorLimit X D h) :
    256 * (π : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * derivativePauliValue X.e X.m (limitTensor h D 0) =
      (ringValue X : ℂ) := by
  have he : ((derivativePauliValue X.e X.m (limitTensor h D 0)).re : ℂ) =
      derivativePauliValue X.e X.m (limitTensor h D 0) :=
    Complex.ext rfl (by rw [ofReal_im, limitTensor_real h hd H])
  rw [← limitTensor_pauli h hd, ← he]
  push_cast
  rfl

/-- **The value at fixed regulators.** If the diagrams converge to the momentum transfer times
`limitTensor` at the pairs `boostMomentum X.m Q`, `restMomentum X.m`, then at every pair of momenta
on the mass shell with a small momentum transfer the limit exists, and its Pauli form factor is
close to `ringValue X`. -/
theorem photonAmplitude_value_of (h : Physical X) (hd : lower X D) (H : TensorLimit X D h) {η : ℝ}
    (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (photonAmplitude X D p' p) V) ∧
      ∀ V, Approaches (photonAmplitude X D p' p) V →
        test X p' p V fun z => ‖z - (ringValue X : ℂ)‖ < η := by
  have L := photonAmplitude_law h hd
  set N : ℂ := 256 * (π : ℂ) ^ 8 / (X.e : ℂ) ^ 8 with hNdef
  have hN : 0 < ‖N‖ := norm_pos_iff.2 (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _
    (ofReal_ne_zero.2 Real.pi_ne_zero))) (pow_ne_zero _ (ofReal_ne_zero.2 h.he)))
  obtain ⟨Q, hQ, hu⟩ := L.cov.uniform_of_tendsto X.e (tendsto_projection h hd H) (η / ‖N‖)
    (div_pos hη hN)
  refine ⟨Q, hQ, fun p' p hs => ?_⟩
  have ht : IsPairQ X.m p' p := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  refine ⟨L.cov.exists' _ _ ht, fun V hV => ⟨(L.factors h.toRegulated ht hV).exists, ?_⟩⟩
  intro F hF
  have hf : F.2 = QED.OneLoop.formFactorProj₂ X.e X.m p' p V := by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair h.he h.hm.ne' hs.1 hs.2.1
      hs.2.2.2.2.1 hF]
  have hh := hu p' p ht hs.2.2.2.2.2 V hV
  rw [show observable X F = N * F.2 by rw [observable, hNdef, div_mul_eq_mul_div],
    ← limitTensor_value h hd H, ← mul_sub, norm_mul, hf, mul_comm]
  exact (lt_div_iff₀ hN).mp hh

/-- **The coefficient of group IV(a)**, if the diagrams at fixed regulators converge to the momentum
transfer times `limitTensor`. -/
theorem isOrderNineLimit_IVa_of
    (H : ∀ X D (h : Physical X), lower X D → TensorLimit X D h) :
    IsOrderNineLimit (fun C g => IsSetIVa C g) a1EightSetIVa := by
  refine isOrderNineLimit_IVa_iff_photon.2 fun P he hm η hη => ?_
  refine (KS.physical he hm).zip (ringValue_limit hm (half_pos hη)) ?_
  rintro X - - ⟨h, -⟩ hX
  refine ⟨h.toRegulated.lower_exists, fun D hd => ?_⟩
  obtain ⟨Q, hQ, hv⟩ := photonAmplitude_value_of h hd (H X D h hd) (half_pos hη)
  refine ⟨Q, hQ, fun p' p hs => ⟨(hv p' p hs).1, fun V hV => ?_⟩⟩
  refine ⟨((hv p' p hs).2 V hV).1, fun F hF => ?_⟩
  have h1 := ((hv p' p hs).2 V hV).2 F hF
  have h2 : ‖(ringValue X : ℂ) - (a1EightSetIVa : ℂ)‖ < η / 2 := by
    rwa [← ofReal_sub, norm_real, Real.norm_eq_abs]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (observable X F) (ringValue X : ℂ)
    (a1EightSetIVa : ℂ)
  linarith

end QED.FourLoop.Link

end
