/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftCurve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control at fixed regulators with the physical order-nine normalization
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Soft
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}
open QED.PowerCounting QED.ChainProof.SetEFixed QED.Dirac QED.Graded
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli QED.OneLoop
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open Matrix QED.ChainProof.RepsIntBB
variable {Y : Amplitude} {Z : ℂ}
open QED.ChainPilot.Marked.Coil.Panel.Ports

def reading (P : Params) (Z : ℂ) : ℝ :=
  256 * Real.pi^8 / P.e^8 * (Z / Unity.divisor P).re

theorem Law.real (H : Law Y P D) (h : PiecePauli P.m (value Y P D) Z) :
    (Z / Unity.divisor P).im = 0 := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (H.projection h)
  change Tendsto (fun q => (projected Y P D q).im) _ _ at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q)
  have hV := H.cov.lim_canonicalLimit hQ
  have hf := H.fixed _ _ (H.cov.isPairQ_canonical hQ) _ hV
  have hu := re_formFactorProj₂_of_sharp (m:=P.m) (p':=boostMomentum P.m Q)
    (p:=restMomentum P.m) (Y:=I • CovFamily.canonicalLimit (relation Y P D) P.m Q) P.e
    (fun μ => by rw [Pi.smul_apply,QED.GradedProof.SE2Real.sharp_smul,hf,conj_I,neg_smul])
  rw [formFactorProj₂_const_smul,I_mul_re,neg_eq_zero] at hu
  exact hu.symm

theorem Law.exact (H : Law Y P D) (h : PiecePauli P.m (value Y P D) Z) :
    (reading P Z:ℂ) = Joint.normalization P * (Z / Unity.divisor P) := by
  have he : ((Z / Unity.divisor P).re : ℂ) = Z / Unity.divisor P :=
    Complex.ext rfl (by rw [ofReal_im,H.real h])
  simp only [reading,Joint.normalization,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat,he]

theorem Law.at_reading (H : Law Y P D) (hp : Regulated P)
    (h : PiecePauli P.m (value Y P D) Z) {η : ℝ} (hη : 0 < η) :
    At Y (reading P Z) η P D := by
  have hN : 0 < ‖Joint.normalization P‖ := by
    rw [norm_pos_iff,Joint.normalization]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr
      Real.pi_ne_zero))) (pow_ne_zero _ (ofReal_ne_zero.mpr hp.he))
  obtain ⟨Q,hQ,hu⟩ := H.cov.uniform_of_tendsto P.e (H.projection h)
    (η/‖Joint.normalization P‖) (div_pos hη hN)
  refine ⟨Q,hQ,fun p' p hs => ?_⟩
  have ht : IsPairQ P.m p' p := ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩
  obtain ⟨V,hv⟩ := H.cov.exists' _ _ ht
  obtain ⟨F,hF⟩ := (H.factors hp ht hv).exists
  refine ⟨V,F,hv,hF,?_⟩
  have he : F.2 = formFactorProj₂ P.e P.m p' p V := by
    rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2.1 hF]
  have hh := hu p' p ht hs.2.2.2.2.2 V hv
  rw [show observable P F = Joint.normalization P * F.2 by
    rw [observable,Joint.normalization,div_mul_eq_mul_div],H.exact h,← mul_sub,norm_mul,he,mul_comm]
  exact (lt_div_iff₀ hN).mp hh
end
end QED.OrderNine.Campaign.Soft
end
