module

public import QED.FourLoop.MuonTau.PhotonIIc.Profile

/-! Identification of the limiting folded kernel with the spacelike density. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainPilot.Same (qnn)
open ChainPilot.Same.Folded (mass factor resolvent_eq resolvent_bound mass_pos)
open ChainProof.SetCK
open ChainProof.SetCRegDisp
open QFT.Corner (μ J inside square both lambdaRoot)
open QFT.Fold

variable {h : ℝ → ℝ} {A : ℝ}

def foldedPlane (h : ℝ → ℝ) (x : ℝ) (u : ℝ × ℝ) :=
  Chain.setCLambda x * applyTo h (QFT.Fold.resolvent (setCKQ x)) u

theorem foldedPlane_integrable (hh : Suitable h A) :
    Integrable (Function.uncurry (foldedPlane h)) (μ.prod square) := by
  have hi := (QFT.Fold.total hh).1
  have hm : AEStronglyMeasurable (Function.uncurry (foldedPlane h)) (μ.prod square) := by
    refine aestronglyMeasurable_setCLambda.comp_fst.mul
      (hi.aestronglyMeasurable.comp_snd.mul (Measurable.aestronglyMeasurable ?_))
    unfold QFT.Fold.resolvent setCKQ
    fun_prop
  refine (ChainPilot.Insert.vertex_size.1.mul_prod hi.abs).mono' hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually inside,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually both] with u hu hv
  change ‖foldedPlane h u.1 u.2‖ ≤ lambdaRoot u.1 * |weight h u.2|
  rw [Real.norm_eq_abs, foldedPlane, applyTo, abs_mul, abs_mul, lambdaRoot,
    mul_comm |weight h u.2|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (resolvent_bound hv.1 (qnn hu)) (abs_nonneg _)) (abs_nonneg _)

theorem foldedPlane_mass {u : ℝ × ℝ} (hu : u.1 ∈ J) :
    (∫ x, foldedPlane h x u ∂μ) = applyTo h (factor setCKKernelPairSum) u := by
  rw [applyTo, factor, isSetCKStieltjes_proved _ (mass_pos hu), setCKStieltjes,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  simp only [foldedPlane, applyTo, resolvent_eq hu (qnn hx)]
  ring

/-- The folded kernel reads the square of the full signed transform. -/
theorem folded_representation (hh : Suitable h A) :
    fold h (factor setCKKernelPairSum) =
      ∫ x, Chain.setCLambda x * transform h (setCKQ x) ^ 2 ∂μ := by
  have hi := foldedPlane_integrable hh
  have he := both.mono fun _ hv => foldedPlane_mass (h := h) hv.1
  refine (integral_congr_ae he).symm.trans ((integral_prod_symm _ hi).symm.trans
    ((integral_prod _ hi).trans ?_))
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change (∫ u, foldedPlane h x u ∂square) =
    Chain.setCLambda x * transform h (setCKQ x)^2
  simp only [foldedPlane, integral_const_mul]
  exact congrArg (Chain.setCLambda x * ·) (square_formula hh (qnn hx)).2

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem Fermions.folded_dispersion (hf : Fermions P H) :
    fold (foldedProfile P H) (factor setCKKernelPairSum) = Family.IIc.dispersion P H := by
  rw [folded_representation hf.folded_suitable, Family.dispersion_eq,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change Chain.setCLambda x * transform (foldedProfile P H) (setCKQ x)^2 = _
  rw [hf.folded_transform (qnn hx), regulatedP_eq]
  simp only [Family.pvDensity, Family.density, vertexWeight_eq]

end QED.FourLoop.MuonTau

end

end
