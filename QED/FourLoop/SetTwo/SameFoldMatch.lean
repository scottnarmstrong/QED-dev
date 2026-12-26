/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFoldBubble

/-!
# The single-mass response of the actual summed Set C kernel reproduces the full squared dispersion
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_sq fourth_nn)
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold
namespace Folded
variable {q r u z s v : ℝ}
def mass (z : ℝ) := 4 / z^4
def factor (K : ℝ → ℝ) (z : ℝ) := K (mass z) / z^2
def plane (R : PV) (x : ℝ) (u : ℝ × ℝ) :=
  setCLambda x * applyTo (mixed R) (QFT.Fold.resolvent (setCKQ x)) u

theorem mass_pos (hz : z ∈ J) : 0 < mass z := div_pos (by norm_num) (pow_pos hz.1 _)
theorem supported (hz : z ∈ J) : 4 ≤ mass z :=
  (le_div_iff₀ (pow_pos hz.1 _)).mpr
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hz.1.le hz.2.le))

theorem resolvent_eq (hz : z ∈ J) (hq : 0 ≤ q) :
    QFT.Fold.resolvent q z = q/(q+mass z)/z^2 := by
  have hp := hz.1
  unfold QFT.Fold.resolvent mass
  field_simp

theorem resolvent_bound (hz : z ∈ J) (hq : 0 ≤ q) :
    |QFT.Fold.resolvent q z| ≤ √q := by
  have hp := hz.1
  have hh : 4*(z^2*√q) ≤ q*z^4+4 := by
    nlinarith only [sq_nonneg (z^2*√q-2),congrArg (· * z^4) (Real.sq_sqrt hq)]
  rw [QFT.Fold.resolvent,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg q)
  nlinarith only [ht,mul_nonneg (sq_nonneg z) hq,congrArg (z^2 * ·) (Real.sq_sqrt hq)]

theorem absolute (R : PV) : Integrable (Function.uncurry (plane R)) (μ.prod ν) := by
  have hi := (QFT.Fold.total (signed_profile R)).1
  have hm : AEStronglyMeasurable (Function.uncurry (plane R)) (μ.prod ν) := by
    refine aestronglyMeasurable_setCLambda.comp_fst.mul
      (hi.aestronglyMeasurable.comp_snd.mul (Measurable.aestronglyMeasurable ?_))
    unfold QFT.Fold.resolvent setCKQ
    fun_prop
  refine (Insert.vertex_size.1.mul_prod hi.abs).mono' hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually inside,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually ae_square] with u hu hv
  change ‖plane R u.1 u.2‖ ≤ QFT.Corner.lambdaRoot u.1 * |QFT.Fold.weight (mixed R) u.2|
  rw [Real.norm_eq_abs,plane,applyTo,abs_mul,abs_mul,QFT.Corner.lambdaRoot,
    mul_comm |QFT.Fold.weight (mixed R) u.2|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (resolvent_bound hv.1 (qnn hu)) (abs_nonneg _)) (abs_nonneg _)

theorem evaluate (R : PV) {u : ℝ × ℝ} (hu : u.1 ∈ J) :
    (∫ x, plane R x u ∂μ) = applyTo (mixed R) (factor setCKKernelPairSum) u := by
  rw [applyTo,factor,isSetCKStieltjes_proved _ (mass_pos hu),setCKStieltjes,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_div,← integral_const_mul]
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  dsimp only [plane,applyTo]
  rw [resolvent_eq hu (qnn hx)]
  ring

theorem representation (R : PV) :
    Integrable (applyTo (mixed R) (factor setCKKernelPairSum)) ν ∧
    fold (mixed R) (factor setCKKernelPairSum) = R.full := by
  have hi := absolute R
  have he := ae_square.mono fun _ h => evaluate R h.1
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [R.full_eq]
  refine (integral_congr_ae he).symm.trans ((integral_prod_symm _ hi).symm.trans
    ((integral_prod _ hi).trans ?_))
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change (∫ u, plane R x u ∂ν) = R.physical x
  simp only [plane,integral_const_mul,PV.physical]
  exact congrArg (setCLambda x * ·) (at_point R hx)

end Folded

end
end QED.ChainPilot.Same
end
