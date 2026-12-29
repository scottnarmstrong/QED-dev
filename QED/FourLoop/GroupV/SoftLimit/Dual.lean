/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# The line algebras of the matrices and of their dual numbers

`GammaRep.isRegular_lines`: the gamma matrices with their propagators are a regular line algebra in
every even dimension, and so are the dual numbers over them.

* The denominator of a propagator is at least the height, and at least the square of the norm of the
  momentum (`le_norm_denominator`). So a line has one pole in the height.
* The second component of a line in dual numbers is a line, a spatial gamma matrix and a line. It
  has two denominators, but the matrix between the projectors is zero
  (`GammaRep.shellProj_mul_gamma_mul_shellProj`), and only one pole is left.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep
open TrivSqZeroExt (inl inr fst snd)

section Lines

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

variable (R : GammaRep D 𝔄)

/-- The slashed momentum of a line. -/
private theorem slash_external_sub (K : Momentum D) :
    R.slash (GammaRep.external - K) = R.lines.external - R.lines.slash K := by
  classical
  simp only [GammaRep.slash, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  congr 1
  change ∑ μ : Fin D, GammaRep.external μ • R.gamma μ = Complex.I • R.gamma 0
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [GammaRep.external]
  · intro μ _ hμ
    simp [GammaRep.external, hμ]

/-- The square of the slashed external momentum is `1`. -/
theorem GammaRep.external_mul_external : R.lines.external * R.lines.external = 1 := by
  change (Complex.I • R.gamma 0) * (Complex.I • R.gamma 0) = 1
  rw [smul_mul_smul_comm, Complex.I_mul_I, R.gamma_mul_self]
  simp

/-- The slashed external momentum anticommutes with the spatial gamma matrices. -/
theorem GammaRep.external_mul_gamma {j : Fin D} (hj : j ≠ 0) :
    R.lines.external * R.gamma j = -(R.gamma j * R.lines.external) := by
  change (Complex.I • R.gamma 0) * R.gamma j = -(R.gamma j * (Complex.I • R.gamma 0))
  rw [smul_mul_assoc, mul_smul_comm, R.gamma_mul_gamma_of_ne hj.symm, smul_neg]

/-- The projector is not zero, because its trace is `4`. -/
private theorem shellProj_ne_zero (hD : Even D) : R.lines.shellProj ≠ 0 := by
  intro hh
  have hv : R.trace R.lines.shellProj = 4 := by
    change R.trace (1 - Complex.I • R.gamma 0) = 4
    simp [R.trace_one, R.trace_gamma hD]
  rw [hh, map_zero] at hv
  norm_num at hv

/-- A spatial gamma matrix between two projectors on the mass shell is zero. -/
theorem GammaRep.shellProj_mul_gamma_mul_shellProj {j : Fin D} (hj : j ≠ 0) :
    R.lines.shellProj * R.gamma j * R.lines.shellProj = 0 := by
  have hmove : (1 - R.lines.external) * R.gamma j = R.gamma j * (1 + R.lines.external) := by
    rw [sub_mul, mul_add, one_mul, mul_one, external_mul_gamma R hj, sub_neg_eq_add]
  have hprod : (1 + R.lines.external) * (1 - R.lines.external) = 0 := by
    simp only [mul_sub, mul_one, add_mul, one_mul, external_mul_external R]
    abel
  rw [LineAlgebra.shellProj, hmove, mul_assoc, hprod, mul_zero]

/-- The denominator of a line. -/
private def denominator (K : Momentum D) : ℂ := 1 + sqNorm (GammaRep.external - K)

/-- The real part of the denominator in terms of the real parts of the momentum and its height. -/
private theorem re_denominator (K : Momentum D) (hK : IsInStrip 1 K) :
    (denominator K).re = (∑ μ, (K μ).re ^ 2) + 2 * height K - height K ^ 2 := by
  classical
  have hre (μ : Fin D) : ((GammaRep.external - K : Momentum D) μ).re ^ 2 = (K μ).re ^ 2 := by
    by_cases hμ : μ = 0 <;> simp [GammaRep.external, Pi.sub_apply, Complex.sub_re, hμ]
  have him : (∑ μ, ((GammaRep.external - K : Momentum D) μ).im ^ 2) = (1 - height K) ^ 2 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [GammaRep.external, height, Pi.sub_apply, Complex.sub_im]
    · intro μ _ hμ
      simp [GammaRep.external, Pi.sub_apply, hμ, hK.2.2 μ hμ]
  have hsq (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    simp only [pow_two, Complex.mul_re]
  simp only [denominator, sqNorm, Complex.add_re, Complex.one_re, Complex.re_sum, hsq,
    Finset.sum_sub_distrib, hre, him]
  ring

/-- The denominator is at least the height and at least the square of the norm of the momentum. -/
private theorem le_norm_denominator (K : Momentum D) (hK : IsInStrip 1 K) :
    height K ≤ ‖denominator K‖ ∧ ‖K‖ ^ 2 ≤ ‖denominator K‖ := by
  have hb : height K ^ 2 ≤ height K :=
    pow_two (height K) ▸ mul_le_of_le_one_right hK.1.le hK.2.1
  have hsum : (∑ μ, (K μ).re ^ 2) + height K ≤ ‖denominator K‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [re_denominator K hK]
    linarith
  have hnonneg : 0 ≤ ∑ μ, (K μ).re ^ 2 :=
    Finset.sum_nonneg fun μ _ => sq_nonneg (K μ).re
  refine ⟨by linarith, ?_⟩
  obtain ⟨μ, hμ⟩ := (IsGreatest.pi_norm K).1
  change ‖K μ‖ = ‖K‖ at hμ
  rw [← hμ, Complex.sq_norm, Complex.normSq_apply]
  have hr : (K μ).re ^ 2 ≤ ∑ ν, (K ν).re ^ 2 :=
    Finset.single_le_sum (fun ν _ => sq_nonneg (K ν).re) (Finset.mem_univ μ)
  have hi : (K μ).im ^ 2 ≤ height K := by
    by_cases h : μ = 0
    · simpa [h, height] using hb
    · simp [hK.2.2 μ h, hK.1.le]
  linarith

/-- A line is minus the inverse of `1 + external - slash K`, from both sides. -/
private theorem line_mul_inverse (K : Momentum D) (hK : IsInStrip 1 K) :
    R.lines.line K * (1 + R.lines.external - R.lines.slash K) = -1 ∧
    (1 + R.lines.external - R.lines.slash K) * R.lines.line K = -1 := by
  let x := R.slash (GammaRep.external - K)
  have hx : 1 + R.lines.external - R.lines.slash K = 1 + x := by
    rw [show x = R.lines.external - R.lines.slash K from slash_external_sub R K, add_sub_assoc]
  have hsq : (1 : 𝔄) - x * x = denominator K • (1 : 𝔄) := by
    rw [show x * x = -(sqNorm (GammaRep.external - K)) • (1 : 𝔄) from slash_mul_slash R _,
      neg_smul, sub_neg_eq_add, denominator, add_smul, one_smul]
  have hL : (1 - x) * (1 + x) = denominator K • (1 : 𝔄) := by
    rw [← hsq]
    noncomm_ring
  have hR : (1 + x) * (1 - x) = denominator K • (1 : 𝔄) := by
    rw [← hsq]
    noncomm_ring
  have hd : denominator K ≠ 0 := norm_pos_iff.mp (hK.1.trans_le (le_norm_denominator K hK).1)
  have hs : R.lines.line K = -( (denominator K)⁻¹ • (1 - x)) := rfl
  rw [hx, hs, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hL, hR,
    smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact ⟨rfl, rfl⟩

/-- The norm of a slashed vector is at most a constant times the norm of the vector. -/
private theorem norm_slash_le (K : Momentum D) :
    ‖R.lines.slash K‖ ≤ (∑ μ, ‖R.gamma μ‖) * ‖K‖ := by
  calc
    ‖R.lines.slash K‖ ≤ ∑ μ, ‖K μ • R.gamma μ‖ := norm_sum_le _ _
    _ ≤ ∑ μ, ‖K‖ * ‖R.gamma μ‖ := by
      exact Finset.sum_le_sum fun μ _ =>
        (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm K μ) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- A line as the projector plus the slashed momentum, over the denominator. -/
private theorem line_eq_smul (K : Momentum D) :
    R.lines.line K = -( (denominator K)⁻¹ • (R.lines.shellProj + R.lines.slash K)) := by
  change -( (denominator K)⁻¹ • (1 - R.slash (GammaRep.external - K))) = _
  rw [slash_external_sub, LineAlgebra.shellProj]
  congr 2
  abel

/-- A line has one pole in the height. -/
private theorem norm_line_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, IsInStrip 1 K → ‖R.lines.line K‖ * height K ≤ C * aspect K := by
  let G := ∑ μ, ‖R.gamma μ‖
  let H := ‖R.lines.shellProj‖ + G
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH : 0 ≤ H := add_nonneg (norm_nonneg _) hG
  refine ⟨H, hH, fun K hK => ?_⟩
  have hd := (le_norm_denominator K hK).1
  have hi : ‖(denominator K)⁻¹‖ * height K ≤ 1 := by
    rw [norm_inv, inv_mul_eq_div]
    exact (div_le_one (hK.1.trans_le hd)).2 hd
  have ha : 1 + ‖K‖ ≤ aspect K := by
    unfold aspect
    gcongr
    exact (le_div_iff₀ hK.1).2 (mul_le_of_le_one_right (norm_nonneg _) hK.2.1)
  calc
    ‖R.lines.line K‖ * height K ≤ (‖(denominator K)⁻¹‖ * ‖R.lines.shellProj +
        R.lines.slash K‖) * height K := by
      rw [line_eq_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right
        (norm_smul_le ((denominator K)⁻¹) (R.lines.shellProj + R.lines.slash K)) hK.1.le
    _ = (‖(denominator K)⁻¹‖ * height K) * ‖R.lines.shellProj + R.lines.slash K‖ := by ring
    _ ≤ ‖R.lines.shellProj‖ + G * ‖K‖ := by
      calc
        _ ≤ 1 * ‖R.lines.shellProj + R.lines.slash K‖ :=
          mul_le_mul_of_nonneg_right hi (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_slash_le R K))
    _ ≤ H * (1 + ‖K‖) := by
      dsimp [H]
      nlinarith [mul_nonneg (norm_nonneg R.lines.shellProj) (norm_nonneg K)]
    _ ≤ H * aspect K := mul_le_mul_of_nonneg_left ha hH

omit [NormedAlgebra ℂ 𝔄] in
/-- The norm of a product of three matrices. -/
private theorem norm_mul_three (a b c : 𝔄) : ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The numerator of two lines with a spatial gamma matrix between them has no term of degree zero
in the momentum. -/
private theorem norm_numerator_mul_gamma_mul_numerator_le (j : Fin D) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K,
      ‖(R.lines.shellProj + R.lines.slash K) * R.gamma j *
        (R.lines.shellProj + R.lines.slash K)‖ ≤ C * (‖K‖ * (1 + ‖K‖)) := by
  let G := ∑ μ, ‖R.gamma μ‖
  let H := ‖R.lines.shellProj‖
  let J := ‖R.gamma j‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH : 0 ≤ H := norm_nonneg _
  have hJ : 0 ≤ J := norm_nonneg _
  refine ⟨G * J * (2 * H + G), by positivity, fun K => ?_⟩
  let L := R.lines.slash K
  have hsplit : (R.lines.shellProj + L) * R.gamma j * (R.lines.shellProj + L) =
      L * R.gamma j * R.lines.shellProj + R.lines.shellProj * R.gamma j * L +
        L * R.gamma j * L := by
    simp only [add_mul, mul_add, shellProj_mul_gamma_mul_shellProj R hj, zero_add]
    abel
  have hL : ‖L‖ ≤ G * ‖K‖ := norm_slash_le R K
  change ‖(R.lines.shellProj + L) * R.gamma j * (R.lines.shellProj + L)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖L * R.gamma j * R.lines.shellProj‖ + ‖R.lines.shellProj * R.gamma j * L‖ +
        ‖L * R.gamma j * L‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ G * ‖K‖ * J * H + H * J * (G * ‖K‖) + G * ‖K‖ * J * (G * ‖K‖) := by
      refine add_le_add (add_le_add ((norm_mul_three _ _ _).trans ?_)
        ((norm_mul_three _ _ _).trans ?_)) ((norm_mul_three _ _ _).trans ?_) <;> gcongr
    _ = G * J * (2 * H + G) * (‖K‖ * (1 + ‖K‖)) -
        G * J * (G * ‖K‖ + 2 * H * ‖K‖ ^ 2) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- An inequality between real numbers: `d` is the denominator, `b` the height, `t` the norm of the
momentum. -/
private theorem mul_div_sq_mul_le {b d t : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (ht : 0 ≤ t) (htd : t ^ 2 ≤ d) :
    (t * (1 + t) / d ^ 2) * b ≤ 1 + t / b := by
  have hd : 0 < d := hb.trans_le hbd
  have h₁ : t * b ^ 2 ≤ t * d ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbd 2) ht
  have h₂ : t ^ 2 * b ^ 2 ≤ b * d ^ 2 := calc
    _ ≤ d * b ^ 2 := mul_le_mul_of_nonneg_right htd (sq_nonneg _)
    _ = b * (d * b) := by ring
    _ ≤ b * d ^ 2 := by rw [pow_two]; gcongr
  apply le_of_mul_le_mul_right _ hb
  rw [add_mul, one_mul, div_mul_cancel₀ _ hb.ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hd 2)).2
  linarith only [h₁, h₂, show t * (1 + t) * b * b = t * b ^ 2 + t ^ 2 * b ^ 2 by ring,
    show (b + t) * d ^ 2 = b * d ^ 2 + t * d ^ 2 by ring]

/-- Two lines with a spatial gamma matrix between them have only one pole in the height. -/
private theorem norm_line_mul_gamma_mul_line_le (j : Fin D) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, IsInStrip 1 K →
      ‖R.lines.line K * R.gamma j * R.lines.line K‖ * height K ≤ C * aspect K := by
  obtain ⟨C, hC, hbound⟩ := norm_numerator_mul_gamma_mul_numerator_le R j hj
  refine ⟨C, hC, fun K hK => ?_⟩
  let x := R.lines.shellProj + R.lines.slash K
  let δ := denominator K
  have hformula : R.lines.line K * R.gamma j * R.lines.line K =
      (δ⁻¹ * δ⁻¹) • (x * R.gamma j * x) := by
    rw [line_eq_smul, neg_mul, neg_mul_neg, smul_mul_assoc, smul_mul_smul_comm]
  obtain ⟨hb, ht_sq⟩ := le_norm_denominator K hK
  calc
    _ ≤ (‖δ‖⁻¹ * ‖δ‖⁻¹) * ‖x * R.gamma j * x‖ * height K := by
      rw [hformula]
      simpa only [Complex.norm_mul, norm_inv] using
        mul_le_mul_of_nonneg_right (norm_smul_le (δ⁻¹ * δ⁻¹) (x * R.gamma j * x)) hK.1.le
    _ ≤ (‖δ‖⁻¹ * ‖δ‖⁻¹) * (C * (‖K‖ * (1 + ‖K‖))) * height K := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound K) (by positivity)) hK.1.le
    _ = C * ((‖K‖ * (1 + ‖K‖) / ‖δ‖ ^ 2) * height K) := by
      rw [div_eq_mul_inv, pow_two, mul_inv_rev]
      ring
    _ ≤ C * aspect K :=
      mul_le_mul_of_nonneg_left (mul_div_sq_mul_le hK.1 hb (norm_nonneg _) ht_sq) hC

end Lines

section DualAlgebra

variable {𝔄 : Type} [NormedRing 𝔄]

/-- The second component of a product of dual numbers. -/
private theorem snd_mul_dual (x y : TrivSqZeroExt 𝔄 𝔄) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

variable [NormedAlgebra ℂ 𝔄] {D : ℕ} [NeZero D] (R : GammaRep D 𝔄)

/-- The slashed vectors in dual numbers have only a first component. -/
private theorem slash_dualLines (j : Fin D) (K : Momentum D) :
    (R.dualLines j).slash K = inl (R.lines.slash K) := by
  simp only [LineAlgebra.slash, GammaRep.lines, GammaRep.dualLines, TrivSqZeroExt.inl_sum,
    TrivSqZeroExt.inl_smul]

/-- A line in dual numbers is minus the inverse of `1 + external - slash K`, from both sides. -/
private theorem dualLines_mul_inverse (j : Fin D) (K : Momentum D) (hK : IsInStrip 1 K) :
    (R.dualLines j).line K * (1 + (R.dualLines j).external - (R.dualLines j).slash K) = -1 ∧
    (1 + (R.dualLines j).external - (R.dualLines j).slash K) * (R.dualLines j).line K = -1 := by
  obtain ⟨hL, hR⟩ := line_mul_inverse R K hK
  rw [slash_dualLines]
  constructor <;> apply TrivSqZeroExt.ext <;>
    simp only [GammaRep.dualLines, TrivSqZeroExt.fst_mul, snd_mul_dual, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, add_zero, zero_add,
      sub_zero, neg_zero, ← show R.lines.external = Complex.I • R.gamma 0 from rfl]
  · exact hL
  · rw [mul_assoc (R.lines.line K * R.gamma j), hL, mul_neg, mul_one, add_neg_cancel]
  · exact hR
  · rw [← mul_assoc (1 + R.lines.external - R.lines.slash K) (R.lines.line K * R.gamma j)
        (R.lines.line K), ← mul_assoc (1 + R.lines.external - R.lines.slash K), hR]
    simp only [neg_mul, one_mul, neg_add_cancel]

/-- **The matrices and the dual numbers over them are regular line algebras**, in every even
dimension. -/
theorem GammaRep.isRegular_lines (hD : Even D) (R : GammaRep D 𝔄) :
    R.lines.IsRegular ∧ ∀ j ≠ 0, (R.dualLines j).IsRegular := by
  obtain ⟨C, _, hC⟩ := norm_line_le R
  refine ⟨⟨external_mul_external R, shellProj_ne_zero R hD, line_mul_inverse R, C, hC⟩, ?_⟩
  intro j hj
  obtain ⟨J, _, hJ⟩ := norm_line_mul_gamma_mul_line_le R j hj
  refine ⟨?_, ?_, dualLines_mul_inverse R j, C + J, ?_⟩
  · apply TrivSqZeroExt.ext
    · simp only [GammaRep.dualLines, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one]
      exact external_mul_external R
    · simp only [GammaRep.dualLines, snd_mul_dual, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_one,
        ← show R.lines.external = Complex.I • R.gamma 0 from rfl, external_mul_gamma R hj,
        neg_add_cancel]
  · intro h
    apply shellProj_ne_zero R hD
    have hf := congrArg fst h
    simp only [LineAlgebra.shellProj, GammaRep.dualLines, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero, TrivSqZeroExt.fst_zero] at hf
    exact hf
  · intro K hK
    have heq : ‖(R.dualLines j).line K‖ = ‖R.lines.line K‖ +
        ‖R.lines.line K * R.gamma j * R.lines.line K‖ := by
      simp [TrivSqZeroExt.norm_def, GammaRep.dualLines]
    rw [heq, add_mul, add_mul]
    exact add_le_add (hC K hK) (hJ K hK)

end DualAlgebra

end

end QED.FourLoop.GroupV.SoftLimit
