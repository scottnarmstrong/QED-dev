/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Dual

/-!
# The projections see the sides next to the projector

`GammaRep.projection_eq_trace_shell`: the projections on the magnetic moment and on the charge
contain each side of the external vertex only next to its projector on the mass shell.

The projection on the magnetic moment contains the sides, their derivatives in the transfer, and the
derivatives of the two projectors. In dual numbers these are the second component of one product:
the two sides with their projectors, and between them the commutator of two gamma matrices
(`trace_snd_sandwich`). The rest is algebra of gamma matrices.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical
open scoped BigOperators Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

variable {𝔄 : Type}

/-- The dual number with given components. -/
private def dualPair (a da : 𝔄) : Dual 𝔄 := ⟨a, da⟩

/-- The first component of `dualPair`. -/
private theorem fst_dualPair (a da : 𝔄) : (dualPair a da).fst = a := rfl

/-- The second component of `dualPair`. -/
private theorem snd_dualPair (a da : 𝔄) : (dualPair a da).snd = da := rfl

variable {D : ℕ} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (R : GammaRep D 𝔄)

/-- A gamma matrix between two equal other ones is unchanged. -/
private theorem gamma_mul_gamma_mul_gamma {j μ : Fin D} (hne : j ≠ μ) :
    R.gamma j * R.gamma μ * R.gamma j = R.gamma μ := by
  rw [gamma_mul_gamma_of_ne R hne, neg_mul, mul_assoc, gamma_mul_self, mul_neg_one, neg_neg]

omit [NormedAlgebra ℂ 𝔄] in
/-- The second component obeys the product rule with multiplication in the algebra. -/
private theorem snd_mul_dual (U V : Dual 𝔄) :
    (U * V).snd = U.fst * V.snd + U.snd * V.fst := rfl

variable [NeZero D]

/-- The projector in dual numbers has the derivative `-γ_j`. -/
private theorem shellProj_dualLines (j : Fin D) : (R.dualLines j).shellProj =
    dualPair R.lines.shellProj (-R.gamma j) := by
  apply TrivSqZeroExt.ext <;> simp [LineAlgebra.shellProj, GammaRep.dualLines, GammaRep.lines,
    dualPair]

/-- The projector for the opposite product is the same matrix. -/
private theorem shellProj_opposite : R.opposite.lines.shellProj =
    MulOpposite.op R.lines.shellProj := by
  apply MulOpposite.unop_injective
  simp [LineAlgebra.shellProj, GammaRep.lines, GammaRep.opposite]

/-- The side before the external vertex times the projector. -/
private theorem mul_shellProj_dualLines (j : Fin D) (X : Dual 𝔄) {x : 𝔄} (hx : X.fst = x) :
    X * (R.dualLines j).shellProj =
      dualPair (x * R.lines.shellProj) (X.snd * R.lines.shellProj - x * R.gamma j) := by
  rw [shellProj_dualLines]
  apply TrivSqZeroExt.ext
  · change X.fst * R.lines.shellProj = x * R.lines.shellProj
    rw [hx]
  · change X.fst * (-R.gamma j) + X.snd * R.lines.shellProj =
      X.snd * R.lines.shellProj - x * R.gamma j
    rw [hx, mul_neg, add_comm, sub_eq_add_neg]

/-- The side behind the external vertex times the projector, back from the opposite product: the
projector stands on the left, and the derivative changes its sign. -/
private theorem reverseTransfer_mul_shellProj (j : Fin D) (Y : Dual 𝔄ᵐᵒᵖ) {y : 𝔄}
    (hy : Y.fst = MulOpposite.op y) :
    reverseTransfer (Y * (R.opposite.dualLines j).shellProj) =
      dualPair (R.lines.shellProj * y) (R.gamma j * y - R.lines.shellProj * Y.snd.unop) := by
  rw [shellProj_dualLines, shellProj_opposite]
  apply TrivSqZeroExt.ext
  · change (Y.fst * MulOpposite.op R.lines.shellProj).unop - 0 = R.lines.shellProj * y
    simp [hy, MulOpposite.unop_mul]
  · change (0 : 𝔄) -
      (Y.fst * (-MulOpposite.op (R.gamma j)) + Y.snd * MulOpposite.op R.lines.shellProj).unop =
        R.gamma j * y - R.lines.shellProj * Y.snd.unop
    simp only [hy, zero_sub, MulOpposite.unop_add, MulOpposite.unop_mul,
      MulOpposite.unop_neg, MulOpposite.unop_op, neg_mul]
    abel

/-- The commutator of two gamma matrices, times `-1 / 2`. -/
private def halfCommutator (j μ : Fin D) : 𝔄 :=
  (-1 / 2 : ℂ) • (R.gamma j * R.gamma μ - R.gamma μ * R.gamma j)

/-- The commutator between the projector and the derivative of the other projector. -/
private def projectorDerivative (j μ : Fin D) : 𝔄 :=
  R.lines.shellProj * halfCommutator R j μ * R.gamma j - R.gamma j * halfCommutator R j μ *
    R.lines.shellProj

/-- The commutator between the two projectors is half the outer factor of the first order in the
transfer. -/
private theorem shellProj_mul_halfCommutator (j μ : Fin D) :
    -(R.lines.shellProj * halfCommutator R j μ * R.lines.shellProj) =
    (1 / 2 : ℂ) • R.transferFactor j μ := by
  simp only [halfCommutator, GammaRep.transferFactor, mul_smul_comm, smul_mul_assoc, mul_sub,
    sub_mul, ← mul_assoc, neg_div, neg_smul, mul_neg, neg_mul, neg_neg]

omit [NeZero D] in
/-- The derivative of a trace with two projectors `h`, whose derivatives are `-k` and `k`: the
terms with a derivative of a projector and the terms with a derivative of a side. -/
private theorem trace_product_rule (n h k g y x dy dx : 𝔄) :
    R.trace (n * (h * y) * g * (dx * h - x * k) + n * (k * y - h * dy) * g * (x * h)) =
      R.trace ((h * n * k - k * n * h) * y * g * x) +
        R.trace (-(h * n * h) * (dy * g * x - y * g * dx)) := by
  simp only [mul_sub, sub_mul, neg_mul, map_add, map_sub, map_neg, ← mul_assoc]
  rw [R.trace_mul_comm (n * h * y * g * dx) h, R.trace_mul_comm (n * h * y * g * x) k,
    R.trace_mul_comm (n * k * y * g * x) h, R.trace_mul_comm (n * h * dy * g * x) h]
  simp only [← mul_assoc]
  abel

/-- The second component of the commutator between the two projected sides: a term with the
derivative of the projectors and a term of the first order in the transfer. -/
private theorem trace_snd_sandwich (j μ : Fin D) (Y : Dual 𝔄ᵐᵒᵖ) (X : Dual 𝔄) {y x : 𝔄}
    (hy : Y.fst = MulOpposite.op y) (hx : X.fst = x) :
    R.trace ((TrivSqZeroExt.inl (halfCommutator R j μ) *
      reverseTransfer (Y * (R.opposite.dualLines j).shellProj) *
        TrivSqZeroExt.inl (R.gamma μ) * (X * (R.dualLines j).shellProj) : Dual 𝔄).snd) =
      R.trace (projectorDerivative R j μ * y * R.gamma μ * x) +
        1 / 2 * R.trace
        (R.transferFactor j μ * (Y.snd.unop * R.gamma μ * x - y * R.gamma μ * X.snd)) := by
  rw [reverseTransfer_mul_shellProj R j Y hy, mul_shellProj_dualLines R j X hx]
  simp only [snd_mul_dual, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, fst_dualPair, snd_dualPair, zero_mul, mul_zero, zero_add, add_zero]
  rw [trace_product_rule, shellProj_mul_halfCommutator, smul_mul_assoc, map_smul, smul_eq_mul,
    projectorDerivative]

/-- The four products in `projectorDerivative`. -/
private theorem projectorDerivative_eq (j μ : Fin D) :
    projectorDerivative R j μ = (1 / 2 : ℂ) •
      (R.lines.shellProj * R.gamma μ * R.gamma j * R.gamma j - R.lines.shellProj *
        R.gamma j * R.gamma μ * R.gamma j -
        R.gamma j * R.gamma μ * R.gamma j * R.lines.shellProj +
          R.gamma j * R.gamma j * R.gamma μ * R.lines.shellProj) := by
  simp only [projectorDerivative, halfCommutator, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    ← mul_assoc, neg_div, neg_smul, mul_neg, neg_mul, smul_sub, smul_add]
  abel

/-- The outer factor without transfer: the gamma matrix between the two projectors, and the
derivatives of the projectors in the spatial directions. -/
private theorem restFactor_eq (μ : Fin D) :
    R.restFactor μ = ((D : ℂ) - 1) ^ 2 • (R.lines.shellProj * R.gamma μ * R.lines.shellProj) +
      ∑ j with j ≠ 0, projectorDerivative R j μ := by
  simp only [GammaRep.restFactor, projectorDerivative_eq, Finset.smul_sum]

/-- The projector at the left end of the trace moves to the right end. -/
private theorem trace_restFactor_leading (μ : Fin D) (y x : 𝔄) :
    R.trace (R.lines.shellProj * R.gamma μ * R.lines.shellProj * y * R.gamma μ * x) =
      R.trace (R.gamma μ * (R.lines.shellProj * y) * R.gamma μ * (x * R.lines.shellProj)) := by
  simpa only [mul_assoc] using R.trace_mul_comm R.lines.shellProj
    (R.gamma μ * R.lines.shellProj * y * R.gamma μ * x)

/-- The projection on the magnetic moment: the leading term and a sum over the directions of the
transfer. -/
private theorem momentTrace_eq (y x : 𝔄) (dy dx : Fin D → 𝔄) :
    R.momentTrace y x dy dx =
      ((D : ℂ) - 1) ^ 2 * ∑ μ,
        R.trace (R.gamma μ * (R.lines.shellProj * y) * R.gamma μ * (x * R.lines.shellProj)) +
        ∑ j with j ≠ 0, ∑ μ, (R.trace (projectorDerivative R j μ * y * R.gamma μ * x) +
          1 / 2 * R.trace
          (R.transferFactor j μ * (dy j * R.gamma μ * x - y * R.gamma μ * dx j))) := by
  simp only [GammaRep.momentTrace, restFactor_eq, add_mul, smul_mul_assoc, map_add, map_smul,
    smul_eq_mul, Finset.sum_mul, map_sum, trace_restFactor_leading]
  simp_rw [add_assoc, Finset.mul_sum _ _ (1 / 2 : ℂ), ← Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- The projector is twice an idempotent matrix. -/
private theorem shellProj_mul_shellProj : R.lines.shellProj * R.lines.shellProj =
    (2 : ℂ) • R.lines.shellProj := by
  simp only [LineAlgebra.shellProj, sub_mul, mul_sub, one_mul, mul_one, external_mul_external,
    two_smul]
  abel

/-- The leading term without photons: only the matrix `γ₀` contributes. -/
private theorem sum_trace_gamma_shellProj :
    ∑ μ, R.trace (R.gamma μ * R.lines.shellProj * R.gamma μ * R.lines.shellProj) =
      -(2 * R.trace R.lines.shellProj) := by
  have hcomm : R.gamma 0 * R.lines.shellProj = R.lines.shellProj * R.gamma 0 := by
    simp only [LineAlgebra.shellProj, GammaRep.lines, mul_sub, sub_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc]
  calc
    _ = R.trace (R.gamma 0 * R.lines.shellProj * R.gamma 0 * R.lines.shellProj) := by
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)
      intro μ _ hμ
      rw [show R.gamma μ * R.lines.shellProj * R.gamma μ * R.lines.shellProj =
          R.gamma μ * (R.lines.shellProj * R.gamma μ * R.lines.shellProj) by simp only [mul_assoc],
        shellProj_mul_gamma_mul_shellProj R hμ, mul_zero, map_zero]
    _ = _ := by
      rw [hcomm, mul_assoc R.lines.shellProj (R.gamma 0) (R.gamma 0), gamma_mul_self, mul_neg_one,
        neg_mul, shellProj_mul_shellProj, map_neg, map_smul, smul_eq_mul]

/-- For different directions `projectorDerivative` is minus the anticommutator of the projector and
the gamma matrix. -/
private theorem projectorDerivative_of_ne {j μ : Fin D} (hne : j ≠ μ) :
    projectorDerivative R j μ =
      -(R.lines.shellProj * R.gamma μ) - R.gamma μ * R.lines.shellProj := by
  have hpauli : halfCommutator R j μ = -(R.gamma j * R.gamma μ) := by
    rw [halfCommutator, gamma_mul_gamma_of_ne R hne.symm, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [projectorDerivative, hpauli, mul_neg, neg_mul,
    mul_assoc R.lines.shellProj (R.gamma j * R.gamma μ) (R.gamma j),
    gamma_mul_gamma_mul_gamma R hne, ← mul_assoc (R.gamma j) (R.gamma j) (R.gamma μ),
    gamma_mul_self, neg_neg, one_mul]

/-- For different directions the trace is twice the trace of the projector. -/
private theorem trace_projectorDerivative_of_ne {j μ : Fin D} (hne : j ≠ μ) :
    R.trace (projectorDerivative R j μ * R.gamma μ) = 2 * R.trace R.lines.shellProj := by
  have hrot : R.trace (R.gamma μ * R.lines.shellProj * R.gamma μ) = -R.trace R.lines.shellProj := by
    rw [R.trace_mul_comm (R.gamma μ * R.lines.shellProj) (R.gamma μ), ← mul_assoc, gamma_mul_self,
      neg_one_mul, map_neg]
  rw [projectorDerivative_of_ne R hne, sub_mul, neg_mul,
    mul_assoc R.lines.shellProj (R.gamma μ) (R.gamma μ), gamma_mul_self, mul_neg_one, neg_neg,
    map_sub, hrot]
  ring

/-- A constant, summed over all directions but one. -/
private theorem sum_erase_const (a : Fin D) (c : ℂ) :
    ∑ _ ∈ Finset.univ.erase a, c = ((D : ℂ) - 1) * c := by
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  simp [Finset.card_erase_of_mem, Nat.cast_sub hD, nsmul_eq_mul]

/-- The sum over all directions; the direction of the transfer itself gives zero. -/
private theorem sum_trace_projectorDerivative (j : Fin D) :
    ∑ μ, R.trace (projectorDerivative R j μ * R.gamma μ) =
    ((D : ℂ) - 1) * (2 * R.trace R.lines.shellProj) := by
  have hdiag : R.trace (projectorDerivative R j j * R.gamma j) = 0 := by
    simp [projectorDerivative, halfCommutator]
  calc
    _ = ∑ μ ∈ Finset.univ.erase j, R.trace (projectorDerivative R j μ * R.gamma μ) := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun μ => R.trace (projectorDerivative R j μ * R.gamma μ)) (Finset.mem_univ j),
        hdiag, add_zero]
    _ = ∑ _ ∈ Finset.univ.erase j, 2 * R.trace R.lines.shellProj := by
      refine Finset.sum_congr rfl (fun μ hμ => ?_)
      exact trace_projectorDerivative_of_ne R (Finset.ne_of_mem_erase hμ).symm
    _ = _ := sum_erase_const j _

/-- Without photons the magnetic moment is zero. -/
private theorem momentTrace_one_one : R.momentTrace 1 1 0 0 = 0 := by
  simp only [momentTrace_eq, mul_one, one_mul, Pi.zero_apply, zero_mul, mul_zero,
    sub_zero, map_zero, add_zero]
  rw [sum_trace_gamma_shellProj]
  simp_rw [sum_trace_projectorDerivative]
  rw [Finset.filter_ne', sum_erase_const]
  ring

/-- The projector at the left end is half the product of two projectors. -/
private theorem trace_external_eq_half (y x : 𝔄) :
    R.trace (R.lines.shellProj * y * R.lines.external * x) =
      1 / 2 * R.trace ((R.lines.shellProj * y) * R.lines.external * (x * R.lines.shellProj)) := by
  have hcyc : R.trace ((R.lines.shellProj * y) * R.lines.external * (x * R.lines.shellProj)) =
      R.trace ((R.lines.shellProj * R.lines.shellProj) * y * R.lines.external * x) := by
    simpa only [mul_assoc] using R.trace_mul_comm (R.lines.shellProj * y * R.lines.external * x)
      R.lines.shellProj
  rw [hcyc, shellProj_mul_shellProj]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- Without photons the charge is `1`, up to the factor `-4`. -/
private theorem trace_shellProj_mul_external (hD : Even D) :
    R.trace (R.lines.shellProj * R.lines.external) = -4 := by
  have htrq : R.trace R.lines.external = 0 := by
    change R.trace (Complex.I • R.gamma 0) = 0
    rw [map_smul, R.trace_gamma hD, smul_zero]
  rw [LineAlgebra.shellProj, sub_mul, one_mul, external_mul_external, map_sub, htrq, R.trace_one,
    zero_sub]

/-- **Both projections see each half only next to its projector.** -/
theorem GammaRep.projection_eq_trace_shell (hD : Even D) (R : GammaRep D 𝔄)
    (Y : Fin D → Dual 𝔄ᵐᵒᵖ) (X : Fin D → Dual 𝔄) (y x : 𝔄)
    (hYX : ∀ j ≠ 0, (Y j).fst = .op y ∧ (X j).fst = x) : let h := R.lines.shellProj
    R.momentTrace y x (fun j => (Y j).snd.unop) (fun j => (X j).snd) =
      ((D : ℂ) - 1) ^ 2 * ∑ μ, R.trace (R.gamma μ * (h * y) * R.gamma μ * (x * h)) +
      ∑ j with j ≠ 0, ∑ μ,
        R.trace ((.inl ((-1 / 2 : ℂ) • (R.gamma j * R.gamma μ - R.gamma μ * R.gamma j)) *
          reverseTransfer (Y j * (R.opposite.dualLines j).shellProj) * .inl (R.gamma μ) *
          (X j * (R.dualLines j).shellProj) : Dual 𝔄).snd) ∧
    R.trace (h * y * (Complex.I • R.gamma 0) * x) =
      1 / 2 * R.trace ((h * y) * (Complex.I • R.gamma 0) * (x * h)) ∧
    R.momentTrace 1 1 0 0 = 0 ∧ R.trace (h * (Complex.I • R.gamma 0)) = -4 := by
  dsimp only
  refine ⟨?_, trace_external_eq_half R y x, momentTrace_one_one R,
    trace_shellProj_mul_external R hD⟩
  rw [momentTrace_eq]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := hYX j (Finset.mem_filter.mp hj).2
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  exact (trace_snd_sandwich R j μ (Y j) (X j) h.1 h.2).symm

end

end QED.FourLoop.GroupV.SoftLimit
