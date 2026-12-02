/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliCov
import QED.Algebra.SandwichReduction

/-! # The spatial derivative indices in the set (d) Pauli projection -/

public section

open Complex Matrix Filter
open scoped Topology
open QED.Dirac QED.TwoLoop.Bridge QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDPauli

private noncomputable def sdTransversePauliWeight (m : ℝ) (a ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let p := restMomentum m
  let N := electronNumerator m p
  let P := pauliTransverseMetric m
  N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
    (∑ b, (P a b : ℂ) • gamma b) +
    N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N

private theorem sd_temporal_projector_weight_zero {m : ℝ} (hm : m ≠ 0) (a : Fin 4) :
    sdTransversePauliWeight m a 0 = 0 := by
  let N := electronNumerator m (restMomentum m)
  have hslash : slash (restMomentum m) = -((m : ℂ) • gamma 0) := by
    ext i j
    simp [slash, restMomentum, Minkowski.lower_eq, Fin.sum_univ_four]
  have hN : N * gamma 0 = N := by
    simp only [N, electronNumerator, hslash, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.neg_mul, QED.Dirac.gamma_zero_mul_gamma_zero]
    abel
  have hp : pauliTransverseMetric m a 0 = 0 := by
    have hm₂ : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    fin_cases a <;>
      simp [pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum,
        ← pow_two, hm₂]
  have hg : gammaLower 0 = -gamma 0 := by
    ext i j
    simp [gammaLower, Minkowski.metric]
  have hlow : (Minkowski.lower (restMomentum m + restMomentum m) 0 : ℂ) = -((m : ℂ) + m) := by
    simp [Minkowski.lower_eq, restMomentum]
  unfold sdTransversePauliWeight
  dsimp only
  rw [hp, hg, hlow]
  simp only [ofReal_zero, mul_zero, zero_smul, Matrix.zero_mul, add_zero,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_one]
  rw [hN]
  have hco : -(2 * (m : ℂ) ^ 2) * (-((m : ℂ) + m)) = (m : ℂ) * (4 * (m : ℂ) ^ 2) :=
    by ring
  rw [hco, smul_neg, neg_add_cancel, Matrix.zero_mul]

private theorem sd_covariantPauliValue_spatial_sum (e m : ℝ) (hm : m ≠ 0)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m W =
      (m : ℂ) * (∑ a, ∑ ρ ∈ (Finset.univ.erase 0),
        ∑ α, ∑ β, W a ρ α β * sdTransversePauliWeight m a ρ β α) /
        ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3 := by
  rw [covariantPauliValue_eq_transverse]
  simp only [sdTransversePauliWeight, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  congr 3
  exact Finset.sum_congr rfl fun a _ => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 4))]
    have h := sd_temporal_projector_weight_zero hm a
    change (∑ ρ ∈ Finset.univ.erase 0, ∑ α, ∑ β,
        W a ρ α β * sdTransversePauliWeight m a ρ β α) +
      (∑ α, ∑ β, W a 0 α β * sdTransversePauliWeight m a 0 β α) =
      ∑ ρ ∈ Finset.univ.erase 0, ∑ α, ∑ β,
        W a ρ α β * sdTransversePauliWeight m a ρ β α
    simp only [h, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- Entrywise convergence at the spatial derivative indices suffices for the
axis-averaged Pauli projection. -/
theorem sd_tendsto_covariantPauliValue_of_spatial {ι : Type*} {l : Filter ι}
    (e m : ℝ) (hm : m ≠ 0)
    (W : ι → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (V : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ a ρ, ρ ≠ 0 → ∀ α β, Tendsto (fun r => W r a ρ α β) l (𝓝 (V a ρ α β))) :
    Tendsto (fun r => covariantPauliValue e m (W r)) l (𝓝 (covariantPauliValue e m V)) := by
  simp_rw [sd_covariantPauliValue_spatial_sum e m hm]
  apply Tendsto.div_const
  apply Tendsto.div_const
  apply Tendsto.const_mul
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun ρ hρ => ?_
  refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
  exact (h a ρ (Finset.mem_erase.mp hρ).1 α β).mul_const _

end QED.ChainProof.SetDPauli

end
