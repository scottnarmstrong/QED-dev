/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.Antidiag.Nat

/-!
# Unwinding the Dyson recursions

The recursions `G = H + G X`, `H = J + Y H`, `J = V + Q J` (products are convolutions in the order)
determine `G`, `H`, `J` order by order, and the solutions depend continuously on the data.
-/

@[expose] public section

open Filter Topology Finset Matrix

namespace QED.GradedProof.Lande

/-- `4 × 4` complex matrices. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The solution of `G = H + G X`. -/
noncomputable def solveIn (H X : ℕ → Mat) (K : ℕ) : Mat :=
  H K + ∑ i : Fin K, solveIn H X i * X (K - i)
termination_by K
decreasing_by exact i.2

/-- The solution of `H = J + Y H`. -/
noncomputable def solveOut (J Y : ℕ → Mat) (K : ℕ) : Mat :=
  J K + ∑ i : Fin K, Y (K - i) * solveOut J Y i
termination_by K
decreasing_by exact i.2

/-- The solution of `J = V + Q J`, where `Q` acts on the vector index. -/
noncomputable def solvePhoton (V : ℕ → Fin 4 → Mat) (Q : ℕ → Fin 4 → Fin 4 → ℂ) (K : ℕ) :
    Fin 4 → Mat :=
  fun μ => V K μ + ∑ i : Fin K, ∑ ν, Q (K - i) ν μ • solvePhoton V Q i ν
termination_by K
decreasing_by exact i.2

/-- A convolution whose second factor vanishes at order `0` runs over the lower orders. -/
theorem sum_antidiagonal_eq_sum_fin {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (K : ℕ)
    (h : f K 0 = 0) : ∑ p ∈ antidiagonal K, f p.1 p.2 = ∑ i : Fin K, f i (K - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f, sum_range_succ, Nat.sub_self, h, add_zero,
    ← Fin.sum_univ_eq_sum_range fun i => f i (K - i)]

variable {N : ℕ}

theorem eq_solveIn {G H X : ℕ → Mat} (h0 : X 0 = 0)
    (h : ∀ K ≤ N, G K = H K + ∑ p ∈ antidiagonal K, G p.1 * X p.2) (K : ℕ) (hK : K ≤ N) :
    G K = solveIn H X K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rw [solveIn, h K hK, sum_antidiagonal_eq_sum_fin (fun i j => G i * X j) K (by simp [h0])]
    exact congrArg _ (Fintype.sum_congr _ _ fun i => by rw [ih i i.2 (i.2.le.trans hK)])

theorem eq_solveOut {H J Y : ℕ → Mat} (h0 : Y 0 = 0)
    (h : ∀ K ≤ N, H K = J K + ∑ p ∈ antidiagonal K, Y p.2 * H p.1) (K : ℕ) (hK : K ≤ N) :
    H K = solveOut J Y K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rw [solveOut, h K hK, sum_antidiagonal_eq_sum_fin (fun i j => Y j * H i) K (by simp [h0])]
    exact congrArg _ (Fintype.sum_congr _ _ fun i => by rw [ih i i.2 (i.2.le.trans hK)])

theorem eq_solvePhoton {J V : ℕ → Fin 4 → Mat} {Q : ℕ → Fin 4 → Fin 4 → ℂ} (h0 : Q 0 = 0)
    (h : ∀ K ≤ N, ∀ μ, J K μ = V K μ + ∑ p ∈ antidiagonal K, ∑ ν, Q p.2 ν μ • J p.1 ν)
    (K : ℕ) (hK : K ≤ N) : J K = solvePhoton V Q K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    funext μ
    rw [solvePhoton, h K hK μ,
      sum_antidiagonal_eq_sum_fin (fun i j => ∑ ν, Q j ν μ • J i ν) K (by simp [h0])]
    exact congrArg _ (Fintype.sum_congr _ _ fun i => by rw [ih i i.2 (i.2.le.trans hK)])

section Limits

variable {α : Type*} {l : Filter α}

theorem tendsto_solveIn {H X : ℕ → α → Mat} {H₀ X₀ : ℕ → Mat}
    (hH : ∀ K ≤ N, Tendsto (H K) l (𝓝 (H₀ K))) (hX : ∀ K ≤ N, Tendsto (X K) l (𝓝 (X₀ K)))
    (K : ℕ) (hK : K ≤ N) :
    Tendsto (fun x => solveIn (H · x) (X · x) K) l (𝓝 (solveIn H₀ X₀ K)) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    simp only [solveIn.eq_1 _ _ K]
    exact (hH K hK).add (tendsto_finsetSum _ fun i _ =>
      (ih i i.2 (i.2.le.trans hK)).mul (hX _ ((Nat.sub_le _ _).trans hK)))

theorem tendsto_solveOut {J Y : ℕ → α → Mat} {J₀ Y₀ : ℕ → Mat}
    (hJ : ∀ K ≤ N, Tendsto (J K) l (𝓝 (J₀ K))) (hY : ∀ K ≤ N, Tendsto (Y K) l (𝓝 (Y₀ K)))
    (K : ℕ) (hK : K ≤ N) :
    Tendsto (fun x => solveOut (J · x) (Y · x) K) l (𝓝 (solveOut J₀ Y₀ K)) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    simp only [solveOut.eq_1 _ _ K]
    exact (hJ K hK).add (tendsto_finsetSum _ fun i _ =>
      (hY _ ((Nat.sub_le _ _).trans hK)).mul (ih i i.2 (i.2.le.trans hK)))

theorem tendsto_solvePhoton {V : ℕ → α → Fin 4 → Mat} {Q : ℕ → α → Fin 4 → Fin 4 → ℂ}
    {V₀ : ℕ → Fin 4 → Mat} {Q₀ : ℕ → Fin 4 → Fin 4 → ℂ}
    (hV : ∀ K ≤ N, ∀ μ, Tendsto (fun x => V K x μ) l (𝓝 (V₀ K μ)))
    (hQ : ∀ K ≤ N, ∀ ν μ, Tendsto (fun x => Q K x ν μ) l (𝓝 (Q₀ K ν μ)))
    (K : ℕ) (hK : K ≤ N) (μ : Fin 4) :
    Tendsto (fun x => solvePhoton (V · x) (Q · x) K μ) l (𝓝 (solvePhoton V₀ Q₀ K μ)) := by
  induction K using Nat.strong_induction_on generalizing μ with
  | _ K ih =>
    simp only [solvePhoton.eq_1 _ _ K]
    exact (hV K hK μ).add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun ν _ =>
      (hQ _ ((Nat.sub_le _ _).trans hK) ν μ).smul (ih i i.2 (i.2.le.trans hK) ν))

end Limits

/-- Insertions that annihilate the spinor do not contribute. -/
theorem solveIn_mulVec {H X : ℕ → Mat} {u : Fin 4 → ℂ} {K : ℕ} (hX : ∀ j ≤ K, X j *ᵥ u = 0) :
    solveIn H X K *ᵥ u = H K *ᵥ u := by
  rw [solveIn, add_mulVec, sum_mulVec, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [← mulVec_mulVec, hX _ (Nat.sub_le _ _), mulVec_zero]

theorem vecMul_solveOut {J Y : ℕ → Mat} {w : Fin 4 → ℂ} {K : ℕ} (hY : ∀ j ≤ K, w ᵥ* Y j = 0) :
    w ᵥ* solveOut J Y K = w ᵥ* J K := by
  rw [solveOut, vecMul_add, vecMul_sum, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [← vecMul_vecMul, hY _ (Nat.sub_le _ _), zero_vecMul]

end QED.GradedProof.Lande

end
