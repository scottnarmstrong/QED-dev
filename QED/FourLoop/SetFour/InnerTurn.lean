/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRegulators
public import QED.FourLoop.SetFour.InnerTurnMatrix

/-!
# Group IV(d): the cyclic permutations of the axes

A cyclic permutation of the four Euclidean axes is a similarity of the gamma matrices
(`InnerTurnMatrix.lean`). It follows that a permutation of the axes of all momenta moves the
indices of the light-by-light tensor (`box_turn`) and of the leading part of the open line
(`lineLead_turn`).

`sum_leadReg_turn`: the leading part of the integrand at large momenta has the weights `1 / 4` and
three times `-1 / 12` for the four axes, so its sum over the four cyclic permutations is zero at
every point.
-/

public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE slashE numE castE)

namespace QED.FourLoop.InnerLight

variable {V W : Spin}

/-! ### The closed loop -/

private theorem ringWord_conj (h : W * V = 1) (H S : Fin 4 → Spin) :
    ringWord (fun j => V * H j * W) (fun j => V * S j * W) = ringWord H S := by
  simp only [ringWord, ← conj_mul h, conj_trace h]

private theorem conj_update {m : ℕ} (S : Fin m → Spin) (i : Fin m) (A : Spin) :
    (fun j => V * Function.update S i A j * W) =
      Function.update (fun j => V * S j * W) i (V * A * W) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem ringWord₂_conj (h : W * V = 1) {n : Fin 4}
    (hg : ∀ μ, V * gammaE μ * W = gammaE (μ + n)) (H S : Fin 4 → Spin) :
    ringWord₂ (fun j => V * H j * W) (fun j => V * S j * W) = ringWord₂ H S := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight n)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← ringWord_conj h H, conj_update, conj_update, hg]
  rfl

private theorem conj_vec (A B C D : Spin) : (fun j => V * (![A, B, C, D] : Fin 4 → Spin) j * W) =
    ![V * A * W, V * B * W, V * C * W, V * D * W] := by
  funext j; fin_cases j <;> rfl

private theorem ringWord₄_conj (h : W * V = 1) {n : Fin 4}
    (hg : ∀ μ, V * gammaE μ * W = gammaE (μ + n)) (H : Fin 4 → Spin) :
    ringWord₄ (fun j => V * H j * W) = ringWord₄ H := by
  unfold ringWord₄
  rw [← Equiv.sum_comp (Equiv.addRight n)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight n)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← ringWord_conj h H, ← ringWord_conj h H, ← ringWord_conj h H]
  simp only [conj_vec, hg, Equiv.coe_addRight]

theorem sqC_turn (v : Fin 4 → ℂ) (n : Fin 4) : sqC (fun μ => v (μ + n)) = sqC v :=
  Equiv.sum_comp (Equiv.addRight n) fun μ => v μ ^ 2

private theorem ringMom_turn (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (n j : Fin 4) :
    ringMom o (fun i μ => k i (μ + n)) j = fun μ => ringMom o k j (μ + n) := by
  funext μ; simp [ringMom]

private theorem ringMean_turn (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ)
    (n : Fin 4) :
    ringMean o (fun i μ => k i (μ + n)) x = fun μ => ringMean o k x (μ + n) := by
  funext μ; simp [ringMean, ringMom_turn]

private theorem ringTerm_turn (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) (n : Fin 4) :
    ringTerm o (fun i μ => k i (μ + n)) ν x = ringTerm o k (fun j => ν j + n) x := by
  obtain ⟨V, W, h1, h2, h3⟩ := exists_turn n
  have hD : ringDen o (fun i μ => k i (μ + n)) x = ringDen o k x := by
    simp only [ringDen, ringMom_turn, ringMean_turn, sqC_turn]
  have hS (j : Fin 4) : numE 1 (ringMom o k j - ringMean o k x) =
      V * numE 1 (ringMom o (fun i μ => k i (μ + n)) j -
        ringMean o (fun i μ => k i (μ + n)) x) * W := by
    rw [ringMom_turn, ringMean_turn]
    exact (conj_numE h1 h3 1 (ringMom o k j - ringMean o k x)).symm
  simp only [ringTerm, hD, hS, ← h3]
  rw [ringWord_conj h2, ringWord₂_conj h2 h3, ringWord₄_conj h2 h3]

/-- A cyclic permutation of the axes of the photon momenta moves the indices of the tensor. -/
theorem box_turn (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (n : Fin 4) :
    box (fun j μ => k j (μ + n)) ν = box k fun j => ν j + n := by
  have h0 (σ : Equiv.Perm (Fin 3)) (x : Fin 4 → ℝ) :
      ringTerm (order σ) 0 ν x = ringTerm (order σ) 0 (fun j => ν j + n) x :=
    ringTerm_turn (order σ) 0 ν x n
  simp only [box, ringTerm_turn, h0]

/-! ### The leading part of the open line -/

private theorem lineWord_conj (h : W * V = 1) {n : Fin 4}
    (hg : ∀ μ, V * gammaE μ * W = gammaE (μ + n)) (ν : Fin 4 → Fin 4) (X : Fin 3 → Spin) :
    lineWord (fun j => ν j + n) (fun j => V * X j * W) = V * lineWord ν X * W := by
  simp only [lineWord, ← hg, conj_mul h]

private theorem lineOne_conj (h : W * V = 1) {n : Fin 4}
    (hg : ∀ μ, V * gammaE μ * W = gammaE (μ + n)) (ν : Fin 4 → Fin 4) (S : Fin 3 → Spin)
    (μ : Fin 4) :
    lineOne (fun j => V * S j * W) (fun j => ν j + n) (μ + n) = V * lineOne S ν μ * W := by
  simp only [lineOne, Finset.mul_sum, Finset.sum_mul, ← lineWord_conj h hg, conj_update,
    conj_mul h, hg]

/-- A cyclic permutation of the axes moves the indices of the leading part of the open line. -/
theorem lineLead_turn (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) (μ n : Fin 4) :
    lineLead (turn n a) ν μ = lineLead a (fun j => ν j + n) (μ + n) := by
  obtain ⟨V, W, h1, h2, h3⟩ := exists_turn n
  have hS (j : Fin 3) : ((sqC (castE (a j)) + 1)⁻¹ : ℂ) • slashE (castE (a j)) =
      V * (((sqC (castE (turn n a j)) + 1)⁻¹ : ℂ) • slashE (castE (turn n a j))) * W := by
    have e : castE (turn n a j) = fun μ => castE (a j) (μ + n) := rfl
    rw [e, sqC_turn, Matrix.mul_smul, Matrix.smul_mul, conj_slashE h3]
  simp only [lineLead, hS]
  rw [lineOne_conj h2 h3, ← h3, ← conj_mul h2, conj_trace h2]

/-- The weights of the four axes have sum zero. -/
private theorem sum_weights (f : Fin 4 → ℂ) :
    ∑ n, (1 / 4 * f (0 + n) - 1 / 12 * ∑ l : Fin 3, f (l.succ + n)) = 0 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  change (1 / 4 * f 0 - 1 / 12 * (f 1 + f 2 + f 3)) + (1 / 4 * f 1 - 1 / 12 * (f 2 + f 3 + f 0)) +
    (1 / 4 * f 2 - 1 / 12 * (f 3 + f 0 + f 1)) + (1 / 4 * f 3 - 1 / 12 * (f 0 + f 1 + f 2)) = 0
  ring

/-- **The leading part has mean zero over the four cyclic permutations, at every point.** -/
theorem sum_leadReg_turn (μ Λ M : ℝ) (a : Fin 3 → Fin 4 → ℝ) :
    ∑ n, leadReg μ Λ M (turn n a) = 0 := by
  have hk (n j : Fin 4) : photon (fun j => castE (turn n a j)) j =
      fun κ => photon (fun j => castE (a j)) j (κ + n) := by
    fin_cases j <;> rfl
  have h (n : Fin 4) : leadReg μ Λ M (turn n a) =
      (∏ j, photonReg μ Λ (sqC (photon (fun j => castE (a j)) j))) * ∑ ν : Fin 4 → Fin 4,
        (1 / 4 * lineLead a ν (0 + n) - 1 / 12 * ∑ l : Fin 3, lineLead a ν (l.succ + n)) *
          box (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (a j)) ν := by
    simp only [leadReg, hk, sqC_turn]
    congr 1
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight fun _ : Fin 4 => n) _)
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [lineLead_turn]
    have e : (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (turn n a j)) = fun j κ =>
        (((M⁻¹ : ℝ) : ℂ) • photon fun j => castE (a j)) j (κ + n) := by
      funext j κ
      simp only [Pi.smul_apply, hk]
    rw [e, box_turn]
    rfl
  rw [Finset.sum_congr rfl fun n _ => h n, ← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν _ => ?_)
  rw [← Finset.sum_mul, sum_weights, zero_mul]

end QED.FourLoop.InnerLight

end
