/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTwoFactors
import QED.FourLoop.SetFour.InnerSlit

/-!
# Group IV(d): three orders of the loop instead of six

The reflection of the loop, together with the sign change of the loop momentum, takes an order of
the photons to the opposite order. The light-by-light tensor is therefore twice the sum over the
three orders `0123`, `0132`, `0213`, with any choice of the loop momentum in each of them.

* `revE`: the reversal of a product of gamma matrices, with a sign for each of them;
* `ordT`, `momT`, `threeR`: the three orders, the momenta of their lines and the sum with the
  factor `2`. The momentum of the photon `0` runs through few lines, and also that of the photon
  `3`; the photon `2` takes over all changes;
* `three_integral`: the integral of the difference of two loop masses;
* `twice_three`: the two derivatives in the photon momenta and their bounds.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.InnerLight

/-! ### The reversal -/

/-- The matrix of the reversal. -/
def revMat : Spin := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

theorem revMat_sq : revMat * revMat = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [revMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- The reversal of a product of gamma matrices, with a sign for each of them. -/
noncomputable def revE (A : Spin) : Spin := -(revMat * Aᵀ * revMat)

theorem revE_mul (A B : Spin) : revE (A * B) = revE B * revE A := by
  have h := revMat_sq
  unfold revE
  rw [Matrix.transpose_mul]
  generalize revMat = C at h ⊢
  have e : -(C * Bᵀ * C) * -(C * Aᵀ * C) = C * Bᵀ * (C * C) * Aᵀ * C := by
    simp only [neg_mul_neg, mul_assoc]
  rw [e, h]
  simp only [mul_neg, mul_one, neg_mul, mul_assoc]

theorem trace_revE (A : Spin) : trace (revE A) = trace A := by
  rw [revE, trace_neg, trace_mul_comm, ← mul_assoc, revMat_sq, neg_mul, one_mul, trace_neg,
    neg_neg, trace_transpose]

theorem revE_gammaE (μ : Fin 4) : revE (gammaE μ) = -gammaE μ := by
  ext i j
  simp only [revE, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [revMat, gammaE, QED.Dirac.gamma]

theorem revE_numE (M : ℝ) (p : Fin 4 → ℂ) : revE (numE M p) = numE M (-p) := by
  have h1 : revE 1 = 1 := by rw [revE, transpose_one, mul_one, revMat_sq, neg_neg]
  have hs : revE (slashE p) = -slashE p := by
    have h (μ : Fin 4) := revE_gammaE μ
    unfold revE at h ⊢
    simp only [slashE, transpose_sum, transpose_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← neg_inj, ← smul_neg, h, smul_neg]
  have h : revE (numE M p) = (M : ℂ) • revE 1 - revE (slashE p) := by
    simp only [revE, numE, transpose_sub, transpose_smul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc]
    module
  rw [h, h1, hs, numE]
  simp only [slashE, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem revE_lineR (M : ℝ) (q w : Fin 4 → ℝ) : revE (lineR M q w) = lineR M (-q) (-w) := by
  have hs (a : ℂ) (A : Spin) : revE (a • A) = a • revE A := by
    simp only [revE, transpose_smul, mul_smul_comm, smul_mul_assoc, smul_neg]
  have e : castE (-q) + castE (-w) = -(castE q + castE w) := by
    funext μ
    simp [castE]
    ring
  have e2 (v : Fin 4 → ℂ) : sqC (-v) = sqC v := by simp [sqC]
  rw [lineR, lineR, hs, revE_numE, lineDen, lineDen, e, e2]

/-- **The reflected word.** -/
theorem ringWord_rev {H : Fin 4 → Spin} (hH : ∀ j, revE (H j) = -H j) (M : ℝ)
    (u : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) : ringWord H (fun j => lineR M q (u j)) =
      ringWord ![H 0, H 3, H 2, H 1] fun j => lineR M (-q) (-u (Fin.rev j)) := by
  rw [ringWord, ← trace_revE]
  simp only [revE_mul, hH, revE_lineR, ← mul_assoc]
  rw [trace_mul_comm]
  simp only [ringWord, ← mul_assoc, neg_mul, mul_neg, neg_neg]
  rfl

/-! ### The difference of two masses for one order -/

/-- The difference of two loop masses. -/
noncomputable def gapWord (H : Fin 4 → Spin) (u : Fin 4 → Fin 4 → ℝ) (M N : ℝ) (q : Fin 4 → ℝ) :
    ℂ := ringWord H (fun j => lineR M q (u j)) - ringWord H fun j => lineR N q (u j)

theorem gapWord_integrable (H : Fin 4 → Spin) (u : Fin 4 → Fin 4 → ℝ) {M N : ℝ} (hM : 0 < M)
    (hN : 0 < N) : Integrable (gapWord H u M N) := by
  have h := (ring_real H u hM hN).1
  simp only [ringProp_real] at h
  exact h

/-- A common shift of the four lines. -/
theorem gapWord_shift (H : Fin 4 → Spin) {u u' : Fin 4 → Fin 4 → ℝ} (M N : ℝ) (v : Fin 4 → ℝ)
    (h : ∀ j, u' j = u j + v) : ∫ q, gapWord H u' M N q = ∫ q, gapWord H u M N q := by
  have e (q : Fin 4 → ℝ) : gapWord H u' M N q = gapWord H u M N (q + v) := by
    simp only [gapWord, h, lineR_shift]
  simp only [e]
  exact integral_add_right_eq_self (gapWord H u M N) v

/-- The opposite order of the loop. -/
theorem gapWord_rev {H : Fin 4 → Spin} (hH : ∀ j, revE (H j) = -H j) {u u' : Fin 4 → Fin 4 → ℝ}
    (M N : ℝ) (v : Fin 4 → ℝ) (h : ∀ j, u' j = -u (Fin.rev j) + v) :
    ∫ q, gapWord ![H 0, H 3, H 2, H 1] u' M N q = ∫ q, gapWord H u M N q := by
  rw [gapWord_shift _ M N v h]
  have e (q : Fin 4 → ℝ) : gapWord H u M N q =
      gapWord ![H 0, H 3, H 2, H 1] (fun j => -u (Fin.rev j)) M N (-q) := by
    simp only [gapWord, ringWord_rev hH]
  simp only [e]
  exact (integral_neg_eq_self _ volume).symm

/-! ### The three orders -/

/-- The orders `0123`, `0132`, `0213` of the photons. -/
def ordT : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]]

/-- The momenta of the lines, without the momentum of the photon `2`. -/
def momT {A : Type*} [AddCommGroup A] (F : Fin 3) (κ : Fin 4 → A) : Fin 4 → A :=
  ![![κ 0, κ 0 + κ 1, -κ 3, 0], ![0, κ 1, κ 1 + κ 3, -κ 0], ![κ 0, -κ 1 - κ 3, -κ 3, 0]] F

/-- **The three orders of the loop**, with the factor `2` for the opposite orders. -/
noncomputable def threeR (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (M : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ∑ F : Fin 3, 2 * ringWord (fun j => V (ordT F j)) fun j => lineR M q (momT F κ j)

private theorem orders_gap (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (M N : ℝ) (q : Fin 4 → ℝ) :
    ordersR V κ M q - ordersR V κ N q = ∑ σ : Equiv.Perm (Fin 3),
      gapWord (fun j => V (order σ j)) (momR (order σ) κ) M N q := by
  have e (σ : Equiv.Perm (Fin 3)) : (ringMom (order σ) fun i => castE (κ i)) = fun j =>
      castE (momR (order σ) κ j) := by
    funext j
    rw [castE_momR]
  simp only [ordersR, e, ringProp_real, gapWord, Finset.sum_sub_distrib]

/-- **The integral of the difference of two loop masses**, with the three orders. -/
theorem three_integral {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) {M N : ℝ}
    (hM : 0 < M) (hN : 0 < N) :
    Integrable (fun q => threeR (fun j => gammaE (ν j)) κ M q -
        threeR (fun j => gammaE (ν j)) κ N q) ∧
      ∫ q, (threeR (fun j => gammaE (ν j)) κ M q - threeR (fun j => gammaE (ν j)) κ N q) =
        (Real.pi : ℂ) ^ 2 * (boxMass ν M κ - boxMass ν N κ) := by
  set V : Fin 4 → Spin := fun j => gammaE (ν j) with hV
  have i (H : Fin 4 → Spin) (u : Fin 4 → Fin 4 → ℝ) := gapWord_integrable H u hM hN
  have e (q : Fin 4 → ℝ) : threeR V κ M q - threeR V κ N q =
      ∑ F : Fin 3, 2 * gapWord (fun j => V (ordT F j)) (momT F κ) M N q := by
    simp only [threeR, gapWord, mul_sub, Finset.sum_sub_distrib]
  have iF (F : Fin 3) := (i (fun j => V (ordT F j)) (momT F κ)).const_mul 2
  refine ⟨(integrable_finsetSum _ fun F _ => iF F).congr (.of_forall fun q => (e q).symm), ?_⟩
  have key : ∫ q, (threeR V κ M q - threeR V κ N q) =
      ∫ q, (ordersR V κ M q - ordersR V κ N q) := by
    simp only [e, orders_gap]
    rw [integral_finsetSum _ fun F _ => iF F, integral_finsetSum _ fun σ _ => i _ _,
      sum_orders fun o => ∫ q, gapWord (fun j => V (o j)) (momR o κ) M N q]
    simp only [integral_const_mul]
    have hr (F : Fin 3) (j : Fin 4) : revE (V (ordT F j)) = -V (ordT F j) := revE_gammaE _
    have h2 : κ 2 = -κ 0 - κ 1 - κ 3 := by
      rw [Fin.sum_univ_four] at h
      rw [← sub_eq_zero, ← h]
      abel
    have g0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
    have g1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
    have g2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
    have g3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
    have vec (o : Fin 4 → Fin 4) : (fun j => V (o j)) = ![V (o 0), V (o 1), V (o 2), V (o 3)] := by
      funext j
      fin_cases j <;> rfl
    have a (F : Fin 3) (v : Fin 4 → ℝ) (hv : ∀ j, momR (ordT F) κ j = momT F κ j + v) :
        ∫ q, gapWord (fun j => V (ordT F j)) (momR (ordT F) κ) M N q =
          ∫ q, gapWord (fun j => V (ordT F j)) (momT F κ) M N q := gapWord_shift _ M N v hv
    have b (F : Fin 3) (o : Fin 4 → Fin 4) (v : Fin 4 → ℝ)
        (ho : o = ![ordT F 0, ordT F 3, ordT F 2, ordT F 1])
        (hv : ∀ j, momR o κ j = -momT F κ (Fin.rev j) + v) :
        ∫ q, gapWord (fun j => V (o j)) (momR o κ) M N q =
          ∫ q, gapWord (fun j => V (ordT F j)) (momT F κ) M N q := by
      rw [← gapWord_rev (hr F) M N v hv, vec o, ho]
      rfl
    have r0 : Fin.rev (0 : Fin 4) = 3 := rfl
    have r1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have r2 : Fin.rev (2 : Fin 4) = 1 := rfl
    have r3 : Fin.rev (3 : Fin 4) = 0 := rfl
    have a0 := a 0 0 (by
      intro j; fin_cases j <;> simp [momR, momT, ordT, g0, g1, g2, g3, h2]; abel)
    have a1 := a 1 (κ 0) (by
      intro j; fin_cases j <;> simp [momR, momT, ordT, g0, g1, g2, g3, h2]; abel)
    have a2 := a 2 0 (by
      intro j; fin_cases j <;> simp [momR, momT, ordT, g0, g1, g2, g3, h2]; abel)
    have b0 := b 0 ![0, 3, 2, 1] (κ 0) (by decide) (by
      intro j; fin_cases j <;> simp [momR, momT, g0, g1, g2, g3, r0, r1, r2, r3, h2] <;> abel)
    have b1 := b 1 ![0, 2, 3, 1] 0 (by decide) (by
      intro j; fin_cases j <;> simp [momR, momT, g0, g1, g2, g3, r0, r1, r2, r3, h2] <;> abel)
    have b2 := b 2 ![0, 3, 1, 2] (κ 0) (by decide) (by
      intro j; fin_cases j <;> simp [momR, momT, g0, g1, g2, g3, r0, r1, r2, r3, h2] <;> abel)
    rw [Fin.sum_univ_three, b0, b1, b2, ← a0, ← a1, ← a2]
    simp only [ordT, Matrix.cons_val]
    ring
  rw [key]
  exact (box_integral h ν hM hN).2

/-! ### Two derivatives -/

theorem momT_line (F : Fin 3) (κ v v' : Fin 4 → Fin 4 → ℝ) (s t : ℝ) (j : Fin 4) :
    momT F (κ + s • v + t • v') j = momT F κ j + s • momT F v j + t • momT F v' j := by
  fin_cases F <;> fin_cases j <;> simp [momT] <;> module

/-- **The three orders** as a function of two variables in the photon momenta. -/
theorem twice_three {m : ℝ} (hm : 0 < m) (V : Fin 4 → Spin) (κ v v' : Fin 4 → Fin 4 → ℝ) :
    Twice (far (m := m)) 4 fun s t p => threeR V (κ + s • v + t • v') p.1.2 p.1.1 := by
  have h0 (p : Far m) := (far_pos hm p).le
  unfold threeR
  refine Twice.sum _ fun F _ => ?_
  simp only [momT_line]
  have c (j : Fin 4) : Twice (far (m := m)) 0 fun _ _ _ => V (ordT F j) := .const h0 _
  have l (j : Fin 4) := twice_line hm (momT F κ j) (momT F v j) (momT F v' j)
  have h := ((((((((c 0).mul h0 (l 0)).mul h0 (c 1)).mul h0 (l 1)).mul h0 (c 2)).mul h0
    (l 2)).mul h0 (c 3)).mul h0 (l 3)).map ((2 : ℝ) • traceL)
  have e (A : Spin) : ((2 : ℝ) • traceL) A = 2 * trace A := by
    change (2 : ℝ) • trace A = 2 * trace A
    rw [← Complex.coe_smul, smul_eq_mul, ofReal_ofNat]
  have e' : (fun (s t : ℝ) (p : Far m) => 2 * ringWord (fun j => V (ordT F j)) fun j =>
      lineR p.1.2 p.1.1 (momT F κ j + s • momT F v j + t • momT F v' j)) = _ :=
    funext fun s => funext fun t => funext fun p => (e _).symm
  rw [e']
  exact h

theorem continuous_threeR (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) {M : ℝ} (hM : 0 < M) :
    Continuous (threeR V κ M) := by
  have h (w : Fin 4 → ℝ) : Continuous fun q => lineR M q w :=
    (continuous_lineR hM).comp (f := fun q => (q, w)) (by fun_prop)
  unfold threeR ringWord
  refine continuous_finsetSum _ fun F _ => continuous_const.mul ?_
  have h0 := h (momT F κ 0)
  have h1 := h (momT F κ 1)
  have h2 := h (momT F κ 2)
  have h3 := h (momT F κ 3)
  fun_prop

end QED.FourLoop.InnerLight

end
