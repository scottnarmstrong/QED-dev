/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELinkMajorant
public import QED.ChainProof.SetELinkNumerator
public import QED.TwoLoop.ParametricBridge
import QED.ChainProof.SetELinkShift

/-!
# Energy-first integrability of the open-line rational integrands

The real and rotated energy numerators are compared with products in the line
momenta. The photon rows and the retained fermion rows provide the two spanning
conditions used by the positive product estimates.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetELink

private theorem setE_row_coord_bound {L d : ℕ} (a : Fin L → ℝ)
    (x : Fin L → Fin d → ℝ) (j : Fin d) :
    ‖setE_row a x j‖ ≤ (∑ s, |a s|) * ‖x‖ := by
  unfold setE_row
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => by
    rw [norm_mul, Real.norm_eq_abs (a s)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (x s) j).trans (norm_le_pi_norm x s))
      (abs_nonneg _)

private theorem setE_weighted_row_bound {L : ℕ} {F : Type*} [Fintype F] (a : F → Fin L → ℝ)
    (f : F) : ∑ s, |a f s| ≤ ∑ j, ∑ s, |a j s| :=
  Finset.single_le_sum (f := fun j => ∑ s, |a j s|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)

private theorem setE_ae_positive_weights {m : ℕ} :
    ∀ᵐ x ∂(volume.restrict (simplexSet m)), ∀ i, 0 < simplexPoint x i := by
  rw [ae_restrict_iff' (QED.Integration.Feynman.measurableSet_simplexSet m)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Filter.Eventually.of_forall fun x hx i => by
      have h := (simplexPoint_mem_stdSimplex hx).2
      have hi : simplexPoint x i = 1 := by simpa [Fin.eq_zero i] using h
      rw [hi]
      exact one_pos
  · filter_upwards [QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hm] with x hx hS i
    exact lt_of_le_of_ne ((simplexPoint_mem_stdSimplex hS).1 i) (hx i).symm

variable {L : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

/-- Joint-energy-first integrability for a product of the open-line factors. -/
theorem jointEnergyFirstIntegrable_setE_rational (S : Finset F)
    (a : F → Fin L → ℝ) (b : Fin L → Fin L → ℝ) (hL : 0 < L)
    (ha : ∀ y : Fin L → ℝ, (∀ f ∈ S, ∑ s, a f s * y s = 0) → y = 0)
    (hb : ∀ y : Fin L → ℝ, (∀ i, ∑ s, b i s * y s = 0) → y = 0)
    (pF : F → Fin 4 → ℝ) (pG : Fin L → Fin 4 → ℝ)
    (MF : F → ℝ) (MG : Fin L → Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (c : ℂ) (u v : F → ℂ) (w z : F → Fin 4 → ℂ) (hz : ∀ f ∈ S, z f = 0) :
    QED.TwoLoop.jointEnergyFirstIntegrable L fun ℓ =>
      let kF := fun f => setE_row (a f) ℓ + pF f
      let kG := fun i => setE_row (b i) ℓ + pG i
      (c * ∏ f, (u f + ∑ j, w f j * (kF f j : ℂ)) *
        (v f + ∑ j, z f j * (kF f j : ℂ))) *
        ((∏ f, (QED.TwoLoop.Bridge.propDenom (MF f) ε (kF f))⁻¹) *
          ∏ i : Fin L, ∏ j : Fin 2, (QED.TwoLoop.Bridge.propDenom (MG i j) ε (kG i))⁻¹) := by
  classical
  let J := F ⊕ Fin L × Fin 2
  let m := Fintype.card J - 1
  have hcard : Fintype.card J = Fintype.card F + 2 * L := by simp [J, mul_comm]
  have hm : Fintype.card J = m + 1 := by omega
  let e : J ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let A := (Sum.elim a fun g : Fin L × Fin 2 => b g.1) ∘ e.symm
  let p := (Sum.elim pF fun g : Fin L × Fin 2 => pG g.1) ∘ e.symm
  let M := (Sum.elim MF fun g : Fin L × Fin 2 => MG g.1 g.2) ∘ e.symm
  let u' (f : F) := u f + ∑ j, w f j * (pF f j : ℂ)
  let v' (f : F) := v f + ∑ j, z f j * (pF f j : ℂ)
  let P := setE_lineNumerator a c u' v' w z
  have hspan (y : Fin L → ℝ) (hy : ∀ i, ∑ s, A i s * y s = 0) : y = 0 := by
    apply hb y
    intro g
    simpa [A] using hy (e (.inr (g, 0)))
  have hdeg : P.totalDegree + L < 2 * (m + 1) := by
    have := setE_lineNumerator_degree_le a c u' v' w z
    dsimp only [P]
    omega
  have hprod {d : ℕ} (x : Fin L → Fin d → ℝ) :
      (∏ i : Fin (m + 1), (1 + ∑ j, setE_row (A i) x j ^ 2)⁻¹) =
        (∏ f : F, (1 + ∑ j, setE_row (a f) x j ^ 2)⁻¹) *
          ∏ i : Fin L, ((1 + ∑ j, setE_row (b i) x j ^ 2) ^ (2 : ℕ))⁻¹ := by
    rw [← e.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [A, sq]
  let n {d : ℕ} (x : Fin L → Fin d → ℝ) :=
    ∏ f, (1 + ‖setE_row (a f) x‖) ^ (if f ∈ S then 1 else 2 : ℕ)
  have hcN {d : ℕ} : Continuous (n (d := d)) := by
    unfold n
    apply continuous_finsetProd
    intro f _
    have hc : Continuous (setE_row (d := d) (a f)) := by
      refine continuous_pi fun j => ?_
      unfold setE_row
      fun_prop
    exact (continuous_const.add hc.norm).pow _
  have hn {d : ℕ} (x : Fin L → Fin d → ℝ) : 0 ≤ n x := by unfold n; positivity
  have hNprod {d : ℕ} (hd : d ≤ 4) :
      Integrable (fun x : Fin L → Fin d → ℝ =>
        n x * ∏ i, (1 + ∑ j, setE_row (A i) x j ^ 2)⁻¹) := by
    simp_rw [hprod, n, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact integrable_setE_lineProduct S a b hL hd ha hb
  let R := ∑ f, ∑ s, |a f s|
  have hR : 0 ≤ R := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  let one (t : Fin L → ℝ) : Fin L → Fin 1 → ℝ := fun s _ => t s
  have hOne {t : Fin L → ℝ} (f : F) :
      ‖setE_row (a f) (one t)‖ = ‖∑ s, a f s * t s‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      rfl
    · exact norm_le_pi_norm (setE_row (a f) (one t)) 0
  have hrowV (f : F) (x : Fin L → Fin 3 → ℝ) (j : Fin 3) :
      ‖setE_row (a f) x j‖ ≤ R * ‖x‖ :=
    (setE_row_coord_bound (a f) x j).trans
      (mul_le_mul_of_nonneg_right (setE_weighted_row_bound a f) (norm_nonneg _))
  have hReal (y : Fin L → Fin 3 → ℝ) :
      ∃ B ≥ 0, ∀ t : Fin L → ℝ, ‖loopParamEval P (loopMomenta t y)‖ ≤ B * n (one t) := by
    obtain ⟨B, hB, h⟩ := exists_setE_lineNumerator_bound (d := 1) S a c u' v' w z hz
      (mul_nonneg hR (norm_nonneg y))
    refine ⟨B, hB, fun t => h _ (one t) (fun f j => ?_)⟩
    induction j using Fin.cases with
    | zero =>
      simp only [loopMomenta, Fin.cons_zero, ← ofReal_mul, ← ofReal_sum, norm_real, hOne]
      exact le_add_of_nonneg_left (mul_nonneg hR (norm_nonneg _))
    | succ j =>
      simp only [loopMomenta, Fin.cons_succ, ← ofReal_mul, ← ofReal_sum, norm_real]
      exact (hrowV f y j).trans (le_add_of_nonneg_right (norm_nonneg _))
  choose B₁ hB₁ hN₁ using hReal
  obtain ⟨C, hC⟩ := exists_norm_le_paramShift_setE A (fun i => p i 0) hspan
  let K := max 0 C
  have hK : 0 ≤ K := le_max_left _ _
  obtain ⟨B₄, hB₄, hN₄⟩ := exists_setE_lineNumerator_bound (d := 4) S a c u' v' w z hz
    (mul_nonneg hR hK)
  have hRot : ∀ᵐ x ∂(volume.restrict (simplexSet m)),
      ‖energyShift A p (simplexPoint x)‖ ≤ K := by
    filter_upwards [setE_ae_positive_weights (m := m)] with x hx
    exact (hC (simplexPoint x) hx).trans (le_max_right _ _)
  -- The weights are positive almost everywhere, which is all the parameter comparison uses.
  have hBound (x : Fin m → ℝ) (hx : ‖energyShift A p (simplexPoint x)‖ ≤ K)
      (y : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ) :
      ‖eval (fun j => Fin.cases
        (I * (t j.1 : ℂ) - (energyShift A p (simplexPoint x) j.1 : ℂ))
        (fun j' => (y j.1 j' : ℂ)) j.2) P‖ ≤ B₄ * n (loopMomenta t y) := by
    apply hN₄
    intro f j
    let τ := energyShift A p (simplexPoint x)
    induction j using Fin.cases with
    | zero =>
      have heq : (∑ s, (a f s : ℂ) * (I * (t s : ℂ) - (τ s : ℂ))) =
          I * ((∑ s, a f s * t s : ℝ) : ℂ) - ((∑ s, a f s * τ s : ℝ) : ℂ) := by
        push_cast
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
      change ‖∑ s, (a f s : ℂ) * (I * (t s : ℂ) - (τ s : ℂ))‖ ≤ _
      rw [heq]
      have hτ : ‖∑ s, a f s * τ s‖ ≤ R * K := by
        calc
          _ ≤ (∑ s, |a f s|) * K := by
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun s _ => by
              rw [norm_mul, Real.norm_eq_abs (a f s)]
              exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm τ s).trans hx) (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (setE_weighted_row_bound a f) hK
      have ht : ‖∑ s, a f s * t s‖ ≤ ‖setE_row (a f) (loopMomenta t y)‖ := by
        simpa [setE_row, loopMomenta] using norm_le_pi_norm (setE_row (a f) (loopMomenta t y))
          (0 : Fin 4)
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_I, one_mul, norm_real]
      linarith
    | succ j =>
      simp only [Fin.cases_succ, ← ofReal_mul, ← ofReal_sum, norm_real]
      have hj := norm_le_pi_norm (setE_row (a f) (loopMomenta t y)) j.succ
      simp only [setE_row, loopMomenta, Fin.cons_succ] at hj
      exact hj.trans (le_add_of_nonneg_left (mul_nonneg hR hK))
  have hi₁ (y : Fin L → Fin 3 → ℝ) :
      Integrable (fun t => (B₁ y * n (one t)) * ∏ i, (1 + (∑ s, A i s * t s) ^ 2)⁻¹) := by
    let eq := MeasurableEquiv.piCongrRight
      (fun _ : Fin L => (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
    have he : MeasurePreserving eq := volume_preserving_pi (ι := Fin L) fun _ =>
      (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique _ _)
    have hh := (he.integrable_comp_emb eq.measurableEmbedding).mpr
      ((hNprod (d := 1) (by decide)).const_mul (B₁ y))
    have heq (t : Fin L → ℝ) : eq t = one t := by
      funext s j
      change uniqueElim (α := fun _ : Fin 1 => ℝ) (t s) j = t s
      exact uniqueElim_const _ _
    simpa only [Function.comp_def, heq, Fin.sum_univ_one, one, setE_row, mul_assoc] using hh
  have hone : Continuous one := continuous_pi fun s => continuous_pi fun _ => continuous_apply s
  have H := jointEnergyFirstIntegrable_of_setE_positiveProducts A p M P hε hdeg hspan
    (fun y t => B₁ y * n (one t)) (fun ℓ => B₄ * n ℓ)
    (fun y => (hcN.comp hone).const_mul _) (hcN.const_mul _)
    (fun ℓ => mul_nonneg hB₄ (hn ℓ)) (fun t y => hN₁ y t)
    (hRot.mono hBound) hi₁
    (by simpa only [setE_row, mul_assoc] using (hNprod (d := 4) le_rfl).const_mul B₄)
  convert H using 1
  funext ℓ
  rw [loopParamEval, setE_lineNumerator_eval, ← e.prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [lineDenom, A, p, M, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr, QED.TwoLoop.Bridge.propDenom, Pi.add_apply]
  congr 2
  · apply Finset.prod_congr rfl
    intro f _
    simp only [u', v', setE_row, ofReal_add, mul_add, ← ofReal_mul, ← ofReal_sum,
      Finset.sum_add_distrib]
    ring
  · apply Finset.prod_congr rfl
    intro f _
    have hk : QED.Integration.LoopParam.lineMomentum A p (e (.inl f)) ℓ =
        setE_row (a f) ℓ + pF f := by
      funext j
      simp [QED.Integration.LoopParam.lineMomentum, A, p, setE_row]
    rw [hk]
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    have hk : QED.Integration.LoopParam.lineMomentum A p (e (.inr (i, j))) ℓ =
        setE_row (b i) ℓ + pG i := by
      funext j
      simp [QED.Integration.LoopParam.lineMomentum, A, p, setE_row]
    rw [hk]

end QED.ChainProof.SetELink

end
