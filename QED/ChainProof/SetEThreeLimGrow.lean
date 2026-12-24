/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamFactorized
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDWardParamGrowth
import QED.ChainProof.SetDWardParamPositiveProducts

/-!
# Three-loop majorants for numerators which are not products over lines

`Grows a p d P`: the polynomial `P` in the loop momenta has degree at most `∑ i, d i`, and is
bounded by a constant times `∏ i, R i ^ d i` if `R i ≥ 1` bounds the momentum of the line `i`. The
predicate passes to sums and products, hence to the entries of the trace of a diagram. The shift of
the Feynman parametrization is bounded on the simplex, so `Grows` gives the majorant `hDom`
(`integrable_majorant_of_grows`) and the energy majorant (`exists_energy_of_grows`) of
`SetDWard.sd_paramWord_limit_and_integrable`.
-/

@[expose] public section

open Complex MeasureTheory MvPolynomial
open QED.ChainProof.SetALinkV QED.ChainProof.SetDWard
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint_mem_stdSimplex)
open QED.TwoLoop.JointIntegralInvariance

namespace QED.ChainProof.SetEThree

/-- `P` has at most the power `d i` of the momentum of the line `i`. -/
def Grows {L n : ℕ} (a : Fin n → Fin L → ℝ) (p : Fin n → Fin 4 → ℝ) (d : Fin n → ℕ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : Prop :=
  P.totalDegree ≤ ∑ i, d i ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Fin L × Fin 4 → ℂ) (R : Fin n → ℝ),
    (∀ i, 1 ≤ R i) → (∀ i μ, ‖sdComplexLine a p z i μ‖ ≤ R i) →
      ‖eval z P‖ ≤ K * ∏ i, R i ^ d i

namespace Grows

variable {L n : ℕ} {a : Fin n → Fin L → ℝ} {p : Fin n → Fin 4 → ℝ} {d d' : Fin n → ℕ}
  {P Q : MvPolynomial (Fin L × Fin 4) ℂ}

theorem const (c : ℂ) : Grows a p 0 (C c) :=
  ⟨by simp, ‖c‖, norm_nonneg _, fun z R _ _ => by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (Fin L × Fin 4) ℂ}
    (h : ∀ i, Grows a p d (P i)) : Grows a p d (∑ i ∈ s, P i) := by
  choose h1 K hK h2 using h
  refine ⟨totalDegree_finsetSum_le fun i _ => h1 i, ∑ i ∈ s, K i,
    Finset.sum_nonneg fun i _ => hK i, fun z R hR hz => ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h2 i z R hR hz)

theorem mul (hP : Grows a p d P) (hQ : Grows a p d' Q) : Grows a p (d + d') (P * Q) := by
  obtain ⟨h1, K, hK, h2⟩ := hP
  obtain ⟨h1', K', hK', h2'⟩ := hQ
  refine ⟨(totalDegree_mul _ _).trans ?_, K * K', mul_nonneg hK hK', fun z R hR hz => ?_⟩
  · simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_le_add h1 h1'
  · have h := mul_le_mul (h2 z R hR hz) (h2' z R hR hz) (norm_nonneg _)
      (mul_nonneg hK (Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hR i)) _))
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, norm_mul]
    linarith

/-- A polynomial of degree one in the momentum of the line `i`. -/
theorem line (i : Fin n) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ 1) :
    Grows a p (Pi.single i 1) (sdProductPoly a p (fun l => if l = i then q else 1) 1) := by
  have hd : ∀ l, (if l = i then q else 1).totalDegree ≤ (Pi.single i 1 : Fin n → ℕ) l := fun l => by
    rcases eq_or_ne l i with rfl | h
    · simpa using hq
    · simp [h]
  exact ⟨sd_productPoly_degree_le a p _ 1 _ hd, _, by positivity, fun z R hR hz =>
    sd_productPoly_eval_bound a p _ 1 z _ hd 1 le_rfl R hR (by simpa only [one_mul] using hz)⟩

theorem matrix_mul {A B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin L × Fin 4) ℂ)}
    (hA : ∀ r s, Grows a p d (A r s)) (hB : ∀ r s, Grows a p d' (B r s)) (r s : Fin 4) :
    Grows a p (d + d') ((A * B) r s) :=
  sum _ fun k => (hA r k).mul (hB k s)

end Grows

section Majorant

variable {n m : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ) (b : Fin m → Fin 3 → ℤ)
  (cls : Fin (n + 1) → Fin m) (hr : ∀ i, a i = b (cls i)) {p : Fin (n + 1) → Fin 4 → ℝ}
  {P : MvPolynomial (Fin 3 × Fin 4) ℂ} {d : Fin (n + 1) → ℕ}
  (hP : Grows (fun i s => (a i s : ℝ)) p d P) (hd : ∀ i, d i ≤ 2)
  (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
include hr hP hd hCrit

/-- **The majorant `hDom` of the shifted numerator is integrable**, by power counting. -/
theorem integrable_majorant_of_grows
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam (fun i s => (a i s : ℝ)) p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  have hI : Integrable (majF (E := Fin 4 → ℝ) a fun i => 2 * 1 - d i) := by
    rw [funext (majF_merge a _ b cls fun i => .inl (hr i))]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_pi, abs_pow, show |(T.det : ℝ)| = 1 by exact_mod_cast hT, one_pow]
  obtain ⟨-, K, hK, hB⟩ := hP
  obtain ⟨C, hC, hG⟩ := sd_exists_eucl_line_growth a p
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hl : ∀ i, Continuous fun ℓ : Fin 3 → Fin 4 → ℝ => linF (a i) ℓ := fun i =>
    continuous_linF (a i)
  refine sd_integrable_euclMajorant_of_positive_product _ p P hc
    (fun ℓ => K * ∏ i, (C * nu (linF (a i) ℓ)) ^ d i)
    (continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_const.mul
      (continuous_const.add (hl i).norm)).pow _)).measurable
    (fun ℓ => mul_nonneg hK (Finset.prod_nonneg fun i _ =>
      pow_nonneg (mul_nonneg hC0 (nu_pos _).le) _))
    (fun x hx hU ℓ => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _))
      (hG x (simplexPoint_mem_stdSimplex hx).1 hU ℓ)) hspan ?_
  have h := sd_integrable_positive_lines a d (fun _ => 1)
    (fun i (ℓ : Fin 3 → Fin 4 → ℝ) => c + ∑ μ, linF (a i) ℓ μ ^ 2) (fun i => (continuous_const.add
      (continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (hl i)).pow _)).measurable)
    (fun i ℓ => add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun _ => 2 * (1 + c⁻¹)) (fun i ℓ => sd_radial_square_le_euclidean _ hc) hd hI
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun ℓ => ?_)
  simp only [pow_one, linF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, mul_assoc]

/-- The energy majorant at fixed spatial momenta. -/
theorem exists_energy_of_grows (v : Fin 3 → Fin 3 → ℝ) :
    ∃ N : (Fin 3 → ℝ) → ℝ, Measurable N ∧ (∀ t, ‖loopParamEval P (loopMomenta t v)‖ ≤ N t) ∧
      Integrable fun t => N t * ∏ i, (1 + (∑ s, (a i s : ℝ) * t s + p i 0) ^ 2)⁻¹ := by
  have hI : Integrable (majF (E := ℝ) a fun i => 2 * 1 - d i) := by
    rw [funext (majF_merge a _ b cls fun i => .inl (hr i))]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit (fun T hT => ?_) (by norm_num)
    rw [det_matrixAct_real]
    exact_mod_cast hT
  obtain ⟨-, K, hK, hB⟩ := hP
  obtain ⟨C, hC, hG⟩ := sd_exists_energy_line_growth a p v
  have hl : ∀ i, Continuous fun t : Fin 3 → ℝ => linF (a i) t := fun i => continuous_linF (a i)
  refine ⟨fun t => K * ∏ i, (C * nu (linF (a i) t)) ^ d i, (continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_const.mul
      (continuous_const.add (hl i).norm)).pow _)).measurable,
    fun t => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _)) (hG t), ?_⟩
  have h := sd_integrable_positive_lines a d (fun _ => 1)
    (fun i t => 1 + (linF (a i) t + p i 0) ^ 2)
    (fun i => (continuous_const.add (((hl i).add continuous_const).pow _)).measurable)
    (fun i t => by positivity) (fun i => 2 * (1 + |p i 0|) ^ 2)
    (fun i t => sd_radial_square_le_shifted _ _) hd hI
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun t => ?_)
  simp only [pow_one, linF, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, mul_assoc]

end Majorant

end QED.ChainProof.SetEThree

end
