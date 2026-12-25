/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidContour
public import QED.ChainProof.SetALinkIntVMaj
public import QED.TwoLoop.JointIntegralInvariance
import QED.ChainProof.SetDWardParamPower
import QED.ChainProof.SetDWardParamPolynomials
import QED.ChainProof.SetDWardParamPositiveProducts
import QED.ChainProof.SetDWardParamWordBounds
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Absolute convergence of the Euclidean model words

Every scalar word of the light-by-light value converges absolutely in Euclidean momentum space at
positive photon masses, and its parametric value is this Euclidean integral. The two massless
electron lines are handled with `partSoft`.
-/

public section

open MeasureTheory Set Matrix Complex MvPolynomial Filter
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest
open QED.TwoLoop.JointIntegralInvariance
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl

/-! ### Coordinates -/

/-- Three momenta as one loop vector. -/
@[expose] def triple (q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Fin 3 → Fin 4 → ℝ :=
  ![q.1, q.2.1, q.2.2]

theorem measurePreserving_triple : MeasurePreserving triple := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Fin 4 → ℝ) 0).symm
  have h2 := (MeasurePreserving.id (volume : Measure (Fin 4 → ℝ))).prod
    (volume_preserving_finTwoArrow (Fin 4 → ℝ)).symm
  convert h1.comp h2 using 1
  funext q s
  fin_cases s <;> rfl

theorem measurePreserving_matrixAct (T : Matrix (Fin 3) (Fin 3) ℤ) (hT : |T.det| = 1) :
    MeasurePreserving (matrixAct (Fin 4 → ℝ) T) := by
  have hd : |LinearMap.det (matrixAct (Fin 4 → ℝ) T)| = 1 := by
    have hc : |(T.det : ℝ)| = 1 := by exact_mod_cast hT
    rw [det_matrixAct_pi, abs_pow, hc, one_pow]
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by
    intro h; rw [h] at hd; simp at hd), abs_inv, hd]
  simp

/-- Unimodular integer coordinates on three momenta. -/
theorem measurePreserving_coords (T : Matrix (Fin 3) (Fin 3) ℤ) (hT : |T.det| = 1) :
    MeasurePreserving fun q => matrixAct (Fin 4 → ℝ) T (triple q) :=
  (measurePreserving_matrixAct T hT).comp measurePreserving_triple

/-! ### Two massless lines next to a slowly varying integrand -/

theorem lbl_integrable_two_soft (G : (Fin 3 → Fin 4 → ℝ) → ℝ) (C : ℝ) (hG : Measurable G)
    (h0 : ∀ ℓ, 0 ≤ G ℓ) (hC : ∀ ℓ h, (∀ s, ‖h s‖ ≤ 1) → G (ℓ + h) ≤ C * G ℓ)
    (hI : Integrable G) :
    Integrable fun ℓ => G ℓ * (1 + (sqE (ℓ 0))⁻¹) * (1 + (sqE (ℓ 0 + ℓ 1))⁻¹) := by
  let T₁ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  let T₂ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, -1, 0; 0, 0, 1]
  have h₁ := measurePreserving_coords T₁ (by decide)
  have h₂ := measurePreserving_coords T₂ (by decide)
  let A₁ := fun q => matrixAct (Fin 4 → ℝ) T₁ (triple q)
  let A₂ := fun q => matrixAct (Fin 4 → ℝ) T₂ (triple q)
  have e₁ (q) : A₁ q = ![q.1, q.2.1 - q.1, q.2.2] := by
    funext s
    fin_cases s <;> simp [A₁, T₁, triple, matrixAct_apply, Fin.sum_univ_three]
    abel
  have e₂ (q) : A₂ q = ![q.2.1, q.1 - q.2.1, q.2.2] := by
    funext s
    fin_cases s <;> simp [A₂, T₂, triple, matrixAct_apply, Fin.sum_univ_three]
    abel
  let G₁ (ℓ : Fin 3 → Fin 4 → ℝ) := G ℓ * (1 + (sqE (ℓ 0))⁻¹)
  have hm₁ : Measurable G₁ :=
    hG.mul (measurable_const.add (measurable_sqE.comp (measurable_pi_apply 0)).inv)
  have hG₁ : Integrable G₁ := by
    rw [← h₁.integrable_comp hm₁.aestronglyMeasurable]
    have h := partSoft (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (fun q => G (A₁ q)) C
      (hG.comp h₁.measurable) (fun q => h0 _) (fun k h z hh => by
        have he : A₁ (k + h, z) = A₁ (k, z) + ![h, -h, 0] := by
          rw [e₁, e₁]
          funext s
          fin_cases s <;> simp
          abel
        simp only [he]
        refine hC _ _ fun s => ?_
        fin_cases s <;> simp [hh]) (h₁.integrable_comp_of_integrable hI)
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, G₁]
    change _ = G (A₁ q) * (1 + (sqE (A₁ q 0))⁻¹)
    rw [e₁]
    rfl
  let G₂ (ℓ : Fin 3 → Fin 4 → ℝ) := G₁ ℓ * (1 + (sqE (ℓ 0 + ℓ 1))⁻¹)
  have hm₂ : Measurable G₂ := hm₁.mul (measurable_const.add
    (measurable_sqE.comp ((measurable_pi_apply 0).add (measurable_pi_apply 1))).inv)
  change Integrable G₂
  rw [← h₂.integrable_comp hm₂.aestronglyMeasurable]
  have hw (k : Fin 4 → ℝ) : 0 ≤ 1 + (sqE k)⁻¹ :=
    add_nonneg zero_le_one (inv_nonneg.mpr (sqE_nonneg k))
  have h := partSoft (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (fun q => G₁ (A₂ q)) C
    (hm₁.comp h₂.measurable) (fun q => mul_nonneg (h0 _) (hw _)) (fun k h z hh => by
      have he : A₂ (k + h, z) = A₂ (k, z) + ![0, h, 0] := by
        rw [e₂, e₂]
        funext s
        fin_cases s <;> simp
        abel
      have he0 : A₂ (k + h, z) 0 = A₂ (k, z) 0 := by rw [e₂, e₂]; rfl
      simp only [G₁, he0, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hw _)
      rw [he]
      refine hC _ _ fun s => ?_
      fin_cases s <;> simp [hh]) (h₂.integrable_comp_of_integrable hG₁)
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, G₂]
  change _ = G₁ (A₂ q) * (1 + (sqE (A₂ q 0 + A₂ q 1))⁻¹)
  have h3 : A₂ q 0 + A₂ q 1 = q.1 := by rw [e₂]; simp
  rw [h3]

/-! ### The radial majorant varies slowly -/

private theorem nu_add_le (x y : Fin 4 → ℝ) (B : ℝ) (hB : ‖y‖ ≤ B) :
    nu x ≤ (1 + B) * nu (x + y) := by
  have h1 : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa using norm_sub_le (x + y) y
  have h2 := norm_nonneg (x + y)
  have h3 := (norm_nonneg y).trans hB
  unfold nu
  nlinarith [mul_nonneg h3 h2]

private theorem majF_slow {m : ℕ} (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) :
    ∃ C : ℝ, ∀ (ℓ h : Fin 3 → Fin 4 → ℝ), (∀ s, ‖h s‖ ≤ 1) →
      majF a e (ℓ + h) ≤ C * majF a e ℓ := by
  let B (i : Fin m) : ℝ := ∑ s, |(a i s : ℝ)|
  have hB (i) : 0 ≤ B i := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨∏ i, (1 + B i) ^ e i, fun ℓ h hh => ?_⟩
  simp only [majF, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (pow_nonneg (nu_pos _).le _))
    fun i _ => ?_
  have h1 : linF (a i) (ℓ + h) = linF (a i) ℓ + linF (a i) h := by
    simp [linF, smul_add, Finset.sum_add_distrib]
  have h2 : ‖linF (a i) h‖ ≤ B i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh s)
  have h3 := pow_le_pow_left₀ (nu_pos _).le (nu_add_le (linF (a i) ℓ) _ _ h2) (e i)
  rw [← h1, mul_pow] at h3
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos (nu_pos _) _) (pow_pos (nu_pos _) _),
    one_mul]
  exact h3

/-! ### The general word -/

private theorem linF_apply_eq (r : Fin 3 → ℤ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ : Fin 4) :
    linF r ℓ μ = ∑ s, (r s : ℝ) * ℓ s μ := by
  simp [linF, Finset.sum_apply]

private theorem line_growth {n : ℕ} (a : Fin n → Fin 3 → ℤ) (p : Fin n → Fin 4 → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ℓ : Fin 3 → Fin 4 → ℝ) i μ,
      ‖sdComplexLine (fun i s => (a i s : ℝ)) p (wickArg ℓ) i μ‖ ≤ C * nu (linF (a i) ℓ) := by
  let C := 1 + ∑ j : Fin n × Fin 4, |p j.1 j.2|
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  refine ⟨C, hC, fun ℓ i μ => ?_⟩
  let W := ∑ s, ((a i s : ℝ) : ℂ) * wickArg ℓ (s, μ)
  have hW : ‖W‖ = ‖linF (a i) ℓ μ‖ := by
    rw [linF_apply_eq]
    by_cases h : μ = 0
    · subst μ
      simp only [W, wickArg, ↓reduceIte, mul_left_comm _ I, ← Finset.mul_sum, norm_mul,
        norm_I, one_mul, ← ofReal_mul, ← ofReal_sum, norm_real]
    · simp only [W, wickArg, h, ite_false, ← ofReal_mul, ← ofReal_sum, norm_real]
  have hb : |p i μ| ≤ C - 1 := by
    have h := Finset.single_le_sum (f := fun j : Fin n × Fin 4 => |p j.1 j.2|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (i, μ))
    dsimp only [C]
    linarith
  calc _ ≤ ‖W‖ + |p i μ| := by
        have h := norm_add_le W (p i μ : ℂ)
        rw [norm_real, Real.norm_eq_abs] at h
        exact h
    _ ≤ ‖linF (a i) ℓ‖ + (C - 1) := by rw [hW]; exact add_le_add (norm_le_pi_norm _ _) hb
    _ ≤ C * nu (linF (a i) ℓ) := by
      have h := mul_nonneg (show 0 ≤ C - 1 by linarith) (norm_nonneg (linF (a i) ℓ))
      simp only [nu]
      nlinarith only [h]

/-- The extra factor of a massless line. -/
@[expose] noncomputable def softWeight {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (e M : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  if e i ^ 2 = M i ^ 2 then 1 + (sqE fun μ => ∑ s, (a i s : ℝ) * ℓ s μ)⁻¹ else 1

private theorem line_decay {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ) (e M : Fin (n + 1) → ℝ)
    (hM : ∀ i, e i ^ 2 ≤ M i ^ 2) (i : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, ((lineE (fun i s => (a i s : ℝ)) e M i ℓ).re)⁻¹ ≤
      C * (nu (linF (a i) ℓ) ^ 2)⁻¹ * softWeight a e M i ℓ := by
  have hl (ℓ : Fin 3 → Fin 4 → ℝ) : (fun μ => ∑ s, (a i s : ℝ) * ℓ s μ) = linF (a i) ℓ :=
    funext fun μ => (linF_apply_eq _ _ _).symm
  simp only [lineE_re, softWeight, hl]
  rcases (hM i).lt_or_eq with h | h
  · have hd := sub_pos.mpr h
    refine ⟨2 * (1 + (M i ^ 2 - e i ^ 2)⁻¹), by positivity, fun ℓ => ?_⟩
    rw [ite_eq_right h.ne, mul_one, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sqE_nonneg _) hd) (pow_pos (nu_pos _) _),
      one_mul, add_comm (sqE _)]
    exact sd_radial_square_le_euclidean _ hd
  · refine ⟨2 * (1 + (1 : ℝ)⁻¹), by norm_num, fun ℓ => ?_⟩
    rw [ite_eq_left h, h, sub_self, add_zero]
    rcases (sqE_nonneg (linF (a i) ℓ)).eq_or_lt with hs | hs
    · rw [← hs, _root_.inv_zero, add_zero, mul_one]
      have := nu_pos (linF (a i) ℓ)
      positivity
    · have h1 : nu (linF (a i) ℓ) ^ 2 ≤ 2 * (1 + (1 : ℝ)⁻¹) * (1 + sqE (linF (a i) ℓ)) :=
        sd_radial_square_le_euclidean _ one_pos
      have h2 : 1 + (sqE (linF (a i) ℓ))⁻¹ = (1 + sqE (linF (a i) ℓ)) / sqE (linF (a i) ℓ) := by
        field_simp
        ring
      rw [h2, ← div_eq_mul_inv, div_mul_div_comm, ← one_div,
        div_le_div_iff₀ hs (mul_pos (pow_pos (nu_pos _) _) hs), one_mul]
      exact mul_le_mul_of_nonneg_right h1 hs.le

/-- Absolute convergence of a word from the power-counting certificate. -/
theorem lbl_integrable_word {n : ℕ} (o : Bool) (a : Fin (n + 1) → Fin 3 → ℤ)
    (cls : Fin (n + 1) → Fin 6) (hr : ∀ i, a i = sdWardRows o (cls i) ∨ a i = -sdWardRows o (cls i))
    (p : Fin (n + 1) → Fin 4 → ℝ) (e M : Fin (n + 1) → ℝ) (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ)
    (K : ℂ) (d : Fin (n + 1) → ℕ) (hd : ∀ i, (P i).totalDegree ≤ d i) (hd₂ : ∀ i, d i ≤ 2)
    (hCrit : BasisCrit (sdWardRows o) (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
    (hM : ∀ i, e i ^ 2 ≤ M i ^ 2)
    (hw : ∀ ℓ, ∏ i, softWeight a e M i ℓ =
      (1 + (sqE (ℓ 0))⁻¹) * (1 + (sqE (ℓ 0 + ℓ 1))⁻¹)) :
    Integrable fun ℓ : Fin 3 → Fin 4 → ℝ =>
      ‖eval (wickArg ℓ) (sdProductPoly (fun i s => (a i s : ℝ)) p P K)‖ *
        ∏ i, ((lineE (fun i s => (a i s : ℝ)) e M i ℓ).re)⁻¹ := by
  have hDecay : Integrable (majF (E := Fin 4 → ℝ) a fun i => 2 - d i) := by
    rw [funext (majF_merge a _ (sdWardRows o) cls hr)]
    refine sd_integrable_majF_of_triple_allocation _ _ 13 hCrit ?_ (by norm_num)
    intro T hT
    have hc : |(T.det : ℝ)| = 1 := by exact_mod_cast hT
    rw [det_matrixAct_pi, abs_pow, hc, one_pow]
  obtain ⟨S, hS⟩ := majF_slow a fun i => 2 - d i
  have hG := lbl_integrable_two_soft _ S (continuous_majF a _).measurable
    (fun ℓ => Finset.prod_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (nu_pos _).le _)) hS hDecay
  obtain ⟨C₁, hC₁, hline⟩ := line_growth a p
  choose C hC hdec using line_decay a e M hM
  let N : ℝ := ‖K‖ * ∏ i, (∑ s ∈ (P i).support, ‖(P i).coeff s‖) * C₁ ^ d i
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
    mul_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hC₁) _))
  have hre (i ℓ) : 0 ≤ ((lineE (fun i s => (a i s : ℝ)) e M i ℓ).re)⁻¹ := by
    rw [lineE_re]
    exact inv_nonneg.mpr (add_nonneg (sqE_nonneg _) (sub_nonneg.mpr (hM i)))
  have hW : Continuous fun ℓ : Fin 3 → Fin 4 → ℝ => wickArg ℓ := by
    refine continuous_pi fun j => ?_
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  refine (hG.const_mul (N * ∏ i, C i)).mono' ?_ (Eventually.of_forall fun ℓ => ?_)
  · exact (((MvPolynomial.continuous_eval _).comp hW).measurable.norm.mul
      (Finset.measurable_prod _ fun i _ =>
        (measurable_re.comp (measurable_lineE _ e M i)).inv)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hre i ℓ))]
    have h1 : _ ≤ N * ∏ i, nu (linF (a i) ℓ) ^ d i :=
      sd_productPoly_eval_bound (fun i s => (a i s : ℝ)) p P K (wickArg ℓ) d hd C₁ hC₁
      (fun i => nu (linF (a i) ℓ)) (fun i => one_le_nu _) (hline ℓ)
    have h2 : ∏ i, ((lineE (fun i s => (a i s : ℝ)) e M i ℓ).re)⁻¹ ≤
        ∏ i, (C i * (nu (linF (a i) ℓ) ^ 2)⁻¹ * softWeight a e M i ℓ) :=
      Finset.prod_le_prod₀ (fun i _ => hre i ℓ) fun i _ => hdec i ℓ
    refine (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hre i ℓ)
      (mul_nonneg hN (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _))).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := C), hw]
    have h3 : (∏ i, nu (linF (a i) ℓ) ^ d i) * ∏ i, (nu (linF (a i) ℓ) ^ 2)⁻¹ =
        majF a (fun i => 2 - d i) ℓ := by
      rw [majF, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hn := (nu_pos (linF (a i) ℓ)).ne'
      rw [← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hn), mul_right_comm, ← pow_add,
        Nat.add_sub_of_le (hd₂ i), mul_inv_cancel₀ (pow_ne_zero _ hn)]
    rw [← h3]
    ring

end QED.TotalProof.Lbl

end
