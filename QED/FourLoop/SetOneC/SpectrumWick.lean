/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickCov
public import QED.Integration.LoopWickCovStein
public import QED.Integration.LoopWickJoint
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Homogeneity of the Euclidean loop integral in the mass term

Let `A` be a positive definite matrix and `P` a homogeneous polynomial in the loop momenta. The
integral of `P (ℓ) / (ℓᵀ A ℓ + w) ^ n` is a power of `w` times a constant `c` which does not
depend on `w`: it vanishes for odd degree (`wick_odd`), and in degree `2 e` the power is
`-(n - 2 L - e)` (`wick_even`). The value at `w = 1 - i` bounds the constant by the integral of
`|P| / (ℓᵀ A ℓ + 1) ^ n` (`wick_even`).
-/

@[expose] public section

open Complex MeasureTheory Filter MvPolynomial Matrix
open QED.Integration.LoopWick
open scoped Real

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}

abbrev Poly (L : ℕ) := MvPolynomial (Fin L × Fin 4) ℂ

theorem wick_one (hA : A.PosDef) {n : ℕ} (hn : 4 * L < 2 * n) :
    ∃ c : ℂ, ∀ w : ℂ, w.im < 0 → wickIntegral A w n (1 : Poly L) = c * (w ^ (n - 2 * L))⁻¹ := by
  refine ⟨((π : ℂ) ^ 2) ^ L * (Gamma ((n : ℂ) - 2 * L) / Gamma n) * ((A.det ^ 2 : ℝ) : ℂ)⁻¹,
    fun w hw => ?_⟩
  have h1 := jointEnergyFirstIntegral_inv_minkQuad_pow hA hw hn
  have h2 := jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow hA hw (1 : Poly L) (n := n)
    (by simpa using hn)
  simp only [map_one, one_mul] at h2
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h3 : w ^ (2 * (L : ℂ) - n) = (w ^ (n - 2 * L))⁻¹ := by
    rw [← cpow_natCast, ← cpow_neg, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  rw [h1, h3, mul_pow] at h2
  have hI : (I : ℂ) ^ L ≠ 0 := pow_ne_zero _ I_ne_zero
  have h4 : wickIntegral A w n (1 : Poly L) =
      ∫ ℓE : Fin L → Fin 4 → ℝ, ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹ := by
    simp [wickIntegral]
  rw [h4]
  apply mul_left_cancel₀ hI
  rw [← h2]
  ring

theorem wickCovDeriv_homogeneous {ι : Type*} [Fintype ι] (c : ι → ℂ) {P : MvPolynomial ι ℂ}
    {d : ℕ} (h : P.IsHomogeneous (d + 1)) : (wickCovDeriv c P).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h1 := (isHomogeneous_C ι (c j)).mul (h.pderiv (i := j))
  simpa using h1

/-- **Even degree.** The integral is a constant times an integer power of the mass term. -/
theorem wick_power (hA : A.PosDef) (e : ℕ) : ∀ (n : ℕ) (P : Poly L), P.IsHomogeneous (2 * e) →
    2 * e + 4 * L < 2 * n →
      ∃ c : ℂ, ∀ w : ℂ, w.im < 0 → wickIntegral A w n P = c * (w ^ (n - 2 * L - e))⁻¹ := by
  induction e with
  | zero =>
    intro n P hP hn
    obtain ⟨c, hc⟩ := wick_one hA (n := n) (by omega)
    have hd : P.totalDegree = 0 := Nat.le_zero.mp (by simpa using hP.totalDegree_le)
    refine ⟨P.coeff 0 * c, fun w hw => ?_⟩
    rw [totalDegree_eq_zero_iff_eq_C.mp hd]
    have h := wickIntegral_C_mul A w n (P.coeff 0) 1
    rw [mul_one] at h
    rw [h, hc w hw]
    simp [mul_assoc]
  | succ e ih =>
    intro n P hP hn
    have hx : ∀ b ∈ P.support, ∃ c : ℂ, ∀ w : ℂ, w.im < 0 →
        wickIntegral A w n (monomial b (P.coeff b)) = c * (w ^ (n - 2 * L - (e + 1)))⁻¹ := by
      intro b hb
      have hdeg : b.degree = 2 * e + 2 := by
        rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hb]
        ring
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
        by_contra! h
        have : b = 0 := Finsupp.ext h
        simp [this] at hdeg
      set b' := b - Finsupp.single i 1 with hb'
      have hle : Finsupp.single i 1 ≤ b := by
        rw [Finsupp.single_le_iff]; omega
      have hbb : b' + Finsupp.single i 1 = b := tsub_add_cancel_of_le hle
      have hdeg' : b'.degree = 2 * e + 1 := by
        have := congrArg Finsupp.degree hbb
        rw [map_add, hdeg, Finsupp.degree_single] at this
        omega
      have hQ : (monomial b' (P.coeff b) : Poly L).IsHomogeneous (2 * e + 1) :=
        isHomogeneous_monomial _ hdeg'
      have hm : monomial b (P.coeff b) = (monomial b' (P.coeff b) : Poly L) * X i := by
        rw [X, monomial_mul_monomial, hbb, mul_one]
      obtain ⟨c, hc⟩ := ih (n - 1) _ (wickCovDeriv_homogeneous (wickCovContraction A i) hQ)
        (by omega)
      refine ⟨1 / (2 * ((n : ℂ) - 1)) * c, fun w hw => ?_⟩
      rw [hm, wickIntegral_mul_X hA hw _ i (by have := hQ.totalDegree_le; omega), hc w hw,
        mul_assoc, show n - 1 - 2 * L - e = n - 2 * L - (e + 1) by omega]
    choose! c hc using hx
    refine ⟨∑ b ∈ P.support, c b, fun w hw => ?_⟩
    conv_lhs => rw [← support_sum_monomial_coeff P]
    rw [wickIntegral_finsetSum hA hw, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun b hb => hc b hb w hw
    · intro b hb
      have h1 : (monomial b (P.coeff b)).totalDegree ≤ P.totalDegree := by
        rw [totalDegree_monomial _ (mem_support_iff.mp hb)]
        exact le_totalDegree hb
      have := hP.totalDegree_le
      omega

theorem wickArg_neg (ℓ : Fin L → Fin 4 → ℝ) (j : Fin L × Fin 4) :
    wickArg (-ℓ) j = -1 * wickArg ℓ j := by
  unfold wickArg
  split_ifs <;> simp

theorem eval_neg_one {ι : Type*} {P : MvPolynomial ι ℂ} {d : ℕ} (h : P.IsHomogeneous d)
    (x : ι → ℂ) : eval (fun i => -1 * x i) P = (-1) ^ d * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hd : ∑ i ∈ b.support, b i = d := (h.degree_eq_sum_deg_support hb).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

/-- **Odd degree.** The integral vanishes by the symmetry `ℓ ↦ -ℓ`. -/
theorem wick_odd (A : Matrix (Fin L) (Fin L) ℝ) {P : Poly L} {e : ℕ}
    (hP : P.IsHomogeneous (2 * e + 1)) (w : ℂ) (n : ℕ) : wickIntegral A w n P = 0 := by
  have h : wickIntegral A w n P = -wickIntegral A w n P := by
    conv_lhs => rw [wickIntegral, ← integral_neg_eq_self]
    rw [wickIntegral, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
    have h1 : euclQuad A (-ℓ) = euclQuad A ℓ := by simp [euclQuad]
    have h2 : eval (wickArg (-ℓ)) P = -eval (wickArg ℓ) P := by
      rw [show wickArg (-ℓ) = fun j => -1 * wickArg ℓ j from funext (wickArg_neg ℓ),
        eval_neg_one hP]
      simp [pow_succ]
    simp only [h1, h2, neg_mul]
  exact self_eq_neg.mp h

theorem euclQuad_nonneg (hA : A.PosDef) (ℓ : Fin L → Fin 4 → ℝ) : 0 ≤ euclQuad A ℓ := by
  have heq : euclQuad A ℓ = ∑ μ : Fin 4, (fun s => ℓ s μ) ⬝ᵥ A *ᵥ (fun s => ℓ s μ) := by
    simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [heq]
  exact Finset.sum_nonneg fun μ _ => by simpa using hA.posSemidef.dotProduct_mulVec_nonneg _

/-- The constant, normalized by the value at `w = 1 - i`. -/
def wickConst (A : Matrix (Fin L) (Fin L) ℝ) (n e : ℕ) (P : Poly L) : ℂ :=
  wickIntegral A (1 - I) n P * (1 - I) ^ (n - 2 * L - e)

/-- **Homogeneity in the mass term**, with the normalized constant. -/
theorem wick_even (hA : A.PosDef) {n e : ℕ} {P : Poly L} (hP : P.IsHomogeneous (2 * e))
    (hn : 2 * e + 4 * L < 2 * n) {w : ℂ} (hw : w.im < 0) :
    wickIntegral A w n P = wickConst A n e P * (w ^ (n - 2 * L - e))⁻¹ := by
  obtain ⟨c, hc⟩ := wick_power hA e n P hP hn
  have h1 : ((1 : ℂ) - I).im < 0 := by simp
  have h2 : (1 : ℂ) - I ≠ 0 := by intro h; simp [h] at h1
  rw [hc w hw, wickConst, hc _ h1, inv_mul_cancel_right₀ (pow_ne_zero _ h2)]

theorem norm_one_sub_I_le : ‖(1 : ℂ) - I‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  norm_num

/-- **The bound on the constant.** -/
theorem norm_wickConst_le (hA : A.PosDef) (n e : ℕ) (P : Poly L)
    (hi : Integrable fun ℓ => ‖eval (wickArg ℓ) P‖ * ((euclQuad A ℓ + 1) ^ n)⁻¹) :
    ‖wickConst A n e P‖ ≤ 2 ^ n *
      ∫ ℓ, ‖eval (wickArg ℓ) P‖ * ((euclQuad A ℓ + 1) ^ n)⁻¹ := by
  rw [wickConst, norm_mul, norm_pow, mul_comm]
  have h0 : 0 ≤ ∫ ℓ, ‖eval (wickArg ℓ) P‖ * ((euclQuad A ℓ + 1) ^ n)⁻¹ :=
    integral_nonneg fun ℓ => mul_nonneg (norm_nonneg _)
      (inv_nonneg.mpr (pow_nonneg (by linarith [euclQuad_nonneg hA ℓ]) _))
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact (pow_le_pow_left₀ (norm_nonneg _) norm_one_sub_I_le _).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  · refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun ℓ => ?_)
    have hq := euclQuad_nonneg hA ℓ
    rw [norm_mul, norm_inv, norm_pow]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) ?_ n)) (norm_nonneg _)
    have := Complex.re_le_norm (((euclQuad A ℓ : ℝ) : ℂ) + (1 - I))
    simpa using this

end

end QED.FourLoop.DressedLoop.Spectrum

end
