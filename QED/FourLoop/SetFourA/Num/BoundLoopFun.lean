/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundLoop
public import QED.TotalProof.LblGrow

/-!
# The twelve loop functions for complex squares of the lengths

`loopFunC` is the integral of `loopIntC` over the triangle. If the integrals of the inverse squares
of all real denominators are at most `J`, the function of index `i` is at most
`κ⁻³ loopCoeff S U i J` (`norm_loopFunC_le`).
-/

@[expose] public section

open Complex MeasureTheory
open QED.TotalProof.Lbl (denA denB loopInt loopFun thirdSq feynTri measurableSet_feynTri)

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The twelve loop functions with complex arguments. -/
noncomputable def loopFunC (s₁ s₂ s₃ : ℂ) (i : Fin 12) : ℂ :=
  ∫ p in feynTri, loopIntC s₁ s₂ s₃ p.1 p.2 i

/-- The coefficients of the bounds of the loop functions; `S U²` bounds the sum of the moduli of the
squares. -/
noncomputable def loopCoeff (S U : ℝ) : Fin 12 → ℝ :=
  ![8, 8, 8 * S + 10, 8 * S + 10, 16 / U ^ 2, 16 / U ^ 2, 16 / U ^ 2, 8 / U ^ 2, 8 / U ^ 2,
    160 / U ^ 2, 32 / U ^ 2, 32 / U ^ 2]

/-- The real integrals of the inverse squares of the denominators, for all orders of the weights,
are at most `J`. -/
structure LoopIntegrals (J u₁ u₂ u₃ : ℝ) : Prop where
  /-- The bound of an integral with the first denominator. -/
  boundA : ∀ v₁ v₂ v₃ : ℝ, (v₁ = u₁ ∧ v₂ = u₂ ∧ v₃ = u₃) ∨ (v₁ = u₁ ∧ v₂ = u₃ ∧ v₃ = u₂) ∨
    (v₁ = u₂ ∧ v₂ = u₁ ∧ v₃ = u₃) ∨ (v₁ = u₂ ∧ v₂ = u₃ ∧ v₃ = u₁) ∨
    (v₁ = u₃ ∧ v₂ = u₁ ∧ v₃ = u₂) ∨ (v₁ = u₃ ∧ v₂ = u₂ ∧ v₃ = u₁) →
    IntegrableOn (fun p ↦ (denA v₁ v₂ v₃ p.1 p.2)⁻¹ ^ 2) feynTri ∧
      ∫ p in feynTri, (denA v₁ v₂ v₃ p.1 p.2)⁻¹ ^ 2 ≤ J
  /-- The bound of an integral with the second denominator. -/
  boundB : ∀ v₁ v₂ : ℝ, (v₁ = u₁ ∧ v₂ = u₂) ∨ (v₁ = u₁ ∧ v₂ = u₃) ∨ (v₁ = u₂ ∧ v₂ = u₁) ∨
    (v₁ = u₂ ∧ v₂ = u₃) ∨ (v₁ = u₃ ∧ v₂ = u₁) ∨ (v₁ = u₃ ∧ v₂ = u₂) →
    IntegrableOn (fun p ↦ (denB v₁ v₂ p.1 p.2)⁻¹ ^ 2) feynTri ∧
      ∫ p in feynTri, (denB v₁ v₂ p.1 p.2)⁻¹ ^ 2 ≤ J

/-- Integration of a pointwise bound by two inverse squares. -/
theorem norm_integral_two_le {f : ℝ × ℝ → ℂ} {g h : ℝ × ℝ → ℝ} {k a b J : ℝ} (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : IntegrableOn g feynTri ∧ ∫ p in feynTri, g p ≤ J)
    (hh : IntegrableOn h feynTri ∧ ∫ p in feynTri, h p ≤ J)
    (hf : ∀ p ∈ feynTri, ‖f p‖ ≤ k * (a * g p + b * h p)) :
    ‖∫ p in feynTri, f p‖ ≤ k * ((a + b) * J) := by
  have i₁ := hg.1.const_mul a
  have i₂ := hh.1.const_mul b
  refine (norm_integral_le_of_norm_le ((i₁.add i₂).const_mul k)
    ((ae_restrict_iff' measurableSet_feynTri).2 (Filter.Eventually.of_forall hf))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i₁ i₂, integral_const_mul, integral_const_mul]
  have := mul_le_mul_of_nonneg_left hg.2 ha
  have := mul_le_mul_of_nonneg_left hh.2 hb
  gcongr
  linarith

variable {κ U S J u₁ u₂ u₃ : ℝ} {s₁ s₂ s₃ : ℂ}

/-- **The bound of the twelve loop functions.** -/
theorem norm_loopFunC_le (hu : LoopWeights U u₁ u₂ u₃) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hU : 0 < U)
    (hs : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃) (hS : ‖s₁‖ + ‖s₂‖ + ‖s₃‖ ≤ S * U ^ 2)
    (hJ : LoopIntegrals J u₁ u₂ u₃) (i : Fin 12) :
    ‖loopFunC s₁ s₂ s₃ i‖ ≤ κ⁻¹ ^ 3 * (loopCoeff S U i * J) := by
  have hk : 0 ≤ κ⁻¹ ^ 3 := by positivity
  have hS₀ : 0 ≤ S := by
    have : 0 ≤ S * U ^ 2 := le_trans (by positivity) hS
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hS' : ‖s₁‖ + ‖s₃‖ + ‖s₂‖ ≤ S * U ^ 2 := by linarith
  have f : ∀ n : ℝ, 0 ≤ n → 0 ≤ n / U ^ 2 := fun n hn ↦ by positivity
  have hu₂ := hu.rotate.swap
  have hs₂ := hs.rotate.swap
  rw [loopFunC]
  fin_cases i
  · refine (norm_integral_two_le (a := 6) (b := 2) hk (by norm_num) (by norm_num)
      (hJ.boundA u₁ u₃ u₂ (by simp)) (hJ.boundB u₃ u₂ (by simp)) fun p hp ↦
      norm_loopPC_le (triangleFacts hp) hu hκ hκ₁ hs).trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = (8 : ℝ))
    ring
  · refine (norm_integral_two_le (a := 6) (b := 2) hk (by norm_num) (by norm_num)
      (hJ.boundA u₁ u₂ u₃ (by simp)) (hJ.boundB u₂ u₃ (by simp)) fun p hp ↦
      norm_loopPC_le (triangleFacts hp) hu.swap hκ hκ₁ hs.swap).trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = (8 : ℝ))
    ring
  · refine (norm_integral_two_le (a := 8 * S + 6) (b := 4) hk (by positivity) (by norm_num)
      (hJ.boundA u₃ u₁ u₂ (by simp)) (hJ.boundB u₁ u₂ (by simp)) fun p hp ↦
      norm_loopQC_le (triangleFacts hp) hu hκ hκ₁ hU hs hS).trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = 8 * S + 10)
    ring
  · refine (norm_integral_two_le (a := 8 * S + 6) (b := 4) hk (by positivity) (by norm_num)
      (hJ.boundA u₂ u₁ u₃ (by simp)) (hJ.boundB u₁ u₃ (by simp)) fun p hp ↦
      norm_loopQC_le (triangleFacts hp) hu.swap hκ hκ₁ hU hs.swap hS').trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = 8 * S + 10)
    ring
  · refine (norm_integral_two_le (a := 16 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₁ u₃ u₂ (by simp)) (hJ.boundA u₁ u₃ u₂ (by simp)) fun p hp ↦
      (norm_loopRC_le (triangleFacts hp) hu hκ hκ₁ hU hs).trans_eq (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 16 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₃ u₂ u₁ (by simp)) (hJ.boundA u₃ u₂ u₁ (by simp)) fun p hp ↦
      (norm_loopRC_le (triangleFacts hp) hu.rotate hκ hκ₁ hU hs.rotate).trans_eq
        (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 16 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₁ u₂ u₃ (by simp)) (hJ.boundA u₁ u₂ u₃ (by simp)) fun p hp ↦
      (norm_loopRC_le (triangleFacts hp) hu.swap hκ hκ₁ hU hs.swap).trans_eq
        (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 8 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₁ u₃ u₂ (by simp)) (hJ.boundA u₁ u₃ u₂ (by simp)) fun p hp ↦
      (norm_loopSC_le (triangleFacts hp) hu₂ hκ hκ₁ hU hs₂).trans_eq (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 8 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₃ u₁ u₂ (by simp)) (hJ.boundA u₃ u₁ u₂ (by simp)) fun p hp ↦
      (norm_loopSC_le (triangleFacts hp) hu hκ hκ₁ hU hs).trans_eq (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 160 / U ^ 2) (b := 0) hk (f _ (by norm_num)) le_rfl
      (hJ.boundA u₁ u₃ u₂ (by simp)) (hJ.boundA u₁ u₃ u₂ (by simp)) fun p hp ↦
      (norm_loopTC_le (triangleFacts hp) hu hκ hκ₁ hU hs).trans_eq (by ring)).trans_eq ?_
    simp [loopCoeff]
  · refine (norm_integral_two_le (a := 8 / U ^ 2) (b := 24 / U ^ 2) hk (f _ (by norm_num))
      (f _ (by norm_num)) (hJ.boundA u₂ u₁ u₃ (by simp)) (hJ.boundB u₁ u₃ (by simp)) fun p hp ↦
      (norm_neg _).trans_le
        (norm_loopUC_le (triangleFacts hp) hu.swap hκ hκ₁ hU hs.swap)).trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = 32 / U ^ 2)
    ring
  · refine (norm_integral_two_le (a := 8 / U ^ 2) (b := 24 / U ^ 2) hk (f _ (by norm_num))
      (f _ (by norm_num)) (hJ.boundA u₃ u₁ u₂ (by simp)) (hJ.boundB u₁ u₂ (by simp)) fun p hp ↦
      norm_loopUC_le (triangleFacts hp) hu hκ hκ₁ hU hs).trans_eq ?_
    refine congrArg (fun a ↦ κ⁻¹ ^ 3 * (a * J)) (?_ : _ = 32 / U ^ 2)
    ring

/-- The real integrals for one short and two long sides, in the three positions of the short
side. -/
theorem loopIntegrals_short {U q J : ℝ} (hq : q ^ 2 ≤ U ^ 2)
    (h : ∀ k, ∫ p in feynTri, (Tail.shortForm U q p k ^ 2)⁻¹ ≤ J) :
    LoopIntegrals J (q ^ 2) (U ^ 2) (U ^ 2) := by
  have iA : ∀ k : Fin 3, ∀ g : ℝ × ℝ → ℝ, (∀ p, g p = Tail.shortForm U q p k) →
      IntegrableOn (fun p ↦ (g p)⁻¹ ^ 2) feynTri ∧ ∫ p in feynTri, (g p)⁻¹ ^ 2 ≤ J := by
    intro k g hg
    have e : (fun p ↦ (g p)⁻¹ ^ 2) = fun p ↦ (Tail.shortForm U q p k ^ 2)⁻¹ := by
      funext p
      rw [hg, inv_pow]
    rw [e]
    exact ⟨Tail.integrableOn_shortForm U q k, h k⟩
  have iB : ∀ k : Fin 3, ∀ g : ℝ × ℝ → ℝ, Measurable g →
      (∀ p ∈ feynTri, Tail.shortForm U q p k ≤ g p) →
      IntegrableOn (fun p ↦ (g p)⁻¹ ^ 2) feynTri ∧ ∫ p in feynTri, (g p)⁻¹ ^ 2 ≤ J := by
    intro k g hm hg
    have hle : ∀ p ∈ feynTri, (g p)⁻¹ ^ 2 ≤ (Tail.shortForm U q p k ^ 2)⁻¹ := by
      intro p hp
      have h1 := Tail.one_le_shortForm U q hp k
      rw [← inv_pow]
      have := hg p hp
      have h2 : 0 < g p := by linarith
      gcongr
    have i₁ : IntegrableOn (fun p ↦ (g p)⁻¹ ^ 2) feynTri := by
      refine (Tail.integrableOn_shortForm U q k).mono'
        (hm.inv.pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_feynTri).2 (Filter.Eventually.of_forall fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle p hp
    exact ⟨i₁, (setIntegral_mono_on i₁ (Tail.integrableOn_shortForm U q k) measurableSet_feynTri
      hle).trans (h k)⟩
  constructor
  · rintro v₁ v₂ v₃ (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact iA 2 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
    · exact iA 2 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
    · exact iA 1 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
    · exact iA 0 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
    · exact iA 1 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
    · exact iA 0 _ fun p ↦ by simp [denA, Tail.shortForm]; ring
  · have m : ∀ a b : ℝ, Measurable fun p : ℝ × ℝ ↦ denB a b p.1 p.2 := by
      intro a b
      unfold denB
      fun_prop
    have p₁ : ∀ p ∈ feynTri, 0 ≤ p.1 * p.2 := fun p hp ↦ by
      have := triangleFacts hp
      exact mul_nonneg this.hx.le this.hy.le
    have p₂ : ∀ p ∈ feynTri, 0 ≤ p.1 * (1 - p.1 - p.2) := fun p hp ↦ by
      have := triangleFacts hp
      exact mul_nonneg this.hx.le this.hz.le
    have p₃ : ∀ p ∈ feynTri, 0 ≤ p.2 * (1 - p.1 - p.2) := fun p hp ↦ by
      have := triangleFacts hp
      exact mul_nonneg this.hy.le this.hz.le
    have short₁ : ∀ p ∈ feynTri, Tail.shortForm U q p 1 ≤ denB (q ^ 2) (U ^ 2) p.1 p.2 := by
      intro p hp
      have := mul_nonneg (sq_nonneg q) (p₁ p hp)
      simp only [denB, Tail.shortForm, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    have short₂ : ∀ p ∈ feynTri, Tail.shortForm U q p 0 ≤ denB (U ^ 2) (q ^ 2) p.1 p.2 := by
      intro p hp
      have := mul_nonneg (sq_nonneg q) (p₁ p hp)
      simp only [denB, Tail.shortForm, Matrix.cons_val_zero]
      linarith
    have long : ∀ p ∈ feynTri, Tail.shortForm U q p 2 ≤ denB (U ^ 2) (U ^ 2) p.1 p.2 := by
      intro p hp
      have := mul_le_mul_of_nonneg_right hq (p₁ p hp)
      have := mul_nonneg (sq_nonneg U) (p₁ p hp)
      simp only [denB, Tail.shortForm, Matrix.cons_val]
      linarith
    rintro v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact iB 1 _ (m _ _) short₁
    · exact iB 1 _ (m _ _) short₁
    · exact iB 0 _ (m _ _) short₂
    · exact iB 2 _ (m _ _) long
    · exact iB 0 _ (m _ _) short₂
    · exact iB 2 _ (m _ _) long

/-- The complex loop functions extend the real ones. -/
theorem loopFunC_ofReal {Q₁ Q₂ t : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (ht : t ^ 2 < 1) (i : Fin 12) :
    loopFunC ((Q₁ ^ 2 : ℝ) : ℂ) ((Q₂ ^ 2 : ℝ) : ℂ) ((thirdSq Q₁ Q₂ t : ℝ) : ℂ) i =
      (loopFun Q₁ Q₂ t i : ℂ) := by
  rw [QED.TotalProof.Lbl.loopFun_eq h₁ h₂
    (abs_lt.1 ((sq_lt_one_iff_abs_lt_one t).1 ht)).1, loopFunC,
    ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ loopIntC_ofReal _ _ _ _ _ i)

end QED.FourLoop.SetFourA.Num.Bound
