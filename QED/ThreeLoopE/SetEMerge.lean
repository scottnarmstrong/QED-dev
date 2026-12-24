/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELetterBlock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two lines with the same momentum

The forms `loopU`, `loopR` depend on the parameters of two lines with the same momentum only
through their sum. `integral_merge` is the integral over the two parameters at a fixed sum:

  `∫ xᵢ ^ k F(x with xᵢ added to xⱼ) = ∫ yⱼ ^ (k + 1) / (k + 1) F(y)`.

`int_loop_merge` is this for an integrand with a power of `loopU`.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

/-- The parameters without the line `i`, with `xᵢ` added to the line `j` of the shorter list. -/
@[expose] def mg {m : ℕ} (i : Fin (m + 1)) (j : Fin m) (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun l => x (i.succAbove l) + Pi.single (M := fun _ => ℝ) j (x i) l

/-- The shear `(t, y) ↦ (t, y + t eⱼ)`. -/
private def shear {m : ℕ} (j : Fin m) : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) where
  toFun p := (p.1, fun l => p.2 l + Pi.single (M := fun _ => ℝ) j p.1 l)
  invFun p := (p.1, fun l => p.2 l - Pi.single (M := fun _ => ℝ) j p.1 l)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    refine measurable_fst.prodMk (.of_eval fun l => ?_)
    refine ((measurable_pi_apply l).comp measurable_snd).add ?_
    by_cases h : l = j
    · subst h; simpa using measurable_fst
    · simp [Pi.single_eq_of_ne h]
  measurable_invFun := by
    refine measurable_fst.prodMk (.of_eval fun l => ?_)
    refine ((measurable_pi_apply l).comp measurable_snd).sub ?_
    by_cases h : l = j
    · subst h; simpa using measurable_fst
    · simp [Pi.single_eq_of_ne h]

private theorem shear_mp {m : ℕ} (j : Fin m) :
    MeasurePreserving (shear j) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).skew_product (g := fun t y => y + Pi.single j t)
    (shear j).measurable.snd (.of_forall fun _ => map_add_right_eq_self volume _)

/-- **Two parameters at a fixed sum.** -/
theorem integral_merge {m : ℕ} (i : Fin (m + 1)) (j : Fin m) (k : ℕ) (F : (Fin m → ℝ) → ℝ)
    (h : IntegrableOn (fun x => x i ^ k * F (mg i j x)) (orth (Fin (m + 1)))) :
    IntegrableOn (fun y => y j ^ (k + 1) / (k + 1) * F y) (orth (Fin m)) ∧
      ∫ x in orth (Fin (m + 1)), x i ^ k * F (mg i j x) =
        ∫ y in orth (Fin m), y j ^ (k + 1) / (k + 1) * F y := by
  let S : Set (ℝ × (Fin m → ℝ)) := {p | 0 < p.1 ∧ p.1 < p.2 j ∧ p.2 ∈ orth (Fin m)}
  let H : ℝ × (Fin m → ℝ) → ℝ := fun p => p.1 ^ k * F p.2
  let θ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).trans (shear j)
  have hθ : MeasurePreserving θ volume (volume.prod volume) :=
    (shear_mp j).comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  have e1 (x : Fin (m + 1) → ℝ) : θ x = (x i, mg i j x) := rfl
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)).inter
      (measurable_snd measurableSet_orth))
  have e2 : orth (Fin (m + 1)) = θ ⁻¹' S := by
    ext x
    simp only [mem_preimage, e1, S, mem_ofPred_eq, mem_orth, Fin.forall_iff_succAbove i, mg]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, by simpa using h1 j, fun l => ?_⟩
      by_cases hl : l = j
      · subst hl; have := h1 l; simp; linarith
      · simpa [Pi.single_eq_of_ne hl] using h1 l
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, fun l => ?_⟩
      by_cases hl : l = j
      · subst hl; simpa using h1
      · simpa [Pi.single_eq_of_ne hl] using h2 l
  have hI : IntegrableOn H S (volume.prod volume) := by
    rw [← hθ.integrableOn_comp_preimage θ.measurableEmbedding, ← e2]
    exact h
  have e3 : ∫ x in orth (Fin (m + 1)), x i ^ k * F (mg i j x) = ∫ p in S, H p := by
    rw [e2]
    exact hθ.setIntegral_preimage_emb θ.measurableEmbedding H S
  have hI' := (integrable_indicator_iff hS).2 hI
  have e4 (y : Fin m → ℝ) : ∫ t, S.indicator H (t, y) =
      (orth (Fin m)).indicator (fun y => y j ^ (k + 1) / (k + 1) * F y) y := by
    by_cases hy : y ∈ orth (Fin m)
    · have : (fun t => S.indicator H (t, y)) = (Ioo 0 (y j)).indicator fun t => t ^ k * F y := by
        funext t
        by_cases ht : t ∈ Ioo 0 (y j)
        · rw [indicator_of_mem ht, indicator_of_mem (show (t, y) ∈ S from ⟨ht.1, ht.2, hy⟩)]
        · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht ⟨h.1, h.2.1⟩]
      rw [this, integral_indicator measurableSet_Ioo, integral_mul_const, indicator_of_mem hy,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mem_orth.1 hy j).le,
        integral_pow]
      simp
    · rw [indicator_of_notMem hy]
      refine integral_eq_zero_of_ae (.of_forall fun t => indicator_of_notMem (fun h => hy h.2.2) _)
  have hR := hI'.integral_prod_right
  simp only [e4] at hR
  refine ⟨(integrable_indicator_iff measurableSet_orth).1 hR, ?_⟩
  rw [e3, ← integral_indicator hS, Measure.volume_eq_prod, integral_prod_symm _ hI']
  simp only [e4]
  rw [integral_indicator measurableSet_orth]

section Loop

variable {m : ℕ} {u v : Fin (m + 1) → ℝ} {u' v' : Fin m → ℝ} {i : Fin (m + 1)} {j : Fin m}

theorem sum_mg (i : Fin (m + 1)) (j : Fin m) {c : Fin (m + 1) → ℝ} {c' : Fin m → ℝ}
    (h : ∀ l, c (i.succAbove l) = c' l) (hj : c i = c' j) (x : Fin (m + 1) → ℝ) :
    ∑ l, x l * c l = ∑ l, mg i j x l * c' l := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [mg, add_mul, Finset.sum_add_distrib, h, hj]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
  simp

variable (hu : ∀ l, u (i.succAbove l) = u' l) (hv : ∀ l, v (i.succAbove l) = v' l)
  (hui : u i = u' j) (hvi : v i = v' j)

include hu hui in
theorem loop00_mg (a : ℝ) (x : Fin (m + 1) → ℝ) : loop00 u a x = loop00 u' a (mg i j x) := by
  rw [loop00, loop00, sum_mg i j (c := fun l => u l ^ 2) (c' := fun l => u' l ^ 2)
    (fun l => by simp only [hu]) (by simp only [hui])]

include hv hvi in
theorem loop11_mg (b : ℝ) (x : Fin (m + 1) → ℝ) : loop11 v b x = loop11 v' b (mg i j x) := by
  rw [loop11, loop11, sum_mg i j (c := fun l => v l ^ 2) (c' := fun l => v' l ^ 2)
    (fun l => by simp only [hv]) (by simp only [hvi])]

include hu hv hui hvi in
theorem loop01_mg (x : Fin (m + 1) → ℝ) : loop01 u v x = loop01 u' v' (mg i j x) := by
  rw [loop01, loop01, sum_mg i j (c := fun l => u l * v l) (c' := fun l => u' l * v' l)
    (fun l => by simp only [hu, hv]) (by simp only [hui, hvi])]

include hu hv hui hvi in
theorem loopU_mg (a b : ℝ) (x : Fin (m + 1) → ℝ) :
    loopU u v a b x = loopU u' v' a b (mg i j x) := by
  rw [loopU, loopU, loop00_mg hu hui, loop11_mg hv hvi, loop01_mg hu hv hui hvi]

include hu hv hui hvi in
theorem loopR_mg (a b : ℝ) (x : Fin (m + 1) → ℝ) (r : ℕ) :
    loopR u v a b x r = loopR u' v' a b (mg i j x) r := by
  simp only [loopR, loopU_mg hu hv hui hvi, loop00_mg hu hui, loop11_mg hv hvi,
    loop01_mg hu hv hui hvi]

include hu hv hui hvi in
/-- **Two lines with the same momentum are one line.** -/
theorem int_loop_merge {a b s : ℝ} (k : ℕ) {W : (Fin (m + 1) → ℝ) → ℝ} {w : (Fin m → ℝ) → ℝ}
    (hW : ∀ x, W x = x i ^ k * w (mg i j x))
    (hI : IntegrableOn (fun x => W x * loopU u v a b x ^ (-s)) (orth (Fin (m + 1)))) :
    IntegrableOn (fun y => y j ^ (k + 1) / (k + 1) * w y * loopU u' v' a b y ^ (-s))
      (orth (Fin m)) ∧
    ∫ x in orth (Fin (m + 1)), W x * loopU u v a b x ^ (-s) =
      ∫ y in orth (Fin m), y j ^ (k + 1) / (k + 1) * w y * loopU u' v' a b y ^ (-s) := by
  have e (x : Fin (m + 1) → ℝ) : W x * loopU u v a b x ^ (-s) =
      x i ^ k * (fun y => w y * loopU u' v' a b y ^ (-s)) (mg i j x) := by
    rw [hW, loopU_mg hu hv hui hvi, mul_assoc]
  simp only [e] at hI ⊢
  have := integral_merge i j k (fun y => w y * loopU u' v' a b y ^ (-s)) hI
  simpa only [mul_assoc] using this

end Loop

/-- The names of the lines do not matter. -/
theorem integral_orth_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (G : (Fin n → ℝ) → ℝ) :
    ∫ x in orth (Fin n), G (x ∘ e) = ∫ x in orth (Fin n), G x := by
  have hm := volume_preserving_arrowCongr' e⁻¹ (MeasurableEquiv.refl ℝ) (.id _)
  have me := (MeasurableEquiv.arrowCongr' e⁻¹ (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hp : orth (Fin n) = (fun y : Fin n → ℝ => y ∘ e) ⁻¹' orth (Fin n) := by
    ext y
    simp only [mem_preimage, mem_orth, Function.comp_apply]
    exact ⟨fun h i => h _, fun h i => by simpa using h (e.symm i)⟩
  conv_lhs => rw [hp]
  exact hm.setIntegral_preimage_emb me G _

end QED.ThreeLoopE.Engine
