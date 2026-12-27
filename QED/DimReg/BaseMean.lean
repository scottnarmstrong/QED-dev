/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals of products of functions of lines

Each line `h` has a momentum `∑ i, v h i • k i`, a combination of the loop momenta `k i`.

* `integrable_base`: a product over a base of the lines is integrable, if every factor is;
* `integrable_prod_of_bases`: a product over all lines is integrable, if its exponents are a mean of
  bases. By the weighted mean inequality it is at most a sum of products over bases.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QED.DimReg

variable {K J L m : ℕ}

/-- A linear change of the loop momenta. -/
theorem integrable_change {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.det ≠ 0)
    {F : (Fin L → Fin m → ℝ) → ℝ} (hF : Integrable F) :
    Integrable fun k : Fin L → Fin m → ℝ => F fun a => ∑ i, A a i • k i := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  let f (B : Matrix (Fin L) (Fin L) ℝ) : (Fin L → Fin m → ℝ) →ₗ[ℝ] Fin L → Fin m → ℝ :=
    { toFun := fun k a => ∑ i, B a i • k i
      map_add' := fun x y => by
        funext a
        simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun c x => by
        funext a
        simp [Finset.smul_sum, smul_comm c] }
  have hf (B C : Matrix (Fin L) (Fin L) ℝ) (h : B * C = 1) (k : Fin L → Fin m → ℝ) :
      f B (f C k) = k := by
    funext a
    change ∑ i, B a i • ∑ j, C i j • k j = k a
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let e : (Fin L → Fin m → ℝ) ≃ₗ[ℝ] Fin L → Fin m → ℝ :=
    { f A with
      invFun := f A⁻¹
      left_inv := hf _ _ (A.nonsing_inv_mul hu)
      right_inv := hf _ _ (A.mul_nonsing_inv hu) }
  have hd : LinearMap.det (f A) ≠ 0 := e.isUnit_det'.ne_zero
  have hc : Measurable (f A) := (LinearMap.continuous_of_finiteDimensional (f A)).measurable
  refine Integrable.comp_measurable (f := f A) ?_ hc
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd]
  exact hF.smul_measure ENNReal.ofReal_ne_top

/-- **A product over a base is integrable**, if every factor is. -/
theorem integrable_base {v : Fin K → Fin L → ℝ} {b : Fin L → Fin K} (hb : LineCone.IsBase v b)
    {f : Fin K → (Fin m → ℝ) → ℝ} (hf : ∀ a, Integrable (f (b a))) :
    Integrable fun k : Fin L → Fin m → ℝ => ∏ a, f (b a) (∑ i, v (b a) i • k i) :=
  integrable_change hb (F := fun x => ∏ a, f (b a) (x a)) (Integrable.fintype_prod hf)

/-- **A product over the lines whose exponents are a mean of bases is integrable.** The number
`θ h` is the weight of the bases that contain the line `h`. -/
theorem integrable_prod_of_bases (v : Fin K → Fin L → ℝ) (b : Fin J → Fin L → Fin K)
    (hb : ∀ j, LineCone.IsBase v (b j)) (c : Fin J → ℝ) (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1)
    {g : Fin K → (Fin m → ℝ) → ℝ} (hm : ∀ h, Measurable (g h)) (h0 : ∀ h x, 0 ≤ g h x)
    {θ : Fin K → ℝ} (hθ : ∀ h, θ h = ∑ j, ∑ a, if b j a = h then c j else 0)
    (hi : ∀ h, 0 < θ h → Integrable fun x => g h x ^ (θ h)⁻¹)
    (h1 : ∀ h, θ h = 0 → ∀ x, g h x ≤ 1) :
    Integrable fun k : Fin L → Fin m → ℝ => ∏ h, g h (∑ i, v h i • k i) := by
  have hθ0 (h) : 0 ≤ θ h := by
    rw [hθ]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hc j]
  have hpos (j : Fin J) (hj : 0 < c j) (a : Fin L) : 0 < θ (b j a) := by
    rw [hθ]
    refine hj.trans_le ?_
    calc c j = if b j a = b j a then c j else 0 := by simp
      _ ≤ ∑ a', if b j a' = b j a then c j else 0 :=
        Finset.single_le_sum (f := fun a' => if b j a' = b j a then c j else 0)
          (fun a' _ => by split_ifs <;> simp [hc j]) (Finset.mem_univ a)
      _ ≤ _ := Finset.single_le_sum
          (f := fun j' => ∑ a', if b j' a' = b j a then c j' else 0)
          (fun j' _ => Finset.sum_nonneg fun a' _ => by split_ifs <;> simp [hc j'])
          (Finset.mem_univ j)
  -- the terms of the sum
  let T (j : Fin J) (k : Fin L → Fin m → ℝ) : ℝ :=
    ∏ a, g (b j a) (∑ i, v (b j a) i • k i) ^ (θ (b j a))⁻¹
  have hT0 (j k) : 0 ≤ T j k := Finset.prod_nonneg fun a _ => Real.rpow_nonneg (h0 _ _) _
  have hT : Integrable fun k => ∑ j, c j * T j k := by
    refine integrable_finsetSum _ fun j _ => ?_
    rcases (hc j).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact integrable_zero _ _ _
    · exact (integrable_base (f := fun h x => g h x ^ (θ h)⁻¹) (hb j)
        fun a => hi _ (hpos j h a)).const_mul _
  have hmeas : Measurable fun k : Fin L → Fin m → ℝ => ∏ h, g h (∑ i, v h i • k i) :=
    Finset.measurable_prod _ fun h _ => (hm h).comp (by fun_prop)
  refine hT.mono' hmeas.aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun h _ => h0 h _)]
  refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted Finset.univ c (fun j => T j k)
    (fun j _ => hc j) hc1 fun j _ => hT0 j k)
  -- the exponents of a line add up to one
  set x : Fin K → ℝ := fun h => g h (∑ i, v h i • k i) with hx
  have hx0 (h) : 0 ≤ x h := h0 h _
  have e1 (j : Fin J) : T j k ^ c j = ∏ h, ∏ a, if b j a = h then (x h ^ (θ h)⁻¹) ^ c j else 1 := by
    rw [Finset.prod_comm]
    simp only [T, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
    exact (Real.finsetProd_rpow _ _ (fun a _ => Real.rpow_nonneg (hx0 _) _) _).symm
  simp only [e1]
  rw [Finset.prod_comm]
  refine Finset.prod_le_prod₀ (fun h _ => hx0 h) fun h _ => ?_
  rcases (hθ0 h).eq_or_lt with h2 | h2
  · refine (h1 h h2.symm _).trans (le_of_eq ?_)
    refine (Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun a _ => ?_).symm
    split_ifs with h3
    · have h4 : c j = 0 := by
        by_contra h5
        have h6 := hpos j ((hc j).lt_of_ne' h5) a
        rw [h3, ← h2] at h6
        exact h6.false
      rw [h4, Real.rpow_zero]
    · rfl
  · refine le_of_eq ?_
    have e2 (j : Fin J) (a : Fin L) : (if b j a = h then (x h ^ (θ h)⁻¹) ^ c j else 1) =
        (x h ^ (θ h)⁻¹) ^ (if b j a = h then c j else 0) := by
      split_ifs <;> simp
    have hy : 0 ≤ x h ^ (θ h)⁻¹ := Real.rpow_nonneg (hx0 h) _
    have hn (j a) : 0 ≤ if b j a = h then c j else 0 := by split_ifs <;> simp [hc j]
    simp only [e2]
    simp only [← Real.rpow_sum_of_nonneg hy fun a _ => hn _ a]
    rw [← Real.rpow_sum_of_nonneg hy fun j _ => Finset.sum_nonneg fun a _ => hn j a, ← hθ,
      ← Real.rpow_mul (hx0 h), inv_mul_cancel₀ h2.ne', Real.rpow_one]

end QED.DimReg

end
