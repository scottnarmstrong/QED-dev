/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinExpansion
import Mathlib.Logic.Function.Basic

/-!
# Weighted derivatives restricted to coordinate faces

Setting complementary coordinates to zero kills any monomial with a
positive degree in those coordinates. The remaining monomials shift the
Mellin exponents only in the variables on the face.
-/

@[expose] public section

open Complex Filter MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe eventually_list)

namespace QED.DimReg.ThreeLoop

variable {N M : ℕ}

/-- Extension by zero along a coordinate embedding. -/
noncomputable def mellinZeroExtend (f : Fin M ↪ Fin N) (x : Fin M → ℝ) : Fin N → ℝ :=
  Function.extend f x (fun _ => 0)

theorem mellinZeroExtend_apply (f : Fin M ↪ Fin N) (x : Fin M → ℝ) (i : Fin M) :
    mellinZeroExtend f x (f i) = x i :=
  f.injective.extend_apply x _ i

theorem mellinZeroExtend_off (f : Fin M ↪ Fin N) (x : Fin M → ℝ) {j : Fin N}
    (hj : j ∉ Set.range f) : mellinZeroExtend f x j = 0 :=
  Function.extend_apply' x _ j hj

theorem measurable_mellinZeroExtend (f : Fin M ↪ Fin N) : Measurable (mellinZeroExtend f) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    simpa only [mellinZeroExtend_apply] using measurable_pi_apply (X := fun _ : Fin M => ℝ) i
  · simp only [mellinZeroExtend_off f _ hj]
    exact measurable_const

theorem mellinZeroExtend_nonneg (f : Fin M ↪ Fin N) {x : Fin M → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : Fin N) : 0 ≤ mellinZeroExtend f x j := by
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    simpa only [mellinZeroExtend_apply] using hx i
  · rw [mellinZeroExtend_off f _ hj]

/-- Restriction of a monomial is either zero or the product on the face. -/
theorem prod_pow_mellinZeroExtend (f : Fin M ↪ Fin N) (x : Fin M → ℝ) (α : Fin N → ℕ) :
    (∏ i, mellinZeroExtend f x i ^ α i) =
      if ∀ i ∉ Set.range f, α i = 0 then ∏ i, x i ^ α (f i) else 0 := by
  classical
  split_ifs with h
  · rw [← Finset.prod_subset (s₁ := Finset.univ.map f) (s₂ := Finset.univ)
      (Finset.subset_univ _) (fun j _ hj => by
        rw [h j (fun hj' => by
          obtain ⟨i, rfl⟩ := hj'
          exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)), pow_zero])]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => by rw [mellinZeroExtend_apply]
  · push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [mellinZeroExtend_off f _ hj, zero_pow hj'])

/-- Adjacent zero extensions differ only in the newly added coordinate. -/
theorem mellinZeroExtend_snoc {M : ℕ} (f : Fin (M + 1) ↪ Fin N)
    (x : Fin M → ℝ) (s t : ℝ) :
    Function.update (mellinZeroExtend f (Fin.snoc x t)) (f (Fin.last M)) s =
      mellinZeroExtend f (Fin.snoc x s) := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    induction i using Fin.lastCases with
    | last => rw [Function.update_self, mellinZeroExtend_apply, Fin.snoc_last]
    | cast i =>
      rw [Function.update_of_ne (f.injective.ne (Fin.castSucc_ne_last i)),
        mellinZeroExtend_apply, mellinZeroExtend_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Function.update_of_ne (fun h => hj ⟨Fin.last M, h.symm⟩),
      mellinZeroExtend_off f _ hj, mellinZeroExtend_off f _ hj]

theorem mellinZeroExtend_snoc_zero {M : ℕ} (f : Fin (M + 1) ↪ Fin N) (x : Fin M → ℝ) :
    mellinZeroExtend f (Fin.snoc x 0) = mellinZeroExtend (Fin.castSuccEmb.trans f) x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    induction i using Fin.lastCases with
    | last =>
      rw [mellinZeroExtend_apply, Fin.snoc_last, mellinZeroExtend_off]
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i (f.injective hi)
    | cast i =>
      rw [mellinZeroExtend_apply, Fin.snoc_castSucc]
      exact (mellinZeroExtend_apply (Fin.castSuccEmb.trans f) x i).symm
  · rw [mellinZeroExtend_off f _ hj, mellinZeroExtend_off]
    rintro ⟨i, hi⟩
    exact hj ⟨i.castSucc, hi⟩

/-- A monomial contributes to the integral on a face precisely when its
exponents outside the embedded coordinates vanish. -/
noncomputable def mellinSliceTerm
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (l : ℂ)
    (f : Fin M ↪ Fin N) (ν : Fin M → ℂ) (t : PowTerm N) (α : Fin N →₀ ℕ)
    (x : Fin M → ℝ) : ℂ :=
  open Classical in
  if ∀ i ∉ Set.range f, α i = 0 then
    t.c l * (t.Q.coeff α : ℂ) *
      lpIntegrand (fun y => MvPolynomial.eval (mellinZeroExtend f y) P)
        (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j) x
  else 0

/-- The weighted derivative is the sum of its restricted monomial integrands. -/
theorem mellinWeight_powFamily_slice
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (w : List (Fin N)) (l : ℂ)
    (f : Fin M ↪ Fin N) (ν : Fin M → ℂ) {x : Fin M → ℝ} (hx : x ∈ posOrthant M) :
    mellinWeightIter ν x * powFamily P a w l (mellinZeroExtend f x) =
      ((powTerms P a w).map fun t =>
        ∑ α ∈ t.Q.support, mellinSliceTerm P a l f ν t α x).sum := by
  classical
  have hp := mem_posOrthant.mp hx
  simp only [powFamily, ← list_sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  unfold PowTerm.eval
  rw [MvPolynomial.eval_eq', ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold mellinSliceTerm
  rw [prod_pow_mellinZeroExtend]
  split_ifs with h
  · rw [lpIntegrand]
    have he (i : Fin M) : (x i : ℂ) ^ (natShift ν (fun i => α (f i)) i - 1) =
        (x i : ℂ) ^ (ν i - 1) * (x i : ℂ) ^ α (f i) := by
      rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr (hp i).ne')]
      congr 1
      unfold natShift
      ring
    simp only [he, Finset.prod_mul_distrib, ofReal_mul, ofReal_prod, ofReal_pow, mellinWeightIter,
      show -((2 * a l + 2 * (t.j : ℂ)) / 2) = -(a l + t.j) from by ring]
    ring
  · simp

private theorem integrableOn_mellinSliceTerm
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (l : ℂ) (f : Fin M ↪ Fin N)
    (ν : Fin M → ℂ) (t : PowTerm N) (α : Fin N →₀ ℕ)
    (hc : LPConvergent (fun x => MvPolynomial.eval (mellinZeroExtend f x) P)
      (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j)) :
    IntegrableOn (mellinSliceTerm P a l f ν t α) (posOrthant M) := by
  classical
  change IntegrableOn (fun x => mellinSliceTerm P a l f ν t α x) (posOrthant M)
  by_cases h : ∀ i ∉ Set.range f, α i = 0
  · simpa only [mellinSliceTerm, ite_eq_left h, LPConvergent, IntegrableOn]
      using hc.const_mul (t.c l * (t.Q.coeff α : ℂ))
  · simpa only [mellinSliceTerm, ite_eq_right h] using integrableOn_zero (s := posOrthant M)

/-- Each weighted derivative on the face is integrable if its finitely many
shifted LP monomials on that face are integrable. -/
theorem integrableOn_mellinWeight_powFamily_slice
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (w : List (Fin N)) (l : ℂ)
    (f : Fin M ↪ Fin N) (ν : Fin M → ℂ)
    (hcv : ∀ t ∈ powTerms P a w, ∀ α ∈ t.Q.support,
      LPConvergent (fun x => MvPolynomial.eval (mellinZeroExtend f x) P)
        (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j)) :
    IntegrableOn (fun x => mellinWeightIter ν x * powFamily P a w l (mellinZeroExtend f x))
      (posOrthant M) := by
  have hs := QED.DimReg.integrableOn_list_sum (s := posOrthant M)
    (f := fun t x => ∑ α ∈ t.Q.support, mellinSliceTerm P a l f ν t α x)
    (powTerms P a w) (fun t ht =>
      integrable_finsetSum _ (fun α hα =>
        integrableOn_mellinSliceTerm P a l f ν t α (hcv t ht α hα)))
  exact hs.congr_fun (fun _ hx => (mellinWeight_powFamily_slice P a w l f ν hx).symm)
    (measurableSet_posOrthant M)

/-- Integrating the restricted derivative gives the finite sum of LP integrals. -/
theorem integral_mellinWeight_powFamily_slice
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (w : List (Fin N)) (l : ℂ)
    (f : Fin M ↪ Fin N) (ν : Fin M → ℂ)
    (hcv : ∀ t ∈ powTerms P a w, ∀ α ∈ t.Q.support,
      LPConvergent (fun x => MvPolynomial.eval (mellinZeroExtend f x) P)
        (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j)) :
    (∫ x in posOrthant M, mellinWeightIter ν x * powFamily P a w l (mellinZeroExtend f x)) =
      ((powTerms P a w).map fun t => ∑ α ∈ t.Q.support,
        open Classical in
        if ∀ i ∉ Set.range f, α i = 0 then
          t.c l * (t.Q.coeff α : ℂ) *
            lpIntegral (fun y => MvPolynomial.eval (mellinZeroExtend f y) P)
              (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j)
        else 0).sum := by
  classical
  have ht (t : PowTerm N) (ht : t ∈ powTerms P a w) (α : Fin N →₀ ℕ)
      (hα : α ∈ t.Q.support) :
      IntegrableOn (mellinSliceTerm P a l f ν t α) (posOrthant M) :=
    integrableOn_mellinSliceTerm P a l f ν t α (hcv t ht α hα)
  rw [setIntegral_congr_fun (measurableSet_posOrthant _) (fun _ hx =>
    mellinWeight_powFamily_slice P a w l f ν hx)]
  rw [integral_list_sum _ (fun t h => integrable_finsetSum _ (ht t h))]
  refine congrArg List.sum (List.map_congr_left fun t ht' => ?_)
  rw [integral_finsetSum _ (ht t ht')]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : ∀ i ∉ Set.range f, α i = 0
  · simpa only [mellinSliceTerm, ite_eq_left h, lpIntegral] using
      (integral_const_mul (t.c l * (t.Q.coeff α : ℂ))
        (f := lpIntegrand (fun y => MvPolynomial.eval (mellinZeroExtend f y) P)
          (natShift ν fun i => α (f i)) (2 * a l + 2 * t.j))
        (μ := volume.restrict (posOrthant M)))
  · simp only [mellinSliceTerm, ite_eq_right h, integral_zero]

end QED.DimReg.ThreeLoop
