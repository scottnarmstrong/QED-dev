/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.Basic
import QED.DimReg.OrthantFTC
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gamma-normalized integration by parts on the positive orthant

The integrability of the two Mellin integrands gives the boundary condition
through the coordinate FTC in `QED/DimReg/OrthantFTC.lean`.
-/

public section

open Complex MeasureTheory Set

namespace QED.DimReg.LPLift

/-- Raising one Mellin exponent transfers a negative coordinate derivative to the kernel. -/
theorem orthant_gamma_step {N : ℕ} (i : Fin N) {a : ℂ} (ha : 0 < a.re)
    {f f' : (Fin N → ℝ) → ℂ}
    (hd : ∀ x ∈ posOrthant N, HasDerivAt (fun t => f (Function.update x i t)) (f' x) (x i))
    (hf : IntegrableOn (fun x => (x i : ℂ) ^ (a - 1) * f x) (posOrthant N))
    (hf' : IntegrableOn (fun x => (x i : ℂ) ^ a * f' x) (posOrthant N)) :
    (Gamma a)⁻¹ * (∫ x in posOrthant N, (x i : ℂ) ^ (a - 1) * f x) =
    (Gamma (a + 1))⁻¹ * (∫ x in posOrthant N, (x i : ℂ) ^ a * (-f' x)) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hsum : ∫ x in posOrthant N,
      a * ((x i : ℂ) ^ (a - 1) * f x) + (x i : ℂ) ^ a * f' x = 0 := by
    refine integral_posOrthant_eq_zero_of_hasDerivAt i
      (φ := fun x => (x i : ℂ) ^ a * f x) (fun x hx => ?_) ((hf.const_mul a).add hf') ?_
    · have hxi : x i ≠ 0 := (mem_posOrthant.mp hx i).ne'
      simpa only [Function.update_self, Function.update_eq_self, Pi.mul_def, mul_assoc] using
        (hasDerivAt_ofReal_cpow_const hxi ha0).mul (hd x hx)
    · refine hf.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx
      have hxi : (x i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne'
      rw [real_smul, ofReal_inv, ← mul_assoc, ← cpow_neg_one, ← cpow_add _ _ hxi]
      rw [show -(1 : ℂ) + a = a - 1 by ring]
  rw [integral_add (hf.const_mul a) hf', integral_const_mul] at hsum
  simp_rw [mul_neg, integral_neg]
  rw [neg_eq_of_add_eq_zero_right ((add_comm _ _).trans hsum), Gamma_add_one _ ha0, mul_inv]
  calc
    _ = (Gamma a)⁻¹ * (a⁻¹ * (a * ∫ x in posOrthant N, (x i : ℂ) ^ (a - 1) * f x)) := by
      rw [inv_mul_cancel_left₀ ha0]
    _ = _ := by ring

private theorem orthant_prod_gamma_step {N : ℕ} (a : Fin N → ℂ) (i : Fin N)
    (ha : 0 < (a i).re) {f g : (Fin N → ℝ) → ℂ}
    (hd : ∀ x ∈ posOrthant N, HasDerivAt (fun t => f (Function.update x i t)) (-g x) (x i))
    (hf : IntegrableOn (fun x => (∏ j, (x j : ℂ) ^ (a j - 1)) * f x) (posOrthant N))
    (hg : IntegrableOn (fun x =>
      (∏ j, (x j : ℂ) ^ (Function.update a i (a i + 1) j - 1)) * g x) (posOrthant N)) :
    (∏ j, Gamma (a j))⁻¹ *
        (∫ x in posOrthant N, (∏ j, (x j : ℂ) ^ (a j - 1)) * f x) =
      (∏ j, Gamma (Function.update a i (a i + 1) j))⁻¹ *
        (∫ x in posOrthant N,
          (∏ j, (x j : ℂ) ^ (Function.update a i (a i + 1) j - 1)) * g x) := by
  classical
  let W (x : Fin N → ℝ) := ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ (a j - 1)
  have hw (x : Fin N → ℝ) (t : ℝ) : W (Function.update x i t) = W x := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hleft (x : Fin N → ℝ) :
      (∏ j, (x j : ℂ) ^ (a j - 1)) * f x = (x i : ℂ) ^ (a i - 1) * (W x * f x) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
  have hright (x : Fin N → ℝ) :
      (∏ j, (x j : ℂ) ^ (Function.update a i (a i + 1) j - 1)) * g x =
        (x i : ℂ) ^ a i * (W x * g x) := by
    have heq : (∏ j ∈ Finset.univ.erase i,
        (x j : ℂ) ^ (Function.update a i (a i + 1) j - 1)) = W x :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, add_sub_cancel_right, heq, mul_assoc]
  have hG : (∏ j ∈ Finset.univ.erase i, Gamma (Function.update a i (a i + 1) j)) =
      ∏ j ∈ Finset.univ.erase i, Gamma (a j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hleft] at hf ⊢
  simp_rw [hright] at hg ⊢
  have hedge := orthant_gamma_step i ha (f := fun x => W x * f x)
    (f' := fun x => -(W x * g x)) (fun x hx => by
      simpa only [hw, mul_neg] using (hd x hx).const_mul (W x))
    hf (by simpa only [mul_neg, Pi.neg_def] using hg.neg)
  simp only [neg_neg] at hedge
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Gamma (a j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => Gamma (Function.update a i (a i + 1) j)) (Finset.mem_univ i),
    hG, Function.update_self, mul_inv, mul_inv]
  simpa only [mul_left_comm, mul_assoc] using
    congrArg (fun z => (∏ j ∈ Finset.univ.erase i, Gamma (a j))⁻¹ * z) hedge

/-- Iterate the orthant step along a multi-index of negative coordinate derivatives. -/
theorem orthant_gamma_multi {N : ℕ} (a : Fin N → ℂ) (r : Fin N → ℕ)
    (ha : ∀ i, 0 < (a i).re) (D : (Fin N → ℕ) → (Fin N → ℝ) → ℂ)
    (hd : ∀ k (i : Fin N), k i < r i → k ≤ r →
      ∀ x ∈ posOrthant N, HasDerivAt (fun t => D k (Function.update x i t))
        (-D (Function.update k i (k i + 1)) x) (x i))
    (hint : ∀ k ≤ r, IntegrableOn
      (fun x => (∏ i, (x i : ℂ) ^ (a i + k i - 1)) * D k x) (posOrthant N)) :
    (∏ i, Gamma (a i))⁻¹ *
        (∫ x in posOrthant N, (∏ i, (x i : ℂ) ^ (a i - 1)) * D 0 x) =
      (∏ i, Gamma (a i + r i))⁻¹ *
        (∫ x in posOrthant N, (∏ i, (x i : ℂ) ^ (a i + r i - 1)) * D r x) := by
  classical
  let J (k : Fin N → ℕ) := (∏ i, Gamma (a i + k i))⁻¹ *
    (∫ x in posOrthant N, (∏ i, (x i : ℂ) ^ (a i + k i - 1)) * D k x)
  have hj : ∀ n : ℕ, ∀ k : Fin N → ℕ, (∑ i, k i) = n → k ≤ r → J 0 = J k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hkn hk
      by_cases hz : k = 0
      · rw [hz]
      have hsome : ∃ i, k i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      obtain ⟨i, hi⟩ := hsome
      let p := Function.update k i (k i - 1)
      have hp : p ≤ k := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [p]
        · simp [p, Function.update_of_ne hj]
      have hpi : p i + 1 = k i := by
        simpa [p] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
      have hupdate : Function.update p i (p i + 1) = k := by
        rw [hpi, show p = Function.update k i (k i - 1) from rfl, Function.update_idem]
        exact Function.update_eq_self _ _
      have hsum : (∑ j, p j) < n := by
        rw [← hkn]
        exact Finset.sum_lt_sum (fun j _ => hp j) ⟨i, Finset.mem_univ i, by omega⟩
      refine (ih _ hsum p rfl (hp.trans hk)).trans ?_
      let b (j : Fin N) : ℂ := a j + p j
      have hb : 0 < (b i).re := by
        change 0 < (a i + (p i : ℂ)).re
        rw [add_re, natCast_re]
        exact add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
      have hshift : Function.update b i (b i + 1) = fun j => a j + (k j : ℂ) := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          change a i + (p i : ℂ) + 1 = a i + (k i : ℂ)
          rw [add_assoc, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, hpi]
        · simp [b, p, Function.update_of_ne hj]
      have hpr : p i < r i := lt_of_lt_of_le (by omega : p i < k i) (hk i)
      have hdiff := hd p i hpr (hp.trans hk)
      rw [hupdate] at hdiff
      have hlast : IntegrableOn (fun x => (∏ j,
          (x j : ℂ) ^ (Function.update b i (b i + 1) j - 1)) * D k x)
          (posOrthant N) := by
        rw [hshift]
        exact hint k hk
      have hs := orthant_prod_gamma_step b i hb hdiff (hint p (hp.trans hk)) hlast
      rw [hshift] at hs
      exact hs
  simpa only [J, Pi.zero_apply, Nat.cast_zero, add_zero] using hj _ r rfl le_rfl

end QED.DimReg.LPLift
