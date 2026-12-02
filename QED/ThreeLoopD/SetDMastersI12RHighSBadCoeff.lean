/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: arithmetic of normalized Taylor coefficients

The factorial normalization turns the iterated product rule into a
finite convolution. The formulas also cover the affine quotients and
exponentials of the scale kernels.
-/

public section

open Complex Filter
open scoped Topology

namespace QED.ThreeLoopD

/-- A Taylor derivative divided by its factorial. -/
@[expose] noncomputable def i12HSBadCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem i12HSBadCoeff_zero (f : ℂ → ℂ) : i12HSBadCoeff f 0 = f 0 := by
  simp [i12HSBadCoeff]

theorem i12HSBadCoeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    i12HSBadCoeff (fun e => f e + g e) n = i12HSBadCoeff f n + i12HSBadCoeff g n := by
  rw [i12HSBadCoeff, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]
  rfl

theorem i12HSBadCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    i12HSBadCoeff (fun e => f e - g e) n = i12HSBadCoeff f n - i12HSBadCoeff g n := by
  rw [i12HSBadCoeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]
  rfl

theorem i12HSBadCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    i12HSBadCoeff (fun e => f e * g e) n =
      ∑ i ∈ Finset.range (n + 1), i12HSBadCoeff f i * i12HSBadCoeff g (n - i) := by
  unfold i12HSBadCoeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hn : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have h₀ (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp [h₀]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * he

theorem i12HSBadCoeff_const_mul (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (fun e => c * f e) n = c * i12HSBadCoeff f n := by
  rw [i12HSBadCoeff, iteratedDeriv_const_mul_field, i12HSBadCoeff]
  ring

theorem i12HSBadCoeff_const (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (fun _ => c) n = if n = 0 then c else 0 := by
  cases n <;> simp [i12HSBadCoeff, iteratedDeriv_const]

theorem i12HSBadCoeff_exp (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (fun e => exp (c * e)) n = c ^ n / (n.factorial : ℂ) := by
  unfold i12HSBadCoeff
  rw [iteratedDeriv_cexp_const_mul]
  simp

theorem i12HSBadCoeff_pow (m j : ℕ) :
    i12HSBadCoeff (fun e : ℂ => e ^ m) j = if j = m then 1 else 0 := by
  rw [i12HSBadCoeff, iteratedDeriv_fun_pow_zero]
  split
  · rename_i h
    subst m
    exact div_self (by exact_mod_cast j.factorial_ne_zero)
  · simp only [Nat.cast_zero, zero_div]

theorem i12HSBadCoeff_id_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    i12HSBadCoeff (fun e => e * f e) (n + 1) = i12HSBadCoeff f n := by
  have hi : AnalyticAt ℂ (fun e : ℂ => e) 0 := analyticAt_id
  have hI (j : ℕ) : i12HSBadCoeff (fun e : ℂ => e) j = if j = 1 then 1 else 0 := by
    simpa only [pow_one] using i12HSBadCoeff_pow 1 j
  rw [i12HSBadCoeff_mul hi hf]
  simp_rw [hI]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem i12HSBadCoeff_poly (a : ℕ → ℂ) {m j : ℕ} (hj : j < m) :
    i12HSBadCoeff (fun e => ∑ i ∈ Finset.range m, a i * e ^ i) j = a j := by
  unfold i12HSBadCoeff
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop), Finset.sum_div]
  change ∑ i ∈ Finset.range m, i12HSBadCoeff (fun e => a i * e ^ i) j = a j
  simp_rw [i12HSBadCoeff_const_mul, i12HSBadCoeff_pow]
  simp [Finset.mem_range.mpr hj]

theorem i12HSBadCoeff_high_remainder {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {m j : ℕ} (hj : j < m) :
    i12HSBadCoeff (fun e => e ^ m * g e) j = 0 := by
  have hp : AnalyticAt ℂ (fun e : ℂ => e ^ m) 0 := by fun_prop
  rw [i12HSBadCoeff_mul hp hg]
  apply Finset.sum_eq_zero
  intro i hi
  have hn : i ≠ m := by rw [Finset.mem_range] at hi; omega
  simp [i12HSBadCoeff_pow, hn]

theorem i12HSBadCoeff_eq_of_expansion {f g : ℂ → ℂ} {a : ℕ → ℂ} {m j : ℕ}
    (hg : AnalyticAt ℂ g 0) (hj : j < m)
    (he : f =ᶠ[𝓝 0] fun e => (∑ i ∈ Finset.range m, a i * e ^ i) + e ^ m * g e) :
    i12HSBadCoeff f j = a j := by
  have hp : AnalyticAt ℂ (fun e => ∑ i ∈ Finset.range m, a i * e ^ i) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => by fun_prop
  have hq : AnalyticAt ℂ (fun e => e ^ m * g e) 0 := by fun_prop
  have heq : i12HSBadCoeff f j =
      i12HSBadCoeff (fun e => (∑ i ∈ Finset.range m, a i * e ^ i) + e ^ m * g e) j :=
    congrArg (· / (j.factorial : ℂ)) (he.iteratedDeriv_eq j)
  rw [heq, i12HSBadCoeff_add hp hq, i12HSBadCoeff_poly a hj,
    i12HSBadCoeff_high_remainder hg hj, add_zero]

end QED.ThreeLoopD
