/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFaceConv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Monomial beta-prime bounds for successive Mellin faces

At each integration the remaining polynomial and a term linear in the last
coordinate give a lower bound for the full polynomial. The latter term has
a monomial coefficient in the remaining coordinates. Its beta-prime integral
shifts the remaining exponents by multiples of the last exponent.
-/

public section

open Complex MeasureTheory Set

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

private noncomputable def orthWeight (μ : Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ i, x i ^ (μ i - 1)

private def orthMono (β : Fin N → ℕ) (x : Fin N → ℝ) : ℝ := ∏ i, x i ^ β i

private theorem orthMono_pos (β : Fin N → ℕ) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    0 < orthMono β x := Finset.prod_pos fun i _ => pow_pos (mem_posOrthant.mp hx i) _

private theorem orthWeight_sub (μ : Fin N → ℝ) (β : Fin N → ℕ) (u : ℝ)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    orthWeight (fun i => μ i - u * β i) x = orthWeight μ x * (orthMono β x) ^ (-u) := by
  have he (i : Fin N) :
      x i ^ (μ i - u * β i - 1) = x i ^ (μ i - 1) * (x i ^ β i) ^ (-u) := by
    have hp := mem_posOrthant.mp hx i
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  simp only [orthWeight, orthMono, he, Finset.prod_mul_distrib]
  rw [Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (mem_posOrthant.mp hx i).le _) _]

private noncomputable def orthScale (G : (Fin N → ℝ) → ℝ) (β : Fin N → ℕ)
    (x : Fin N → ℝ) : ℝ := orthMono β x / G x

private noncomputable def orthMajorant (G : (Fin N → ℝ) → ℝ) (β : Fin N → ℕ)
    (μ : Fin N → ℝ) (u σ : ℝ) (x : Fin (N + 1) → ℝ) : ℂ :=
  ((3 ^ σ * orthWeight μ (Fin.init x) * G (Fin.init x) ^ (-σ) : ℝ) : ℂ) *
    betaPrimeIntegrand u 1 (orthScale G β (Fin.init x)) (x (Fin.last N))

private theorem integrableOn_orthMajorant (G : (Fin N → ℝ) → ℝ) (β : Fin N → ℕ)
    (hG : Measurable G) (hp : ∀ x ∈ posOrthant N, 0 < G x)
    {μ : Fin N → ℝ} {u σ : ℝ} (hu : 0 < u)
    (h : IntegrableOn (fun x => orthWeight (fun i => μ i - u * β i) x * G x ^ (-(σ - u)))
      (posOrthant N)) :
    IntegrableOn (orthMajorant G β μ u σ) (posOrthant (N + 1)) := by
  have hm : Measurable (orthMajorant G β μ u σ) := by
    unfold orthMajorant orthWeight orthScale orthMono betaPrimeIntegrand Fin.init
    fun_prop
  have hc : ∀ w ∈ posOrthant N, 0 < orthScale G β w :=
    fun w hw => div_pos (orthMono_pos _ hw) (hp w hw)
  rw [integrableOn_posOrthant_snoc]
  refine integrableOn_prod_betaPrime (measurableSet_posOrthant N) (a := (u : ℂ)) (b := 1)
    (by simpa using hu) (by simp) (hm.comp (measurable_snoc_swap N)).aestronglyMeasurable
    (A := fun w => ((3 ^ σ * orthWeight μ w * G w ^ (-σ) : ℝ) : ℂ))
    (c := orthScale G β) hc
    (fun t _ w _ => by simp only [orthMajorant, Fin.init_snoc, Fin.snoc_last]) ?_
  refine IntegrableOn.congr_fun ((h.const_mul (3 ^ σ)).ofReal) (fun x hx => ?_)
    (measurableSet_posOrthant N)
  have he : ((orthScale G β x : ℝ) : ℂ) ^ (-(u : ℂ)) =
      ((orthScale G β x ^ (-u) : ℝ) : ℂ) := by
    rw [ofReal_cpow (hc x hx).le]
    push_cast
    rfl
  rw [he, ← ofReal_mul]
  congr 1
  rw [orthWeight_sub μ β u hx, orthScale, Real.div_rpow (orthMono_pos _ hx).le (hp _ hx).le,
    show -(σ - u) = -σ - (-u) by ring, Real.rpow_sub (hp _ hx)]
  change _ = (_ : ℝ) * _
  ring

/-- Integrate one positive coordinate by a beta-prime majorant. The lower bound consists of
the face function and a term linear in the last coordinate. -/
theorem integrableOn_of_linear_face
    (G : (Fin N → ℝ) → ℝ) (H : (Fin (N + 1) → ℝ) → ℝ) (β : Fin N → ℕ)
    (hG : Measurable G) (hH : Measurable H) (hGp : ∀ x ∈ posOrthant N, 0 < G x)
    (hA : ∀ x ∈ posOrthant (N + 1),
      G (Fin.init x) + (∏ i, Fin.init x i ^ β i) * x (Fin.last N) ≤ 3 * H x)
    {μ : Fin (N + 1) → ℝ} {σ : ℝ} (hu : 0 < μ (Fin.last N)) (hσ : μ (Fin.last N) + 1 ≤ σ)
    (h : IntegrableOn (fun x : Fin N → ℝ =>
      (∏ i, x i ^ (μ i.castSucc - μ (Fin.last N) * β i - 1)) *
        G x ^ (-(σ - μ (Fin.last N)))) (posOrthant N)) :
    IntegrableOn (fun x => (∏ i, x i ^ (μ i - 1)) * H x ^ (-σ)) (posOrthant (N + 1)) := by
  let u := μ (Fin.last N)
  have hM := (integrableOn_orthMajorant G β hG hGp
    (μ := Fin.init μ) (σ := σ) hu h).norm
  refine hM.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_posOrthant _) fun x hx => ?_)
  · exact (by fun_prop : Measurable fun x : Fin (N + 1) → ℝ =>
      (∏ i, x i ^ (μ i - 1)) * H x ^ (-σ)).aestronglyMeasurable
  have hxp := mem_posOrthant.mp hx
  have hr := init_mem_posOrthant hx
  have hP := hGp _ hr
  have hB := orthMono_pos β hr
  have ht := hxp (Fin.last N)
  have hb : G (Fin.init x) + orthMono β (Fin.init x) * x (Fin.last N) ≤ 3 * H x :=
    hA x hx
  have hQ : 0 < H x := by linarith [mul_nonneg hB.le ht.le]
  have hw : 0 ≤ orthWeight (Fin.init μ) (Fin.init x) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.mp hr i).le _
  have he : orthScale G β (Fin.init x) * x (Fin.last N) =
      orthMono β (Fin.init x) * x (Fin.last N) / G (Fin.init x) := by
    unfold orthScale
    ring
  have hk := rpow_neg_le_three hP (mul_nonneg hB.le ht.le) (C := 0) le_rfl
    (by rw [add_zero]; exact hb) (p := u + 1) (q := 0) (by linarith [hu]) le_rfl
    (by simpa only [add_zero, u] using hσ)
  rw [neg_zero, Real.rpow_zero, mul_one, ← he] at hk
  have hscale : 0 < orthScale G β (Fin.init x) := div_pos hB hP
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (hxp i).le _) (Real.rpow_nonneg hQ.le _)), orthMajorant, norm_mul,
    norm_betaPrimeIntegrand _ _ hscale ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Fin.prod_univ_castSucc]
  simp only [ofReal_re, one_re]
  change orthWeight (Fin.init μ) (Fin.init x) * x (Fin.last N) ^ (u - 1) * H x ^ (-σ) ≤ _
  calc
    _ ≤ orthWeight (Fin.init μ) (Fin.init x) * x (Fin.last N) ^ (u - 1) * _ :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg hw (Real.rpow_nonneg ht.le _))
    _ = _ := by ring

end QED.DimReg.ThreeLoop
