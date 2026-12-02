/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinBounds
public import QED.DimReg.Convergence
import Mathlib.Analysis.MeanInequalities

/-!
# Convergence on an active face

Weighted monomial averages supply bounds on the orthant boxes. A positive
margin in these bounds allows fixed changes to the Mellin exponents and the
dimension without changing the line of convergence.
-/

public section

open Complex Filter MeasureTheory Set
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

/-- A convex combination of exponent vectors gives a monomial lower bound. -/
theorem rpow_monomial_le_of_weighted_exponents {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (α : ι → Fin N → ℕ) {x : Fin N → ℝ} (hx : x ∈ posOrthant N)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1) {G : ℝ}
    (hG : ∀ j ∈ s, (∏ i, x i ^ α j i) ≤ G) :
    (∏ i, x i ^ (∑ j ∈ s, w j * α j i)) ≤ G := by
  have hp := mem_posOrthant.mp hx
  let z (j : ι) := ∏ i, x i ^ α j i
  have hz (j : ι) : 0 ≤ z j := Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _
  calc
    _ = ∏ j ∈ s, z j ^ w j := by
      simp only [Real.rpow_sum_of_pos (hp _) _ _, Finset.prod_comm (s := Finset.univ)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hp i).le _) _]
      exact Finset.prod_congr rfl fun i _ => by
        rw [mul_comm, Real.rpow_natCast_mul (hp i).le]
    _ ≤ ∑ j ∈ s, w j * z j :=
      Real.geom_mean_le_arith_mean_weighted s w z hw hs fun j _ => hz j
    _ ≤ ∑ j ∈ s, w j * G :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG j hj) (hw j hj)
    _ = G := by rw [← Finset.sum_mul, hs, one_mul]

/-- Eventual convergence of a real Mellin integrand along a line lying strictly
between the monomial lower bounds in the large and small coordinate boxes. -/
theorem eventually_integrableOn_of_box_monomial
    (G : (Fin N → ℝ) → ℝ) (hG : Measurable G) (v : Fin N → ℝ) (h : ℝ)
    (hh : 0 < h) (a : Finset (Fin N) → Fin N → ℝ)
    (hbound : ∀ T, ∀ x ∈ box T ∩ posOrthant N, (∏ i, x i ^ a T i) ≤ G x)
    (hsmall : ∀ T i, i ∉ T → h * a T i < v i)
    (hlarge : ∀ T i, i ∈ T → v i < h * a T i)
    (b : Fin N → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + v i * l.re - 1)) * G x ^ (-(c + h * l.re)))
      (posOrthant N) := by
  classical
  have hpos : ∀ᶠ l in atRe, 0 ≤ c + h * l.re := by
    filter_upwards [eventually_re_gt (-c / h)] with l hl
    have := (div_lt_iff₀ hh).mp hl
    linarith
  have hsign (T : Finset (Fin N)) (i : Fin N) :
      ∀ᶠ l in atRe, if i ∈ T then
        b i + v i * l.re < (c + h * l.re) * a T i
      else (c + h * l.re) * a T i < b i + v i * l.re := by
    split_ifs with hi
    · have hp : 0 < h * a T i - v i := sub_pos.mpr (hlarge T i hi)
      filter_upwards [eventually_re_gt ((b i - c * a T i) / (h * a T i - v i))] with l hl
      nlinarith only [(div_lt_iff₀ hp).mp hl]
    · have hp : 0 < v i - h * a T i := sub_pos.mpr (hsmall T i hi)
      filter_upwards [eventually_re_gt ((c * a T i - b i) / (v i - h * a T i))] with l hl
      nlinarith only [(div_lt_iff₀ hp).mp hl]
  filter_upwards [hpos, eventually_all.2 fun T => eventually_all.2 (hsign T)] with l hl hs
  let e (T : Finset (Fin N)) (i : Fin N) := b i + v i * l.re - 1 - (c + h * l.re) * a T i
  refine integrableOn_posOrthant_of_box_bound
    (by fun_prop : Measurable (fun x : Fin N → ℝ =>
      (∏ i, x i ^ (b i + v i * l.re - 1)) * G x ^ (-(c + h * l.re)))).aestronglyMeasurable
    (fun _ => 1) e ?_ ?_ ?_
  · intro T i hi
    have := ite_eq_right hi ▸ hs T i
    dsimp only [e]
    linarith
  · intro T i hi
    have := ite_eq_left hi ▸ hs T i
    dsimp only [e]
    linarith
  · intro T x hx
    have hp := mem_posOrthant.mp hx.2
    have hmono : 0 < ∏ i, x i ^ a T i := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp i) _
    have hGpos := hmono.trans_le (hbound T x hx)
    have hw : 0 ≤ ∏ i, x i ^ (b i + v i * l.re - 1) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hp i).le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (Real.rpow_nonneg hGpos.le _)), one_mul]
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hmono (hbound T x hx) (neg_nonpos.mpr hl)) hw).trans_eq ?_
    rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (hp i).le _) _,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hp i).le, ← Real.rpow_add (hp i)]
    congr 1
    unfold e
    ring

end QED.DimReg.ThreeLoop
