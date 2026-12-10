/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdWeights
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Grouping the last-photon residues at the common root

Every affine-logarithm weight has the same two Laurent coefficients at
the root of the numerator slope as the determinant-logarithm weight.
This is the algebraic cancellation needed to simplify the electron alphabet.
-/

public section

open Polynomial Set Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

private noncomputable def i1LastEdgeCleared (a q : ℝ × ℝ) : ℝ :=
  (a.2*q.1 + a.1*q.2)/(2*q.1^2)

private noncomputable def i1LastWeightCleared (a l q : ℝ × ℝ) (e : ℝ) : ℝ :=
  -a.2 * (l.2 / i1LastIntercept l q) + i1LastIntercept a q / 2 *
    (l.2 / i1LastIntercept l q)^2 + e*q.2^2/i1LastIntercept l q

private noncomputable def i1LastResidueRemainder (a l q : ℝ × ℝ) (e : ℝ) : ℝ :=
  (-a.1*(l.1/i1LastIntercept l q) + i1LastIntercept a q / 2 *
    (l.1/i1LastIntercept l q)^2)/q.1^2 + e/i1LastIntercept l q

private theorem i1LastWeightCleared_sub {a l q : ℝ × ℝ} (hn : q.1 ≠ 0)
    (hE : i1LastIntercept l q ≠ 0) (e : ℝ) :
    i1LastWeightCleared a l q e - i1LastEdgeCleared a q =
      q.2^2 * i1LastResidueRemainder a l q e := by
  unfold i1LastWeightCleared i1LastEdgeCleared i1LastResidueRemainder
  field_simp [hn, hE]
  unfold i1LastIntercept
  ring

private noncomputable def i1PoleClearedValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (P : ℝ[X]) (i : ι) (x : ℝ) : ℝ :=
  P.eval x / (i1PoleComplement r i).eval x

private theorem i1PoleComplement_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (i : ι) (x : ℝ) :
    (i1PoleComplement r i).eval x = ∏ j ∈ Finset.univ.erase i, (x-r j)^2 := by
  simp [i1PoleComplement, eval_prod]

private theorem hasDerivAt_i1PoleClearedValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hi : Function.Injective r) (P : ℝ[X]) (i : ι) :
    HasDerivAt (i1PoleClearedValue r P i) (i1SimplePole r P i) (r i) := by
  let Q := i1PoleComplement r i
  have hn : Q.eval (r i) ≠ 0 := by
    rw [i1PoleComplement_eval]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero 2 (sub_ne_zero_of_ne (hi.ne (Finset.mem_erase.mp hj).1.symm))
  have hd := (P.hasDerivAt (r i)).div (Q.hasDerivAt (r i)) hn
  refine hd.congr_deriv ?_
  unfold i1SimplePole i1DoublePole
  change _ = (P.derivative.eval (r i) - P.eval (r i) / Q.eval (r i) *
    Q.derivative.eval (r i))/Q.eval (r i)
  field_simp

private theorem i1PoleClearedValue_eq_of_sub {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {r : ι → ℝ} {s : κ → ℝ} (hr : Function.Injective r) (hs : Function.Injective s)
    (P Q : ℝ[X]) (i : ι) (j : κ) (he : r i = s j)
    (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f (r i))
    (h : ∀ᶠ x in 𝓝 (r i), i1PoleClearedValue r P i x - i1PoleClearedValue s Q j x =
      (x-r i)^2*f x) :
    i1SimplePole r P i = i1SimplePole s Q j ∧ i1DoublePole r P i = i1DoublePole s Q j := by
  have hv := h.self_of_nhds
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_eq_zero] at hv
  have hD₁ := hasDerivAt_i1PoleClearedValue hr P i
  have hD₂ := hasDerivAt_i1PoleClearedValue hs Q j
  rw [← he] at hD₂
  have hpow := (((hasDerivAt_id' (r i)).sub_const (r i)).pow 2).mul hf.hasDerivAt
  have hz : HasDerivAt (fun x => (x-r i)^2*f x) 0 (r i) := by
    convert hpow using 1
    simp
  have H := (hD₁.sub hD₂).unique (hz.congr_of_eventuallyEq h)
  exact ⟨sub_eq_zero.mp H, by simpa only [i1PoleClearedValue, i1DoublePole, he] using hv⟩

private def i1LastTablePair (y : Fin 8 → ℝ) (i j : Fin 14) (x : ℝ) : ℝ × ℝ :=
  (i1LastValue y i x, i1LastValue y j x)

private def i1LastLogPair (y : Fin 8 → ℝ) (j : Fin 4) (x : ℝ) : ℝ × ℝ :=
  i1LastTablePair y (![0,2,4,6] j) (i1LastRawIndex j) x

private theorem i1LastLogPair_intercept (y : Fin 8 → ℝ) (j : Fin 4) (x : ℝ) :
    i1LastIntercept (i1LastLogPair y j x) (i1LastTablePair y 8 9 x) =
      i1LastValue y (i1LastFactorIndex j).1 x * i1LastValue y (i1LastFactorIndex j).2 x := by
  simp only [i1LastLogPair, i1LastTablePair, i1LastValue, ← i1LastOriginal_update]
  let t := Function.update y 7 x
  fin_cases j
  · exact i1RawA_center_factor t
  · exact i1RawB_center_factor t
  · exact i1RawC_center_factor t
  · exact i1RawD_center_factor t

private theorem i1LastClearedEdge_eq (y : Fin 8 → ℝ) (x : ℝ)
    (h8 : (i1LastAffine y 8).2 ≠ 0) (h9 : (i1LastAffine y 9).2 ≠ 0) :
    (i1LastAffine y 9).2^2 * i1PoleClearedValue (i1LastEdgeRoot y) (i1LastEdgePoly y) 1 x =
      i1LastEdgeCleared (i1LastTablePair y 0 1 x) (i1LastTablePair y 8 9 x) := by
  have H8 : (i1LastAffine y 8).2 * (x-i1LastEdgeRoot y 0) = i1LastValue y 8 x :=
    i1LastValue_multiplier h8 x
  have HS : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [i1PoleClearedValue, i1PoleComplement_eval, HS, Finset.prod_singleton,
    i1LastEdgePoly, eval_mul, eval_add, eval_C, i1LastPoly_eval, i1LastEdgeCleared,
    i1LastTablePair]
  rw [← H8]
  have H (v m n t : ℝ) (hm : m ≠ 0) :
      m^2 * ((2*m^2*n^2)⁻¹*v/t^2) = v/(2*(n*t)^2) := by
    simp only [mul_pow, mul_inv, div_eq_mul_inv]
    calc
      _ = (m^2 * (m^2)⁻¹) * (v * (2⁻¹ * (n^2)⁻¹ * (t^2)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hm), one_mul]; ring
  exact H _ _ _ _ h9

private theorem i1LastClearedWeight_eq (y : Fin 8 → ℝ) (j : Fin 4) (x : ℝ)
    (h9 : (i1LastAffine y 9).2 ≠ 0)
    (hk : (i1LastAffine y (i1LastFactorIndex j).1).2 ≠ 0)
    (hl : (i1LastAffine y (i1LastFactorIndex j).2).2 ≠ 0)
    (Hk : x ≠ i1LastWeightRoot y j 1) (Hl : x ≠ i1LastWeightRoot y j 2) :
    (i1LastAffine y 9).2^2 *
        i1PoleClearedValue (i1LastWeightRoot y j) (i1LastWeightPoly y j) 0 x =
      i1LastWeightCleared (i1LastTablePair y 0 1 x)
        (i1LastLogPair y j x) (i1LastTablePair y 8 9 x) (i1LastExtra j) := by
  let k := (i1LastFactorIndex j).1
  let l := (i1LastFactorIndex j).2
  let r := i1LastWeightRoot y j
  have hrk : r 1 = -(i1LastAffine y k).1/(i1LastAffine y k).2 := by fin_cases j <;> rfl
  have hrl : r 2 = -(i1LastAffine y l).1/(i1LastAffine y l).2 := by fin_cases j <;> rfl
  have hk' : (i1LastAffine y k).2 * (x-r 1) = i1LastValue y k x := by
    rw [hrk]
    exact i1LastValue_multiplier hk x
  have hl' : (i1LastAffine y l).2 * (x-r 2) = i1LastValue y l x := by
    rw [hrl]
    exact i1LastValue_multiplier hl x
  have Hd : (i1LastAffine y k).2^2 * (i1LastAffine y l).2^2 *
      ((x-r 1)^2*(x-r 2)^2) = (i1LastValue y k x * i1LastValue y l x)^2 := by
    rw [← hk', ← hl']
    ring
  have hF : i1LastValue y k x * i1LastValue y l x ≠ 0 := by
    rw [← hk', ← hl']
    exact mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr Hk)) (mul_ne_zero hl (sub_ne_zero.mpr Hl))
  have HE : i1LastIntercept (i1LastTablePair y 0 1 x) (i1LastTablePair y 8 9 x) =
      i1LastValue y 10 x * i1LastValue y 11 x := i1LastLogPair_intercept y 0 x
  have S : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [i1PoleClearedValue, i1PoleComplement_eval, S, Finset.prod_insert h12, Finset.prod_singleton]
  rw [i1LastWeightCleared, i1LastLogPair_intercept, HE]
  unfold i1LastWeightPoly
  dsimp only
  simp only [eval_mul, eval_add, eval_C, eval_pow, i1LastPoly_eval, i1LastLogPair, i1LastTablePair]
  change ((i1LastAffine y 9).2)^2 * (((2*(i1LastAffine y 9).2^2 *
    (i1LastAffine y k).2^2 * (i1LastAffine y l).2^2)⁻¹ * _) /
    ((x-r 1)^2*(x-r 2)^2)) = _
  rw [show ∀ m k l p D : ℝ, m ≠ 0 → m^2 * (((2*m^2*k^2*l^2)⁻¹*p)/D) =
        p/(2*(k^2*l^2*D)) by
    intro m k l p D hm
    simp only [mul_inv, div_eq_mul_inv]
    calc
      _ = (m^2 * (m^2)⁻¹) * (p * (2⁻¹ * (k^2)⁻¹ * (l^2)⁻¹ * D⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hm), one_mul]; ring,
    Hd]
  · generalize i1LastValue y k x * i1LastValue y l x = F at hF ⊢
    field_simp [hF]
  · exact h9

/-- All four logarithmic weights have the two edge residues at their common root. -/
theorem i1Last_commonResidues {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) (j : Fin 4) :
    i1SimplePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) 0 =
      i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1 ∧
    i1DoublePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) 0 =
      i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1 := by
  let a := i1LastTablePair y 0 1
  let l := i1LastLogPair y j
  let q := i1LastTablePair y 8 9
  let r := i1LastWeightRoot y j
  let s := i1LastEdgeRoot y
  let k := (i1LastFactorIndex j).1
  let n := (i1LastFactorIndex j).2
  have he : r 0 = s 1 := rfl
  have hsl (i : Fin 14) (hh : i ≠ 5) : (i1LastAffine y i).2 ≠ 0 :=
    (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ hh).ne'
  have h8 := hsl 8 (by decide)
  have h9 := hsl 9 (by decide)
  have hk := hsl k (by fin_cases j <;> decide)
  have hn := hsl n (by fin_cases j <;> decide)
  have hr := i1LastWeightRoot_injective j hi
  have hs := i1LastEdgeRoot_injective hi
  have hrk : r 1 = -(i1LastAffine y k).1/(i1LastAffine y k).2 := by fin_cases j <;> rfl
  have hrn : r 2 = -(i1LastAffine y n).1/(i1LastAffine y n).2 := by fin_cases j <;> rfl
  have hq1 (x : ℝ) : (i1LastAffine y 8).2 * (x-s 0) = (q x).1 :=
    i1LastValue_multiplier h8 x
  have hq2 (x : ℝ) : (i1LastAffine y 9).2 * (x-r 0) = (q x).2 :=
    i1LastValue_multiplier h9 x
  have hk' (x : ℝ) : (i1LastAffine y k).2 * (x-r 1) = i1LastValue y k x := by
    rw [hrk]
    exact i1LastValue_multiplier hk x
  have hn' (x : ℝ) : (i1LastAffine y n).2 * (x-r 2) = i1LastValue y n x := by
    rw [hrn]
    exact i1LastValue_multiplier hn x
  have hqN (x : ℝ) (hx : x ≠ s 0) : (q x).1 ≠ 0 := by
    rw [← hq1]
    exact mul_ne_zero h8 (sub_ne_zero.mpr hx)
  have hEN (x : ℝ) (hx1 : x ≠ r 1) (hx2 : x ≠ r 2) : i1LastIntercept (l x) (q x) ≠ 0 := by
    rw [show i1LastIntercept (l x) (q x) = i1LastValue y k x * i1LastValue y n x from
      i1LastLogPair_intercept y j x, ← hk', ← hn']
    exact mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hx1)) (mul_ne_zero hn (sub_ne_zero.mpr hx2))
  have hrN : r 0 ≠ s 0 := he ▸ hs.ne (by decide : (1 : Fin 2) ≠ 0)
  have Hd : DifferentiableAt ℝ (fun x => i1LastResidueRemainder (a x) (l x) (q x)
      (i1LastExtra j)) (r 0) := by
    unfold i1LastResidueRemainder
    have HN := hqN (r 0) hrN
    have HE := hEN (r 0) (hr.ne (by decide : (0 : Fin 3) ≠ 1))
      (hr.ne (by decide : (0 : Fin 3) ≠ 2))
    simp only [a, l, q, i1LastLogPair, i1LastTablePair, i1LastValue, i1AffineAt,
      i1LastIntercept] at HN HE ⊢
    have HP := pow_ne_zero 2 HN
    fun_prop (disch := assumption)
  refine i1PoleClearedValue_eq_of_sub hr hs _ _ 0 1 he _ Hd ?_
  filter_upwards [eventually_ne_nhds hrN, eventually_ne_nhds (hr.ne (by decide : (0 : Fin 3) ≠ 1)),
    eventually_ne_nhds (hr.ne (by decide : (0 : Fin 3) ≠ 2))] with x hx hx1 hx2
  apply (mul_left_cancel₀ (pow_ne_zero 2 h9))
  rw [mul_sub, i1LastClearedWeight_eq y j x h9 hk hn hx1 hx2, i1LastClearedEdge_eq y x h8 h9]
  rw [i1LastWeightCleared_sub (hqN x hx) (hEN x hx1 hx2), ← hq2, mul_pow, mul_assoc]

end QED.ThreeLoopE
