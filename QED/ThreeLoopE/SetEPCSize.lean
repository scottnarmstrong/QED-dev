/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCLine
public import QED.ThreeLoopE.SetEPCPert
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sizes of the factors of a density in a chart, and their relative changes

This file is independent of the family. `PRel N H z z' s` says that `z` and `z'` have at most the
size `s` and that their difference has at most the size `N * H * s`; this relation is stable under
products. It is proved for the variables of the numerator (`pt_le`, `pt_rel`), for the power of the
determinant (`cpow_rel`) and for the exponential (`exp_rel`). The size of a monomial of the
numerator depends only on its degrees along the chords (`prod_sz`).
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

/-! ### Relative differences -/

/-- `z` and `z'` have the size `s` and differ by `N * H * s`. -/
structure PRel (N H : ℝ) (z z' : ℂ) (s : ℝ) : Prop where
  l : ‖z‖ ≤ s
  r : ‖z'‖ ≤ s
  d : ‖z - z'‖ ≤ N * H * s

namespace PRel

variable {N N' H s t : ℝ} {z z' w w' : ℂ}

theorem one (H : ℝ) : PRel 0 H 1 1 1 := ⟨by simp, by simp, by simp⟩

theorem mul (h : PRel N H z z' s) (k : PRel N' H w w' t) :
    PRel (N + N') H (z * w) (z' * w') (s * t) := by
  have s0 := (norm_nonneg _).trans h.l
  have t0 := (norm_nonneg _).trans k.l
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_mul h.l k.l (norm_nonneg _) s0
  · rw [norm_mul]; exact mul_le_mul h.r k.r (norm_nonneg _) s0
  · have e : z * w - z' * w' = (z - z') * w + z' * (w - w') := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul h.d k.l (norm_nonneg _) ((norm_nonneg _).trans h.d)
    have h2 := mul_le_mul h.r k.d (norm_nonneg _) s0
    linarith

theorem pow (h : PRel N H z z' s) (n : ℕ) : PRel (n * N) H (z ^ n) (z' ^ n) (s ^ n) := by
  induction n with
  | zero => simpa using one H
  | succ n ih =>
    have := ih.mul h
    simp only [pow_succ]
    convert this using 1; push_cast; ring

theorem prod {ι : Type*} (S : Finset ι) {f f' : ι → ℂ} {σ n : ι → ℝ}
    (h : ∀ i ∈ S, PRel (n i) H (f i) (f' i) (σ i)) :
    PRel (∑ i ∈ S, n i) H (∏ i ∈ S, f i) (∏ i ∈ S, f' i) (∏ i ∈ S, σ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one H
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end PRel

/-! ### The power of the determinant -/

theorem cpow_norm {u : ℝ} (hu : 0 < u) (d : ℂ) : ‖(u : ℂ) ^ (-d / 2)‖ = u ^ (-d.re / 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; congr 1; simp

theorem re_bounds {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) : |(d.re - 4) / 2| ≤ 1 / 100 := by
  have h := (Complex.abs_re_le_norm (d - 4)).trans hd
  simp only [Complex.sub_re, Complex.re_ofNat] at h
  rw [abs_div, abs_two]; linarith

private theorem rpow_neg_le {c t p : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : c ≤ t) (h0 : 0 ≤ p)
    (hp : p ≤ 4) : t ^ (-p) ≤ c⁻¹ ^ 4 := by
  calc t ^ (-p) ≤ c ^ (-p) := Real.rpow_le_rpow_of_nonpos hc ht (by linarith)
    _ = c⁻¹ ^ p := by rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le]
    _ ≤ c⁻¹ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hc).2 hc1) hp
    _ = _ := by exact_mod_cast Real.rpow_natCast c⁻¹ 4

theorem cpow_le {c u b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 < b) (hu : c * b ≤ u) {d : ℂ}
    (hd : ‖d - 4‖ ≤ 1 / 50) : ‖(u : ℂ) ^ (-d / 2)‖ ≤ 5 * c⁻¹ ^ 4 * b ^ (-d.re / 2) := by
  have hu0 : 0 < u := (mul_pos hc hb).trans_le hu
  have r := abs_le.1 (re_bounds hd)
  rw [cpow_norm hu0]
  have e : u = b * (u / b) := by field_simp
  have h1 : c ≤ u / b := by rwa [le_div_iff₀ hb]
  rw [e, Real.mul_rpow hb.le (hc.le.trans h1), mul_comm]
  have h2 := rpow_neg_le hc hc1 h1 (p := d.re / 2) (by linarith) (by linarith)
  rw [← neg_div] at h2
  have h3 : 0 ≤ c⁻¹ ^ 4 := by positivity
  gcongr; linarith

/-- **The relative change of the power of the determinant.** -/
theorem cpow_rel {c u u' b D H : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 < b) (hu : c * b ≤ u)
    (hu' : c * b ≤ u') (hD : |u - u'| ≤ D * H * b) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    PRel D H ((u : ℂ) ^ (-d / 2)) ((u' : ℂ) ^ (-d / 2)) (5 * c⁻¹ ^ 4 * b ^ (-d.re / 2)) := by
  refine ⟨cpow_le hc hc1 hb hu hd, cpow_le hc hc1 hb hu' hd, ?_⟩
  have r := abs_le.1 (re_bounds hd)
  have t1 : c ≤ u / b := by rwa [le_div_iff₀ hb]
  have t2 : c ≤ u' / b := by rwa [le_div_iff₀ hb]
  have e : ∀ u : ℝ, c ≤ u / b → (u : ℂ) ^ (-d / 2) = (b : ℂ) ^ (-d / 2) *
      ((u / b : ℝ) : ℂ) ^ (-d / 2) := fun u h => by
    rw [← Complex.mul_cpow_ofReal_nonneg hb.le (hc.le.trans h), ← Complex.ofReal_mul]
    congr 2; field_simp
  have nd : ‖-d / 2‖ ≤ 5 := by
    have : ‖d‖ ≤ 1 / 50 + 4 := by
      calc ‖d‖ = ‖(d - 4) + 4‖ := by congr 1; ring
        _ ≤ ‖d - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_ofNat]; linarith
    rw [norm_div, norm_neg, Complex.norm_ofNat]; linarith
  have key := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (t : ℂ) ^ (-d / 2)) (f' := fun t : ℝ => (-d / 2) * (t : ℂ) ^ (-d / 2 - 1))
    (C := 5 * c⁻¹ ^ 4) (fun t ht => ?_) (fun t ht => ?_) t2 t1
  · rw [e u t1, e u' t2, ← mul_sub, norm_mul, cpow_norm hb]
    have h1 : ‖u / b - u' / b‖ ≤ D * H := by
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact hD
    have h2 : 0 ≤ 5 * c⁻¹ ^ 4 := by positivity
    have h3 : 0 ≤ b ^ (-d.re / 2) := Real.rpow_nonneg hb.le _
    calc _ ≤ b ^ (-d.re / 2) * (5 * c⁻¹ ^ 4 * (D * H)) := by
          gcongr; exact key.trans (mul_le_mul_of_nonneg_left h1 h2)
      _ = _ := by ring
  · have ht0 : 0 < t := hc.trans_le ht
    exact (hasDerivAt_ofReal_cpow_const ht0.ne' (by
      intro h
      have := congrArg Complex.re h
      simp at this; rw [this] at r; norm_num at r)).hasDerivWithinAt
  · have ht0 : 0 < t := hc.trans_le ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h2 := rpow_neg_le hc hc1 ht (p := d.re / 2 + 1) (by linarith) (by linarith)
    have e : (-d / 2 - 1).re = -(d.re / 2 + 1) := by simp; ring
    rw [e]
    gcongr

/-! ### The exponential -/

/-- **The relative change of the exponential.** -/
theorem exp_rel {E E' C w H : ℝ} (hC : 0 ≤ C) (hw : w ≤ 1) (hwH : w ≤ H) (hE : |E - E'| ≤ C * w) :
    PRel C H (Real.exp (-E) : ℂ) (Real.exp (-E') : ℂ) (Real.exp C * Real.exp (-E)) := by
  have h := abs_le.1 hE
  have w0 : 0 ≤ C * w := (abs_nonneg _).trans hE
  have h1 : C * w ≤ C := mul_le_of_le_one_right hC hw
  have e0 := Real.exp_pos (-E)
  have e1 : Real.exp (-E') ≤ Real.exp C * Real.exp (-E) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-E) ≤ Real.exp C * Real.exp (-E) :=
    le_mul_of_one_le_left e0.le (Real.one_le_exp hC)
  have n : ∀ x : ℝ, ‖(Real.exp x : ℂ)‖ = Real.exp x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨by rw [n]; exact e2, by rw [n]; exact e1, ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (b := C * w * (Real.exp C * Real.exp (-E))) ?_ (by gcongr)
  rw [abs_le]
  have a1 : (-E + E') * Real.exp (-E') ≤ Real.exp (-E) - Real.exp (-E') := by
    have := Real.add_one_le_exp (-E + E')
    have h3 : Real.exp (-E) = Real.exp (-E + E') * Real.exp (-E') := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]; nlinarith [Real.exp_pos (-E')]
  have a2 : (-E' + E) * Real.exp (-E) ≤ Real.exp (-E') - Real.exp (-E) := by
    have := Real.add_one_le_exp (-E' + E)
    have h3 : Real.exp (-E') = Real.exp (-E' + E) * Real.exp (-E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]; nlinarith [Real.exp_pos (-E)]
  constructor
  · have : -(C * w) * Real.exp (-E') ≤ (-E + E') * Real.exp (-E') := by gcongr; linarith
    nlinarith
  · have : -(C * w) * Real.exp (-E) ≤ (-E' + E) * Real.exp (-E) := by gcongr; linarith
    nlinarith

/-! ### The size of a monomial -/

/-- The size of the variables, for the logarithms `x` of the chords. -/
@[expose] noncomputable def pSz (x : Fin 3 → ℝ) : Fin 10 → ℝ :=
  gTen (fun r => Real.exp (-(max (x r) 0 / 2))) (fun r q => Real.exp (-((x r + x q) / 2))) 1

/-- The number of covariances along the momentum `r`. -/
@[expose] def pG (m : Fin 10 →₀ ℕ) : Fin 3 → ℕ :=
  ![2 * m 3 + m 4 + m 5, m 4 + 2 * m 6 + m 7, m 5 + m 7 + 2 * m 8]

/-- The number of means along the momentum `r`. -/
@[expose] def pS (m : Fin 10 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, m 2]

theorem prod_sz (x : Fin 3 → ℝ) (m : Fin 10 →₀ ℕ) : ∏ i, pSz x i ^ m i =
    Real.exp (-(1 / 2 * ∑ r, ((pG m r : ℝ) * x r + pS m r * max (x r) 0))) := by
  have e : ∀ i, pSz x i = Real.exp (gTen (fun r => -(max (x r) 0 / 2))
      (fun r q => -((x r + x q) / 2)) 0 i) := fun i => by
    fin_cases i <;> simp [pSz, gTen]
  simp only [e, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  simp [Fin.sum_univ_succ, gTen, pG, pS]
  ring

theorem pSz_nonneg (x : Fin 3 → ℝ) (i : Fin 10) : 0 ≤ pSz x i := by
  fin_cases i <;> simp [pSz, gTen] <;> positivity

/-- The constant in the size of the variables. -/
@[expose] def pD (K : ℝ) : ℝ := 10 * (1 + pK K) * (1 + K) + pC K

section Vars

variable {K : ℝ} {a x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} {V : Fin 3 → ℝ}
  (hx : ∀ r, a r = Real.exp (x r))

private theorem exp_half (r q : ℝ) :
    Real.exp (-((r + q) / 2)) ^ 2 * (Real.exp r * Real.exp q) = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring

omit hx in
theorem PMat.pD_ge (h : PMat K a M) : pK K + 3 * (pK K * K) + K + 5 ≤ pD K ∧ 0 ≤ pC K := by
  have hK := h.K_pos; have hP := h.pK_nonneg
  have : 0 ≤ pC K := by unfold pC; positivity
  refine ⟨?_, this⟩
  unfold pD; nlinarith [mul_nonneg hP hK.le]

include hx

/-- The size of a covariance. -/
theorem PMat.cov_le (h : PMat K a M) (r q : Fin 3) :
    |pInv M r q| ≤ pK K * Real.exp (-((x r + x q) / 2)) := by
  have hP := h.pK_nonneg
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := mul_le_mul (h.inv_le r q) (h.inv_le' r q)
    (mul_nonneg (abs_nonneg _) (h.pos q).le) hP
  rw [hx r, hx q] at h1
  have e := exp_half (x r) (x q)
  have p : 0 < Real.exp (x r) * Real.exp (x q) := by positivity
  refine le_of_mul_le_mul_right ?_ p
  calc _ = |pInv M r q| * Real.exp (x r) * (|pInv M r q| * Real.exp (x q)) := by ring
    _ ≤ pK K * pK K := h1
    _ = pK K ^ 2 * (Real.exp (-((x r + x q) / 2)) ^ 2 * (Real.exp (x r) * Real.exp (x q))) := by
      rw [e]; ring
    _ = _ := by ring

/-- The size of a mean. -/
theorem PMat.mean_size (h : PMat K a M) (hV : ∀ q, |V q| ≤ K * a q) {E : ℝ} (hE : 0 ≤ E)
    (hF : ∑ q, V q * pMean M V q ≤ E) (r : Fin 3) :
    |pMean M V r| ≤ (3 * (pK K * K) + K) * (1 + E) * Real.exp (-(max (x r) 0 / 2)) := by
  have hK := h.K_pos; have hP := h.pK_nonneg; have hK1 := h.one_le
  rcases le_total (x r) 0 with h0 | h0
  · rw [max_eq_right h0]
    simp only [zero_div, neg_zero, Real.exp_zero, mul_one]
    refine (h.mean_le hV r).trans ?_
    have : 0 ≤ (3 * (pK K * K) + K) * E := by positivity
    linarith
  · rw [max_eq_left h0]
    refine le_trans (b := K * (1 + E) * Real.exp (-(x r / 2))) ?_ (by gcongr; nlinarith)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 := (h.mean_sq V r).trans (mul_le_mul_of_nonneg_left hF hK.le)
    rw [hx r] at h1
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (x r))
    have e : Real.exp (x r) * Real.exp (-(x r / 2)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    rw [sq_abs]
    calc _ ≤ K * E := h1
      _ ≤ (K * (1 + E)) ^ 2 := by
        have : K * E ≤ K * (1 + E) := by gcongr; linarith
        have h2 : 1 ≤ K * (1 + E) := by nlinarith
        nlinarith
      _ = (K * (1 + E)) ^ 2 * (Real.exp (x r) * Real.exp (-(x r / 2)) ^ 2) := by rw [e, mul_one]
      _ = _ := by ring

end Vars

private theorem ten_forall {p : Fin 10 → Prop} (h0 : ∀ r : Fin 3, p (![0, 1, 2] r))
    (h1 : ∀ r q : Fin 3, p ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q))
    (h2 : p 9) : ∀ i, p i := fun i => by
  fin_cases i
  exacts [h0 0, h0 1, h0 2, h1 0 0, h1 0 1, h1 0 2, h1 1 1, h1 1 2, h1 2 2, h2]

section Point

variable {L L' : Fin 9 → Fin 3 → ℤ} {e e' : Fin 9 → ℤ} {β : Fin 9 → ℝ} {K : ℝ} {a x : Fin 3 → ℝ}

theorem gPt_s (d : ℂ) (r : Fin 3) :
    gPt L e d β (![0, 1, 2] r) = (pMean (gMat L β) (gVec L e β) r : ℂ) := by
  rw [← gS_eq]; fin_cases r <;> rfl

theorem gPt_c (d : ℂ) (h : PMat K a (gMat L β)) (r q : Fin 3) : gPt L e d β
    ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q) =
      ((pInv (gMat L β) r q / 2 : ℝ) : ℂ) := by
  have s := h.inv_symm
  fin_cases r <;> fin_cases q <;> simp [gPt, gC_eq] <;> rw [s]

theorem pSz_s (x : Fin 3 → ℝ) (r : Fin 3) :
    pSz x (![0, 1, 2] r) = Real.exp (-(max (x r) 0 / 2)) := by
  fin_cases r <;> rfl

theorem pSz_c (x : Fin 3 → ℝ) (r q : Fin 3) :
    pSz x ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q) =
      Real.exp (-((x r + x q) / 2)) := by
  fin_cases r <;> fin_cases q <;> simp [pSz, gTen, add_comm] <;> ring

theorem norm_dim {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) : ‖d‖ ≤ 5 := by
  calc ‖d‖ = ‖(d - 4) + 4‖ := by congr 1; ring
    _ ≤ ‖d - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
    _ ≤ 5 := by rw [Complex.norm_ofNat]; linarith

/-- **The size of the variables of the numerator.** -/
theorem pt_le (hx : ∀ r, a r = Real.exp (x r)) (h : PMat K a (gMat L β))
    (hV : ∀ q, |gVec L e β q| ≤ K * a q) {E : ℝ} (hE : 0 ≤ E) (hF : gF L e β / gU L β ≤ E)
    {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) (i : Fin 10) :
    ‖gPt L e d β i‖ ≤ 2 * pD K * (1 + E) * pSz x i := by
  have hK := h.K_pos; have hP := h.pK_nonneg
  obtain ⟨hD, hC⟩ := h.pD_ge
  have hPK := mul_nonneg hP hK.le
  have D0 : 0 ≤ pD K := by linarith
  rw [gF_div] at hF
  refine ten_forall (p := fun i => ‖gPt L e d β i‖ ≤ 2 * pD K * (1 + E) * pSz x i)
    (fun r => ?_) (fun r q => ?_) ?_ i
  · rw [gPt_s, pSz_s, Complex.norm_real, Real.norm_eq_abs]
    refine (h.mean_size hx hV hE hF r).trans ?_
    gcongr; linarith
  · rw [gPt_c d h, pSz_c, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have := h.cov_le hx r q
    refine le_trans (b := pK K * Real.exp (-((x r + x q) / 2))) (by
      have := abs_nonneg (pInv (gMat L β) r q); linarith) ?_
    gcongr
    nlinarith
  · have : gPt L e d β 9 = d := rfl
    rw [this, show pSz x 9 = 1 from rfl]
    refine (norm_dim hd).trans ?_
    nlinarith

/-- **The relative change of the variables** when a block is decoupled, except for the means along
the block. `gap` is the length of the gain. -/
theorem pt_rel (hx : ∀ r, a r = Real.exp (x r)) {ai ao : ℝ} {I O : Fin 3 → Bool}
    (h : PPair K ai ao a (gMat L β) (gMat L' β) (gVec L e β) (gVec L' e' β) I O) {E gap : ℝ}
    (hE : 0 ≤ E) (hF : gF L e β / gU L β ≤ E) (hF' : gF L' e' β / gU L' β ≤ E) (hg : 0 ≤ gap)
    (hG : ai / ao ≤ Real.exp (-gap)) (h0 : ∀ r, x r ≤ x 0) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    (∀ r, I r = false → PRel 1 (Real.exp (max (x 0) 0 / 8 - gap / 4)) (gPt L e d β (![0, 1, 2] r))
      (gPt L' e' d β (![0, 1, 2] r)) (2 * pD K * (1 + E) * pSz x (![0, 1, 2] r))) ∧
    (∀ r q, PRel 1 (Real.exp (max (x 0) 0 / 8 - gap / 4))
      (gPt L e d β ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q))
      (gPt L' e' d β ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q))
      (2 * pD K * (1 + E) *
        pSz x ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q))) ∧
    PRel 1 (Real.exp (max (x 0) 0 / 8 - gap / 4)) (gPt L e d β 9) (gPt L' e' d β 9)
      (2 * pD K * (1 + E) * pSz x 9) := by
  have hK := h.m.K_pos; have hP := h.m.pK_nonneg
  obtain ⟨hD, hC⟩ := h.m.pD_ge
  have hPK := mul_nonneg hP hK.le
  have D0 : 0 ≤ pD K := by linarith
  have DC : pC K ≤ pD K := by unfold pD; have : 0 ≤ 10 * (1 + pK K) * (1 + K) := by positivity
                              linarith
  have l := pt_le hx h.m h.V_le hE hF hd
  have l' := pt_le hx h.m' h.V'_le hE hF' hd
  have m0 : 0 ≤ max (x 0) 0 := le_max_right _ _
  have dG : 0 ≤ ai / ao := div_nonneg h.ai_pos.le h.ao_pos.le
  refine ⟨fun r hr => ⟨l _, l' _, ?_⟩, fun r q => ⟨l _, l' _, ?_⟩, ⟨l _, l' _, ?_⟩⟩
  · have b1 : |pMean (gMat L β) (gVec L e β) r - pMean (gMat L' β) (gVec L' e' β) r| ≤
        pD K * (1 + E) * Real.exp (-gap) := (h.mean_sub hr).trans (by
      have : pC K ≤ pD K * (1 + E) := by nlinarith
      gcongr)
    have b2 : |pMean (gMat L β) (gVec L e β) r - pMean (gMat L' β) (gVec L' e' β) r| ≤
        2 * pD K * (1 + E) * Real.exp (-(max (x r) 0 / 2)) := by
      rw [gF_div] at hF hF'
      have c1 := h.m.mean_size hx h.V_le hE hF r
      have c2 := h.m'.mean_size hx h.V'_le hE hF' r
      refine (abs_sub _ _).trans ((add_le_add c1 c2).trans ?_)
      have : (3 * (pK K * K) + K) * (1 + E) * Real.exp (-(max (x r) 0 / 2)) ≤
          pD K * (1 + E) * Real.exp (-(max (x r) 0 / 2)) := by gcongr; linarith
      linarith
    rw [gPt_s, gPt_s, pSz_s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
    generalize |pMean (gMat L β) (gVec L e β) r - pMean (gMat L' β) (gVec L' e' β) r| = z at *
    have mr : max (x r) 0 ≤ max (x 0) 0 := max_le_max (h0 r) le_rfl
    have hc : 0 ≤ pD K * (1 + E) := by positivity
    rcases le_total z 0 with hz | hz
    · exact hz.trans (by positivity)
    refine le_of_pow_le_pow_left₀ (n := 4) (by simp) (by positivity) ?_
    calc z ^ 4 = z * z ^ 3 := by ring
      _ ≤ pD K * (1 + E) * Real.exp (-gap) *
          (2 * pD K * (1 + E) * Real.exp (-(max (x r) 0 / 2))) ^ 3 := by gcongr
      _ = 8 * (pD K * (1 + E)) ^ 4 * Real.exp (-gap + 3 * -(max (x r) 0 / 2)) := by
        rw [Real.exp_add, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]; ring
      _ ≤ 16 * (pD K * (1 + E)) ^ 4 *
          Real.exp (4 * (max (x 0) 0 / 8 - gap / 4) + 4 * -(max (x r) 0 / 2)) := by
        have h4 : 0 ≤ (pD K * (1 + E)) ^ 4 := by positivity
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (by positivity)
      _ = _ := by
        rw [Real.exp_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_nat_mul]; push_cast; ring
  · rw [gPt_c d h.m, gPt_c d h.m', pSz_c, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, one_mul, ← sub_div, abs_div, abs_two]
    have b := h.inv_sub r q
    have sq : ∀ t : ℝ, √(Real.exp t) = Real.exp (t / 2) := fun t => (Real.exp_half t).symm
    have b1 : √(ai / ao) ≤ Real.exp (-gap / 2) := by
      rw [← sq]; exact Real.sqrt_le_sqrt hG
    rw [hx r, hx q, sq, sq, ← Real.exp_add] at b
    have b2 := b.trans (mul_le_mul_of_nonneg_left b1 hC)
    have b3 : |pInv (gMat L β) r q - pInv (gMat L' β) r q| ≤
        pC K * Real.exp (-gap / 2) * Real.exp (-((x r + x q) / 2)) := by
      rw [show -((x r + x q) / 2) = -(x r / 2 + x q / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _)]
      exact b2
    have b4 : Real.exp (-gap / 2) ≤ Real.exp (max (x 0) 0 / 8 - gap / 4) :=
      Real.exp_le_exp.2 (by linarith)
    refine le_trans (b := pC K * Real.exp (-gap / 2) * Real.exp (-((x r + x q) / 2))) (by
      have := abs_nonneg (pInv (gMat L β) r q - pInv (gMat L' β) r q); linarith) ?_
    have : pC K ≤ 2 * pD K * (1 + E) := by nlinarith
    calc _ ≤ 2 * pD K * (1 + E) * Real.exp (max (x 0) 0 / 8 - gap / 4) *
          Real.exp (-((x r + x q) / 2)) := by gcongr
      _ = _ := by ring
  · have : gPt L e d β 9 - gPt L' e' d β 9 = 0 := sub_self d
    rw [this, norm_zero]
    have := pSz_nonneg x 9
    positivity

end Point

end QED.ThreeLoopE.SetEPC
