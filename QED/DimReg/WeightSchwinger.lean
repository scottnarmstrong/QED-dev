/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.WeightLine
public import QED.DimReg.SchwingerDil
import QED.DimReg.ThreeLoopFaceConv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schwinger densities with real coefficients have values

The results of `QED.DimReg.FacetDil` and `QED.DimReg.SchwingerDil` for a family with positive real
coefficients. The polynomial is `G = U + Φ`, with `U` and `Φ` homogeneous of degrees `l` and
`l + 1`.

* `WeightFamily.hasVal_Jline`: the value of the Lee–Pomeransky integrand is `W.Jline n d 0`;
* `WeightFamily.Split.exists_hasVal`: for positive labels and irrational `d` the Schwinger density
  `∏ xᵢ ^ (nᵢ - 1) U ^ (-d/2) exp (-Φ/U)` has a value;
* `WeightFamily.Split.hasVal_schw`: the value is `Γ(d/2)/Γ(s) W.Jline n d 0` with
  `s = (l + 1) d/2 - Σ n`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-! ### Polynomials with real coefficients -/

/-- The polynomial with the exponents of `P` and the coefficients `c`. -/
noncomputable def wEval (c : List ℕ → ℝ) (P : NPoly) (x : Fin N → ℝ) : ℝ :=
  (P.map fun t => c t.1 * mono t.1 x).sum

theorem continuous_wEval (c : List ℕ → ℝ) (P : NPoly) :
    Continuous (wEval c P : (Fin N → ℝ) → ℝ) := by
  induction P with
  | nil => exact continuous_const
  | cons s P ih => exact (continuous_const.mul (continuous_mono s.1)).add ih

/-- A polynomial factor as a sum over shifted labels. -/
theorem monFn_wEval (n : Fin N → ℤ) (P : NPoly) (r : List ℕ → ℝ) (χ : (Fin N → ℝ) → ℝ)
    {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (P.map fun s => (r s.1 : ℂ) * monFn (shiftZ n s.1) χ x).sum =
      monFn n (fun x => wEval r P x * χ x) x := by
  induction P with
  | nil => simp [monFn, wEval]
  | cons s P ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [monFn, prod_shiftZ n s.1 hx, wEval, List.map_cons, List.sum_cons]
    push_cast
    ring

namespace WeightFamily

open FacetFamily (lineNu_at_zero lineD_at_zero)
open FacetFamily.Split (wt integrable_wt Good)

variable (W : WeightFamily N)

/-- `Σ (⟨μ, α⟩ - m) c_α x ^ α` for the exponents `α` of `P` and `u = (μ, -m)`. -/
noncomputable def wRow (u : List ℤ) (P : NPoly) (x : Fin N → ℝ) : ℝ :=
  wEval (fun a => rowNat N u a * W.c a) P x

theorem continuous_wRow (u : List ℤ) (P : NPoly) : Continuous (W.wRow u P) :=
  continuous_wEval (fun a => rowNat N u a * W.c a) P

/-- `t ^ (-m) P (t ^ μ x)` has the logarithmic derivative given by `wRow`. -/
theorem hasDerivAt_wRow (u : List ℤ) (P : NPoly) (x : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => t ^ u.getD N 0 * wEval W.c P (rowPt N u t x))
      (t⁻¹ * (t ^ u.getD N 0 * W.wRow u P (rowPt N u t x))) t := by
  have h1 : (fun t : ℝ => (P.map fun s => W.c s.1 * (t ^ rowNat N u s.1 * mono s.1 x)).sum) =ᶠ[
      nhds t] fun t => t ^ u.getD N 0 * wEval W.c P (rowPt N u t x) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [wEval, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [mul_left_comm (s ^ _), mono_rowPt u hs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1.symm
  have h2 : t⁻¹ * (t ^ u.getD N 0 * W.wRow u P (rowPt N u t x)) = (P.map fun s =>
      W.c s.1 * ((rowNat N u s.1 : ℝ) * t ^ (rowNat N u s.1 - 1) * mono s.1 x)).sum := by
    simp only [wRow, wEval, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [zpow_sub_one₀ ht.ne']
    linear_combination t⁻¹ * rowNat N u s.1 * W.c s.1 * mono_rowPt u ht s.1 x
  rw [h2]
  clear h1 h2
  induction P with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons s P ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (((hasDerivAt_zpow _ t (Or.inl ht.ne')).mul_const _).const_mul _).add ih

/-! ### Lee–Pomeransky integrands -/

theorem lpIntegrand_eq_monFn (n : Fin N → ℤ) (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    lpIntegrand W.g (fun i => (n i : ℂ)) d x = monFn n (fun x => W.g x ^ (-(d / 2))) x := by
  have h1 : ∀ i, (x i : ℂ) ^ ((n i : ℂ) - 1) = ((x i ^ (n i - 1) : ℝ) : ℂ) := fun i => by
    rw [show (n i : ℂ) - 1 = ((n i - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
    push_cast
    rfl
  have h2 : (W.g x : ℂ) ^ (-((d : ℂ) / 2)) = ((W.g x ^ (-(d / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (W.g_pos hx).le]
    push_cast
    rfl
  simp only [lpIntegrand, h1, h2, monFn]
  push_cast
  rfl

/-- **The continuation along a word is the value.** -/
theorem hasVal_cont {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ W.F.U) {n : Fin N → ℤ} {d : ℝ}
    (hr : W.F.NonRes (fun i => (n i : ℂ)) d)
    (hs : ∀ u ∈ W.F.U, 0 < (slack u (fun i => (n i : ℂ)) (d : ℂ)).re + L.count u) :
    HasVal (lpIntegrand W.g (fun i => (n i : ℂ)) d) (W.cont L (fun i => (n i : ℂ)) d) := by
  induction L generalizing n d with
  | nil => exact .of_integrableOn (W.lpConvergent <|
      W.F.lpConvergent_of_slack fun u hu => by simpa using hs u hu)
  | cons u L ih =>
    have huU := hL u List.mem_cons_self
    have hd2 : ((d : ℂ) + 2) = ((d + 2 : ℝ) : ℂ) := by push_cast; rfl
    have hterm : ∀ s ∈ W.F.G, HasVal (fun x => ((rowNat N u s.1 * W.c s.1 : ℝ) : ℂ) *
        lpIntegrand W.g (natShift (fun i => (n i : ℂ)) (expFn N s.1)) (d + 2) x)
        (((rowNat N u s.1 * W.c s.1 : ℝ) : ℂ) *
          W.cont L (natShift (fun i => (n i : ℂ)) (expFn N s.1)) (d + 2)) := fun s hsG => by
      by_cases h0 : rowNat N u s.1 = 0
      · simpa [h0] using HasVal.zero
      refine HasVal.const_mul _ ?_
      have hr' := hr.shift hsG
      have hs' : ∀ u' ∈ W.F.U, 0 < (slack u' (natShift (fun i => (n i : ℂ)) (expFn N s.1))
          ((d : ℂ) + 2)).re + L.count u' := fun u' hu' => by
        have h1 := hs u' hu'
        have h2 := W.F.valid u' hu' s hsG
        have h3 : (0 : ℝ) ≤ rowNat N u' s.1 := by exact_mod_cast h2
        rw [slack_shift, Complex.add_re, Complex.intCast_re]
        by_cases he : u = u'
        · subst he
          have h4 : (1 : ℝ) ≤ rowNat N u s.1 := by exact_mod_cast (by omega : 1 ≤ rowNat N u s.1)
          rw [List.count_cons_self] at h1
          push_cast at h1
          linarith
        · rw [List.count_cons_of_ne he] at h1
          linarith
      rw [natShift_cast, hd2] at hr' hs' ⊢
      exact ih (fun w hw => hL w (List.mem_cons_of_mem u hw)) hr' hs'
    have hsum := (HasVal.list_sum W.F.G hterm).const_mul (-((d : ℂ) / 2))
    have hσ : slackR u n d ≠ 0 := fun h => hr u huU 0 (by simp [slack_eq_ofReal, h])
    have hgc : ContinuousOn W.g (orth (Fin N)) := (continuous_wEval W.c W.F.G).continuousOn
    have hstep := hasVal_step u n d hσ (ψ := fun x => W.g x ^ (-(d / 2)))
      (ψ' := fun x => -(d / 2) * W.wRow u W.F.G x * W.g x ^ (-(d / 2) - 1))
      (((continuous_const.mul (W.continuous_wRow u W.F.G)).continuousOn).mul
        (hgc.rpow_const fun x hx => Or.inl (W.g_pos hx).ne'))
      (fun x hx t ht => ?_) (hsum.congr fun x hx => ?_)
    · convert hstep.congr fun x hx => (W.lpIntegrand_eq_monFn n d hx).symm using 1
      rw [cont, slack_eq_ofReal, shiftSum]
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    · have hy := W.g_pos (rowPt_mem (u := u) ht hx)
      have h1 := (W.hasDerivAt_wRow u W.F.G x ht).rpow_const (p := -(d / 2))
        (Or.inl (mul_pos (zpow_pos ht _) hy).ne')
      have h2 : ∀ (s : ℝ), 0 < s → ∀ q : ℝ, (s ^ u.getD N 0 * wEval W.c W.F.G (rowPt N u s x)) ^ q =
          s ^ ((u.getD N 0 : ℝ) * q) * W.g (rowPt N u s x) ^ q := fun s hs q => by
        rw [Real.rpow_mul hs.le, Real.rpow_intCast]
        exact Real.mul_rpow (zpow_pos hs _).le (W.g_pos (rowPt_mem hs hx)).le
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds ht] with s hs
        rw [h2 s hs, mul_neg]
      · rw [h2 t ht, mul_sub, mul_one, mul_neg, Real.rpow_sub ht, Real.rpow_intCast]
        have := (zpow_pos ht (u.getD N 0)).ne'
        field_simp
    · have h1 : -(d / 2) - 1 = -((d + 2) / 2) := by ring
      have h2 := monFn_wEval n W.F.G (fun a => rowNat N u a * W.c a)
        (fun x => W.g x ^ (-((d + 2) / 2))) hx
      simp only [natShift_cast, hd2, W.lpIntegrand_eq_monFn _ _ hx]
      rw [h2]
      simp only [monFn, wRow, h1]
      push_cast
      ring

/-- For positive labels and irrational dimensions the value is the one of the line. -/
theorem hasVal_Jline {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d) :
    HasVal (lpIntegrand W.g (fun i => (n i : ℂ)) d) (W.Jline n d 0) := by
  rw [Jline, lineNu_at_zero, lineD_at_zero]
  refine W.hasVal_cont (fun u hu => W.F.mem_of_mem_word hu) (W.F.nonRes_of_pos hn hd) fun u hu => ?_
  have h1 := W.F.le_lineK W.F.w W.F.h n d hu
  have h2 : (W.F.lineK W.F.w W.F.h n d : ℝ) ≤ (W.F.word (W.F.lineK W.F.w W.F.h n d)).count u :=
    Nat.cast_le.2 (W.F.le_count_word _ hu)
  have h3 := neg_abs_le (slack u (fun i => (n i : ℂ)) (d : ℂ)).re
  have h4 := abs_nonneg (rowSlope u W.F.w W.F.h : ℝ)
  linarith

/-! ### The split -/

/-- **The split `G = U + Φ` by degree** for a family with real coefficients. -/
structure Split (W : WeightFamily N) extends FacetFamily.Split W.F

namespace Split

variable {W : WeightFamily N} (S : W.Split)

/-- The first Symanzik polynomial. -/
noncomputable def evU (x : Fin N → ℝ) : ℝ := wEval W.c S.U x

/-- The second Symanzik polynomial. -/
noncomputable def evΦ (x : Fin N → ℝ) : ℝ := wEval W.c S.Φ x

/-- The factor `U ^ (-d/2) exp (-Φ/U)`. -/
noncomputable def psi (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  S.evU x ^ (-(d / 2)) * Real.exp (-(S.evΦ x / S.evU x))

/-- **The Schwinger density** `∏ xᵢ ^ (nᵢ - 1) U ^ (-d/2) exp (-Φ/U)`. -/
noncomputable def schw (n : Fin N → ℤ) (d : ℝ) (x : Fin N → ℝ) : ℂ :=
  (((∏ i, x i ^ (n i - 1)) * S.evU x ^ (-(d / 2)) *
    Real.exp (-(S.evΦ x / S.evU x)) : ℝ) : ℂ)

theorem schw_eq (n : Fin N → ℤ) (d : ℝ) : S.schw n d = monFn n (S.psi d) := by
  funext x
  simp only [schw, monFn, psi, mul_assoc]

theorem eval_G (x : Fin N → ℝ) : W.g x = S.evU x + S.evΦ x := by
  simp only [WeightFamily.g, evU, evΦ, wEval, (S.perm.map _).sum_eq, List.map_append,
    List.sum_append]

theorem U_pos {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 < S.evU x := by
  refine List.sum_pos _ (fun y hy => ?_) (by simpa using S.ne_nil)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact mul_pos (W.pos t (S.mem_G_of_U ht)) (mono_pos hx t.1)

theorem Φ_nonneg {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 ≤ S.evΦ x := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (W.pos t (S.mem_G_of_Φ ht)).le (mono_pos hx t.1).le

theorem continuousOn_psi (d : ℝ) : ContinuousOn (S.psi d) (orth (Fin N)) := by
  have hU := (continuous_wEval (N := N) W.c S.U).continuousOn (s := orth (Fin N))
  have hΦ := (continuous_wEval (N := N) W.c S.Φ).continuousOn (s := orth (Fin N))
  exact (hU.rpow_const fun x hx => Or.inl (S.U_pos hx).ne').mul
    (hΦ.div hU fun x hx => (S.U_pos hx).ne').neg.rexp

/-- The factor along a row. -/
theorem psi_rowPt (u : List ℤ) (d : ℝ) {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi d (rowPt N u t x) =
      (t ^ u.getD N 0 * S.evU (rowPt N u t x)) ^ (-(d / 2)) *
        Real.exp (-(t ^ u.getD N 0 * S.evΦ (rowPt N u t x) /
          (t ^ u.getD N 0 * S.evU (rowPt N u t x)))) := by
  rw [Real.mul_rpow (zpow_pos ht _).le (S.U_pos (rowPt_mem ht hx)).le, ← Real.rpow_intCast,
    ← Real.rpow_mul ht.le, mul_neg, mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne', psi,
    mul_assoc]

/-! ### The row of all ones -/

theorem eval_oneRow (P : NPoly) (k : ℕ) (hP : ∀ t ∈ P, ∑ i : Fin N, t.1.getD i 0 = S.l + k)
    {t : ℝ} (ht : 0 < t) (x : Fin N → ℝ) :
    t ^ S.oneRow.getD N 0 * wEval W.c P (rowPt N S.oneRow t x) = t ^ k * wEval W.c P x := by
  rw [wEval, wEval, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [mul_left_comm, mono_rowPt S.oneRow ht]
  have h : rowNat N S.oneRow s.1 = k := by
    have h1 : (∑ i : Fin N, (s.1.getD i 0 : ℤ)) = S.l + k := by exact_mod_cast hP s hs
    simp only [rowNat, S.oneRow_getD, S.oneRow_getD_last, one_mul, h1]
    ring
  rw [h, zpow_natCast, mul_left_comm]

/-- The dilations with all weights one. -/
theorem wt_dil_schw (n : Fin N → ℤ) (d : ℝ) {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    (wt (S.s n d) t : ℂ) * dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x =
      (((∏ i, x i ^ (n i - 1)) * S.evU x ^ (-(d / 2)) * (t ^ (d / 2 - 1) *
        Real.exp (-((1 + S.evΦ x / S.evU x) * t))) : ℝ) : ℂ) := by
  have h1 := dil_monFn S.oneRow n d (S.psi d) ht x
  have e1 : t ^ S.oneRow.getD N 0 * S.evU (rowPt N S.oneRow t x) = t ^ 0 * S.evU x :=
    S.eval_oneRow S.U 0 S.degU ht x
  have e2 : t ^ S.oneRow.getD N 0 * S.evΦ (rowPt N S.oneRow t x) = t ^ 1 * S.evΦ x :=
    S.eval_oneRow S.Φ 1 S.degΦ ht x
  rw [S.psi_rowPt _ d ht hx, e1, e2] at h1
  have h2 : wt (S.s n d) t = Real.exp (-t) * t ^ (d / 2 - 1) * t ^ (-slackR S.oneRow n d) := by
    rw [mul_assoc, ← Real.rpow_add ht, wt, mul_comm]
    congr 2
    simp only [FacetFamily.Split.s, slackR, S.Lp_eq, S.oneRow_getD, S.oneRow_getD_last]
    push_cast
    simp only [one_mul]
    ring
  rw [h2, Complex.ofReal_mul, mul_assoc, h1, ← Complex.ofReal_mul, Complex.ofReal_inj]
  have h3 : Real.exp (-((1 + S.evΦ x / S.evU x) * t)) =
      Real.exp (-t) * Real.exp (-(t ^ 1 * S.evΦ x / (t ^ 0 * S.evU x))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, pow_zero, one_mul]
  ring

theorem one_add_pos {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    0 < 1 + S.evΦ x / S.evU x := by
  have := div_nonneg (S.Φ_nonneg hx) (S.U_pos hx).le
  linarith

theorem integrableOn_wt_dil (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) : IntegrableOn (fun t => (wt (S.s n d) t : ℂ) *
      dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrable_wt (half_pos hd) (S.one_add_pos hx)).const_mul _).ofReal
    (fun _ ht => (S.wt_dil_schw n d ht hx).symm) measurableSet_Ioi

/-- The integral over the dilations gives the Lee–Pomeransky integrand. -/
theorem integral_wt_real (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    ∫ t in Ioi 0, (∏ i, x i ^ (n i - 1)) * S.evU x ^ (-(d / 2)) * (t ^ (d / 2 - 1) *
        Real.exp (-((1 + S.evΦ x / S.evU x) * t))) =
      Real.Gamma (d / 2) * ((∏ i, x i ^ (n i - 1)) * W.g x ^ (-(d / 2))) := by
  have hU := S.U_pos hx
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hd) (S.one_add_pos hx),
    S.eval_G, one_div, Real.inv_rpow (S.one_add_pos hx).le, ← Real.rpow_neg (S.one_add_pos hx).le,
    show S.evU x + S.evΦ x = S.evU x * (1 + S.evΦ x / S.evU x) by field_simp,
    Real.mul_rpow hU.le (S.one_add_pos hx).le]
  ring

/-! ### Lemma S -/

theorem integral_wt_dil (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    ∫ t in Ioi 0, (wt (S.s n d) t : ℂ) *
        dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x =
      (Real.Gamma (d / 2) : ℂ) * lpIntegrand W.g (fun i => (n i : ℂ)) d x := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => S.wt_dil_schw n d ht hx,
    integral_complex_ofReal, S.integral_wt_real n hd hx, W.lpIntegrand_eq_monFn n d hx, monFn,
    Complex.ofReal_mul]

/-- **Lemma S**, for one label. -/
theorem hasVal_lp {n : Fin N → ℤ} {d : ℝ} (hd : 0 < d) (hs : 0 < S.s n d) {v : ℂ}
    (h : HasVal (S.schw n d) v) : HasVal (lpIntegrand W.g (fun i => (n i : ℂ)) d)
      (Real.Gamma (S.s n d) / Real.Gamma (d / 2) * v) := by
  rw [schw_eq] at h
  have h1 : IntegrableOn (wt (S.s n d)) (Ioi 0) :=
    (integrable_wt hs one_pos).congr_fun (fun t _ => by simp only [wt, one_mul]) measurableSet_Ioi
  have h2 := (hasVal_avg _ h1 (continuousOn_monFn n (S.continuousOn_psi d))
    (fun x hx => S.integrableOn_wt_dil n hd hx) h).congr fun x hx => S.integral_wt_dil n hd hx
  have h3 : ∫ u in Ioi 0, wt (S.s n d) u = Real.Gamma (S.s n d) := by
    rw [Real.Gamma_eq_integral hs]
    simp only [wt, mul_comm]
  have hΓ : (Real.Gamma (d / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (half_pos hd)).ne'
  rw [h3] at h2
  convert h2.const_mul (Real.Gamma (d / 2) : ℂ)⁻¹ using 1
  · funext x
    rw [inv_mul_cancel_left₀ hΓ]
  · ring

/-! ### Membership -/

/-- The base case: if the Lee–Pomeransky integral converges, so does the Schwinger integral. -/
theorem integrableOn_schw {n : Fin N → ℤ} {d : ℝ} (hd : 0 < d)
    (h : LPConvergent W.g (fun i => (n i : ℂ)) d) :
    IntegrableOn (monFn n (S.psi d)) (orth (Fin N)) := by
  let μ : Fin N → ℤ := fun i => S.oneRow.getD i 0
  have hc := continuousOn_monFn n (S.continuousOn_psi d)
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin N → ℝ) => (wt (S.s n d) p.1 : ℂ) *
      dil μ p.1 (monFn n (S.psi d)) p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (orth (Fin N)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (continuousOn_dil_prod μ hc))
      (measurableSet_Ioi.prod measurableSet_orth)
    exact Complex.continuous_ofReal.comp_continuousOn ((continuousOn_fst.rpow_const
      fun p hp => Or.inl (mem_prod.1 hp).1.out.ne').mul continuousOn_fst.neg.rexp)
  have hF := (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
      ae_neBot.2 (by simp [Measure.restrict_eq_zero])
    have h1 := (hF.prod_right_ae.and (ae_restrict_mem measurableSet_Ioi)).exists
    obtain ⟨t, h2, ht⟩ := h1
    have hw : (wt (S.s n d) t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
    have h3 := integrableOn_dil μ (inv_pos.2 ht) (h2.const_mul (wt (S.s n d) t : ℂ)⁻¹)
    convert h3 using 1
    funext x
    simp only [dil, inv_mul_cancel_left₀ hw]
    have ht0 : t ≠ 0 := ht.out.ne'
    rw [← mul_assoc, Complex.ofReal_inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _
      (Complex.ofReal_ne_zero.2 ht0)), one_mul]
    congr 1
    funext i
    rw [inv_zpow, mul_inv_cancel_left₀ (zpow_ne_zero _ ht0)]
  · filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    exact S.integrableOn_wt_dil n hd hx
  · refine (h.norm.const_mul (Real.Gamma (d / 2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    have hp : 0 < ∏ i, x i ^ (n i - 1) := Finset.prod_pos fun i _ => zpow_pos (mem_orth.1 hx i) _
    rw [W.lpIntegrand_eq_monFn n d hx, monFn, Complex.norm_real, Real.norm_of_nonneg
      (mul_pos hp (Real.rpow_pos_of_pos (W.g_pos hx) _)).le, ← S.integral_wt_real n hd hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h1 := S.wt_dil_schw n d ht hx
    simp only [μ, h1, Complex.norm_real]
    exact (Real.norm_of_nonneg (mul_nonneg (mul_pos hp (Real.rpow_pos_of_pos (S.U_pos hx) _)).le
      (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).le)).symm

theorem psi_add_two (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    S.psi (d + 2) x = S.psi d x / S.evU x := by
  rw [psi, psi, show -((d + 2) / 2) = -(d / 2) - 1 by ring, Real.rpow_sub_one (S.U_pos hx).ne']
  ring

/-- The logarithmic derivative of `psi` along the row `u`. -/
noncomputable def psi' (u : List ℤ) (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  -(d / 2) * (W.wRow u S.U x * S.psi (d + 2) x) - W.wRow u S.Φ x * S.psi (d + 2) x +
    S.evΦ x * (W.wRow u S.U x * S.psi (d + 2 + 2) x)

theorem hasDerivAt_psi (u : List ℤ) (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) {t : ℝ}
    (ht : 0 < t) : HasDerivAt
      (fun t : ℝ => t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi d (rowPt N u t x))
      (t⁻¹ * (t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi' u d (rowPt N u t x))) t := by
  have hy := rowPt_mem (u := u) ht hx
  have hU := S.U_pos hy
  have hA := zpow_pos ht (u.getD N 0)
  have hE := (mul_pos hA hU).ne'
  have h1 : HasDerivAt (fun t => t ^ u.getD N 0 * S.evU (rowPt N u t x)) _ t :=
    W.hasDerivAt_wRow u S.U x ht
  have h1' : HasDerivAt (fun t => t ^ u.getD N 0 * S.evΦ (rowPt N u t x)) _ t :=
    W.hasDerivAt_wRow u S.Φ x ht
  have h2 := (h1.rpow_const (p := -(d / 2)) (Or.inl hE)).mul
    (h1'.div h1 hE).neg.exp
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact S.psi_rowPt u d hs hx
  · have h3 : t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi' u d (rowPt N u t x) =
        t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi d (rowPt N u t x) *
          (-(d / 2) * (W.wRow u S.U (rowPt N u t x) / S.evU (rowPt N u t x)) -
            W.wRow u S.Φ (rowPt N u t x) / S.evU (rowPt N u t x) +
            S.evΦ (rowPt N u t x) * W.wRow u S.U (rowPt N u t x) /
              S.evU (rowPt N u t x) ^ 2) := by
      rw [psi', S.psi_add_two (d + 2) hy, S.psi_add_two d hy]
      field_simp
    rw [h3, S.psi_rowPt u d ht hx, Real.rpow_sub_one hE]
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
    ring

/-- One step for a polynomial factor `wRow`. -/
theorem exists_wRow {u : List ℤ} {L : List (List ℤ)}
    (ih : ∀ {n : Fin N → ℤ} {d : ℝ}, Good W.F L n d → ∃ v, HasVal (monFn n (S.psi d)) v)
    {P : NPoly} (hP : ∀ t ∈ P, t ∈ W.F.G) {n : Fin N → ℤ} {d : ℝ} (h : Good W.F (u :: L) n d) :
    ∃ v, HasVal (monFn n fun x => W.wRow u P x * S.psi (d + 2) x) v := by
  have h1 : ∀ t : List ℕ × ℕ, ∃ v, t ∈ P → HasVal (fun x =>
      ((rowNat N u t.1 * W.c t.1 : ℝ) : ℂ) * monFn (shiftZ n t.1) (S.psi (d + 2)) x) v := fun t
      => by
    by_cases ht : t ∈ P
    · by_cases h0 : rowNat N u t.1 = 0
      · exact ⟨0, fun _ => by simpa [h0] using HasVal.zero⟩
      · obtain ⟨v, hv⟩ := ih ((h.shift (hP t ht)).2 h0)
        exact ⟨_, fun _ => hv.const_mul _⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose w hw using h1
  exact ⟨_, (HasVal.list_sum P hw).congr fun x hx =>
    monFn_wEval n P (fun a => rowNat N u a * W.c a) _ hx⟩

theorem getD_degRow (_ : W.Split) :
    (∀ i : Fin N, (rowOf N fun j => bif Nat.beq j N then (W.F.Lp : ℤ) else -1).getD i 0 = -1) ∧
      (rowOf N fun j => bif Nat.beq j N then (W.F.Lp : ℤ) else -1).getD N 0 = W.F.Lp := by
  have h1 := getD_rowOf (N := N) fun j => bif Nat.beq j N then (W.F.Lp : ℤ) else -1
  exact ⟨fun i => by simpa [Nat.beq_eq, i.2.ne] using h1 i.castSucc, by simpa using h1 (Fin.last N)⟩

/-- The slack of the degree row. -/
theorem slackR_degRow (n : Fin N → ℤ) (d : ℝ) :
    slackR (rowOf N fun j => bif Nat.beq j N then (W.F.Lp : ℤ) else -1) n d = S.s n d := by
  simp only [slackR, S.getD_degRow.1, S.getD_degRow.2, FacetFamily.Split.s]
  push_cast
  simp only [neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem exists_hasVal_word {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ W.F.U) {n : Fin N → ℤ} {d : ℝ}
    (h : Good W.F L n d) : ∃ v, HasVal (monFn n (S.psi d)) v := by
  induction L generalizing n d with
  | nil =>
    have hdeg := S.slackR_degRow n d
    have h1 := h.slack _ S.degRow
    have h2 : (0 : ℝ) ≤ ∑ i, (n i : ℝ) :=
      Finset.sum_nonneg fun i _ => by exact_mod_cast (zero_le_one.trans (h.pos i))
    have h3 : (0 : ℝ) < W.F.Lp := by rw [S.Lp_eq]; exact_mod_cast Nat.succ_pos _
    have hd : 0 < d := by
      rw [hdeg, FacetFamily.Split.s, List.count_nil] at h1
      by_contra h4
      have := mul_nonpos_of_nonneg_of_nonpos h3.le (by linarith : d / 2 ≤ 0)
      push_cast at h1
      linarith
    exact ⟨_, .of_integrableOn (S.integrableOn_schw hd
      (W.lpConvergent <| W.F.lpConvergent_of_slack fun u hu => by
        simpa [slack_eq_ofReal] using h.slack u hu))⟩
  | cons u L ih =>
    have ih' := fun {n : Fin N → ℤ} {d : ℝ} (h : Good W.F L n d) =>
      ih (fun w hw => hL w (List.mem_cons_of_mem u hw)) h
    obtain ⟨v₁, h₁⟩ := S.exists_wRow ih' (fun _ => S.mem_G_of_U) h
    obtain ⟨v₂, h₂⟩ := S.exists_wRow ih' (fun _ => S.mem_G_of_Φ) h
    have h3 : ∀ t : List ℕ × ℕ, ∃ v, t ∈ S.Φ → HasVal (fun x => (W.c t.1 : ℂ) *
        monFn (shiftZ n t.1) (fun x => W.wRow u S.U x * S.psi (d + 2 + 2) x) x) v := fun t => by
      by_cases ht : t ∈ S.Φ
      · obtain ⟨v, hv⟩ := S.exists_wRow ih' (fun _ => S.mem_G_of_U) (h.shift (S.mem_G_of_Φ ht)).1
        exact ⟨_, fun _ => hv.const_mul _⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose w hw using h3
    have h₃ := (HasVal.list_sum S.Φ hw).congr fun x hx => monFn_wEval n S.Φ W.c _ hx
    have hσ : slackR u n d ≠ 0 := fun h0 => h.nonRes u (hL u List.mem_cons_self) 0
      (by simp [slack_eq_ofReal, h0])
    refine ⟨_, hasVal_step u n d hσ (ψ' := S.psi' u d) ?_
      (fun x hx t ht => S.hasDerivAt_psi u d hx ht)
      ((((h₁.const_mul (-((d : ℂ) / 2))).add (h₂.const_mul (-1))).add h₃).congr fun x _ => ?_)⟩
    · have hr := fun P => (W.continuous_wRow (N := N) u P).continuousOn (s := orth (Fin N))
      exact ((continuousOn_const.mul ((hr _).mul (S.continuousOn_psi _))).sub
        ((hr _).mul (S.continuousOn_psi _))).add
          ((continuous_wEval W.c S.Φ).continuousOn.mul
            ((hr _).mul (S.continuousOn_psi _)))
    · simp only [monFn, psi', evΦ]
      push_cast
      ring

/-- **Membership**: for positive labels and irrational dimensions the density has a value. -/
theorem exists_hasVal {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d) :
    ∃ v, HasVal (S.schw n d) v := by
  rw [schw_eq]
  refine S.exists_hasVal_word (L := W.F.word (W.F.lineK W.F.w W.F.h n d))
    (fun u hu => W.F.mem_of_mem_word hu) ⟨hn, W.F.nonRes_of_pos hn hd,
      fun u hu => FacetFamily.Split.word_long n d hu⟩

/-- The value of the Schwinger density, where the integral over the dilations converges. -/
theorem hasVal_schw_pos {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d) (h0 : 0 < d)
    (hs : 0 < S.s n d) : HasVal (S.schw n d)
      (Real.Gamma (d / 2) / Real.Gamma (S.s n d) * W.Jline n d 0) := by
  obtain ⟨v, hv⟩ := S.exists_hasVal hn hd
  have h1 := (S.hasVal_lp h0 hs hv).unique (W.hasVal_Jline hn hd)
  have h2 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (half_pos h0)).ne'
  have h3 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hs).ne'
  convert hv using 1
  rw [← h1]
  field_simp

/-- **The value of the Schwinger density**, for all positive labels. -/
theorem hasVal_schw {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d) (h0 : 0 < d) :
    HasVal (S.schw n d) (Real.Gamma (d / 2) / Real.Gamma (S.s n d) * W.Jline n d 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-S.s n d)
  induction m generalizing n d with
  | zero => exact S.hasVal_schw_pos hn hd h0 (by push_cast at hm; linarith)
  | succ m ih =>
    set u : List ℤ := rowOf N fun j => bif Nat.beq j N then (W.F.Lp : ℤ) else -1
    have hs0 : S.s n d ≠ 0 := fun h => W.F.nonRes_of_pos hn hd u S.degRow 0 (by
      rw [slack_eq_ofReal, S.slackR_degRow, h]; simp)
    have hrow (t : List ℕ × ℕ) (k : ℕ) (ht : ∑ i : Fin N, t.1.getD i 0 = S.l + k) :
        rowNat N u t.1 = 1 - k := by
      have h1 : (∑ i : Fin N, (t.1.getD i 0 : ℤ)) = S.l + k := by exact_mod_cast ht
      simp only [rowNat, u, S.getD_degRow.1, S.getD_degRow.2]
      simp only [S.Lp_eq, neg_one_mul, Finset.sum_neg_distrib, h1]
      push_cast
      ring
    have hs1 (t : List ℕ × ℕ) (ht : t ∈ S.U) : S.s (shiftZ n t.1) (d + 2) = S.s n d + 1 := by
      have h1 : (∑ i : Fin N, (t.1.getD i 0 : ℝ)) = S.l := by exact_mod_cast S.degU t ht
      simp only [FacetFamily.Split.s, shiftZ, expFn, S.Lp_eq]
      push_cast
      rw [Finset.sum_add_distrib, h1]
      ring
    have h1 : HasVal (S.schw n d) (S.U.map fun t => (W.c t.1 : ℂ) *
        (Real.Gamma ((d + 2) / 2) / Real.Gamma (S.s n d + 1) *
          W.Jline (shiftZ n t.1) (d + 2 : ℝ) 0)).sum := by
      refine (HasVal.list_sum S.U (ρ := fun t x => (W.c t.1 : ℂ) *
        monFn (shiftZ n t.1) (S.psi (d + 2)) x) fun t ht => ?_).congr fun x hx => ?_
      · have h2 := ih (n := shiftZ n t.1) (d := d + 2)
          (fun i => (hn i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))
          (by push_cast; exact hd.add_two) (by linarith)
          (by rw [hs1 t ht]; push_cast at hm; linarith)
        rw [hs1 t ht, schw_eq] at h2
        exact h2.const_mul _
      · rw [monFn_wEval n S.U W.c _ hx, schw_eq, monFn, monFn]
        change ((_ * (S.evU x * S.psi (d + 2) x) : ℝ) : ℂ) = _
        rw [S.psi_add_two d hx, mul_div_cancel₀ _ (S.U_pos hx).ne']
    convert h1 using 1
    have h2 := W.slack_mul_Jline_zero u hn hd
    rw [slack_eq_ofReal, S.slackR_degRow, (S.perm.map _).sum_eq, List.map_append,
      List.sum_append] at h2
    have h3 : (S.Φ.map fun t => (rowNat N u t.1 : ℂ) * W.c t.1 *
        W.Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      simp [hrow t 1 (S.degΦ t ht)]
    have h4 : (S.U.map fun t => (rowNat N u t.1 : ℂ) * W.c t.1 *
        W.Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum =
          (S.U.map fun t => (W.c t.1 : ℂ) * W.Jline (shiftZ n t.1) (d + 2 : ℝ) 0).sum := by
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      rw [hrow t 0 (S.degU t ht)]
      push_cast
      rw [one_mul]
      rfl
    rw [h3, add_zero, h4] at h2
    have h5 : (S.U.map fun t => (W.c t.1 : ℂ) * (Real.Gamma ((d + 2) / 2) /
        Real.Gamma (S.s n d + 1) * W.Jline (shiftZ n t.1) (d + 2 : ℝ) 0)).sum =
        Real.Gamma ((d + 2) / 2) / Real.Gamma (S.s n d + 1) *
          (S.U.map fun t => (W.c t.1 : ℂ) * W.Jline (shiftZ n t.1) (d + 2 : ℝ) 0).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun t _ => mul_left_comm _ _ _)
    have h6 : (S.s n d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    rw [h5, show (d + 2) / 2 = d / 2 + 1 by ring, Real.Gamma_add_one (half_pos h0).ne',
      Real.Gamma_add_one hs0]
    generalize (S.U.map fun t => (W.c t.1 : ℂ) * W.Jline (shiftZ n t.1) (d + 2 : ℝ) 0).sum = T
      at h2 ⊢
    push_cast
    rw [eq_div_of_mul_eq h6 ((mul_comm _ _).trans h2)]
    simp only [div_eq_mul_inv, mul_inv]
    ring

end WeightFamily.Split

end QED.DimReg.LineCont
