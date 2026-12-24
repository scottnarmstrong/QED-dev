/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilAvg
public import QED.DimReg.FacetLine
import QED.DimReg.ThreeLoopFaceConv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The continuation along facets is the value from dilations

* `FacetFamily.hasVal_cont`: the Lee–Pomeransky integrand at an integer label and a real dimension
  has the value `F.cont L`, for every word `L` of rows that is long enough;
* `FacetFamily.hasVal_Jline`: for positive labels and irrational dimensions the value is
  `F.Jline n d 0`.

`hasVal_step` is the common step for `∏ xᵢ ^ (nᵢ - 1) ψ(x)` along a row `(μ, -m)`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-! ### Polynomials along a row -/

/-- The dilation of a point along the row `u`. -/
noncomputable def rowPt (N : ℕ) (u : List ℤ) (t : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => t ^ u.getD i 0 * x i

/-- `Σ (⟨μ, α⟩ - m) c_α x ^ α` for `P = Σ c_α x ^ α` and `u = (μ, -m)`. -/
noncomputable def rowSum (N : ℕ) (u : List ℤ) (P : NPoly) (x : Fin N → ℝ) : ℝ :=
  (P.map fun s => ((rowNat N u s.1 * s.2 : ℤ) : ℝ) * mono s.1 x).sum

theorem rowPt_mem {u : List ℤ} {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    rowPt N u t x ∈ orth (Fin N) :=
  (scale_mem_orth (fun i : Fin N => u.getD i 0) ht).2 hx

theorem mono_rowPt (u : List ℤ) {t : ℝ} (ht : 0 < t) (a : List ℕ) (x : Fin N → ℝ) :
    t ^ u.getD N 0 * mono a (rowPt N u t x) = t ^ rowNat N u a * mono a x := by
  have h : ∀ i : Fin N, (t ^ u.getD i 0 * x i) ^ a.getD i 0 =
      t ^ (u.getD i 0 * (a.getD i 0 : ℤ)) * x i ^ a.getD i 0 := fun i => by
    rw [mul_pow, zpow_mul, zpow_natCast]
  simp only [mono, rowPt, h, Finset.prod_mul_distrib, prod_zpow_eq ht.ne', rowNat,
    zpow_add₀ ht.ne']
  ring

/-- `t ^ (-m) P (t ^ μ x)` has the logarithmic derivative given by `rowSum`. -/
theorem hasDerivAt_rowPt (u : List ℤ) (P : NPoly) (x : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => t ^ u.getD N 0 * P.eval (rowPt N u t x))
      (t⁻¹ * (t ^ u.getD N 0 * rowSum N u P (rowPt N u t x))) t := by
  have h1 : (fun t : ℝ => (P.map fun s => (s.2 : ℝ) * (t ^ rowNat N u s.1 * mono s.1 x)).sum) =ᶠ[
      nhds t] fun t => t ^ u.getD N 0 * P.eval (rowPt N u t x) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [NPoly.eval, ← List.sum_map_mul_left, mul_left_comm _ (_ : ℝ) (mono _ _),
      mono_rowPt u hs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1.symm
  have h2 : t⁻¹ * (t ^ u.getD N 0 * rowSum N u P (rowPt N u t x)) = (P.map fun s =>
      (s.2 : ℝ) * ((rowNat N u s.1 : ℝ) * t ^ (rowNat N u s.1 - 1) * mono s.1 x)).sum := by
    simp only [rowSum, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [zpow_sub_one₀ ht.ne']
    push_cast
    linear_combination t⁻¹ * rowNat N u s.1 * s.2 * mono_rowPt u ht s.1 x
  rw [h2]
  clear h1 h2
  induction P with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons s P ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (((hasDerivAt_zpow _ t (Or.inl ht.ne')).mul_const _).const_mul _).add ih

theorem continuous_mono (a : List ℕ) : Continuous (mono a : (Fin N → ℝ) → ℝ) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

theorem continuous_rowSum (u : List ℤ) (P : NPoly) : Continuous (rowSum N u P) := by
  induction P with
  | nil => exact continuous_const
  | cons s P ih => exact (continuous_const.mul (continuous_mono s.1)).add ih

/-! ### The common step -/

/-- The function `∏ xᵢ ^ (nᵢ - 1) ψ(x)`. -/
noncomputable def monFn (n : Fin N → ℤ) (ψ : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℂ :=
  (((∏ i, x i ^ (n i - 1)) * ψ x : ℝ) : ℂ)

/-- The slack at integer labels and a real dimension. -/
noncomputable def slackR (u : List ℤ) (n : Fin N → ℤ) (d : ℝ) : ℝ :=
  ∑ i : Fin N, (u.getD i 0 : ℝ) * n i + (u.getD N 0 : ℝ) * (d / 2)

theorem slack_eq_ofReal (u : List ℤ) (n : Fin N → ℤ) (d : ℝ) :
    slack u (fun i => (n i : ℂ)) (d : ℂ) = (slackR u n d : ℂ) := by
  simp [slack, slackR]

theorem dil_monFn (u : List ℤ) (n : Fin N → ℤ) (d : ℝ) (ψ : (Fin N → ℝ) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : Fin N → ℝ) :
    ((t ^ (-slackR u n d) : ℝ) : ℂ) * dil (fun i : Fin N => u.getD i 0) t (monFn n ψ) x =
      (((∏ i, x i ^ (n i - 1)) *
        (t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * ψ (rowPt N u t x)) : ℝ) : ℂ) := by
  have h1 : t ^ (-slackR u n d) * (t ^ (∑ i : Fin N, u.getD i 0) *
      ∏ i : Fin N, t ^ (u.getD i 0 * (n i - 1))) = t ^ (-((u.getD N 0 : ℝ) * (d / 2))) := by
    rw [prod_zpow_eq ht.ne', ← zpow_add₀ ht.ne', ← Finset.sum_add_distrib, ← Real.rpow_intCast,
      ← Real.rpow_add ht]
    congr 1
    simp only [slackR]
    push_cast
    simp only [mul_sub, mul_one, add_sub_cancel]
    ring
  simp only [dil, monFn]
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, ← h1]
  simp only [mul_zpow, Finset.prod_mul_distrib, zpow_mul]
  change _ * (_ * (_ * ψ (rowPt N u t x))) = _
  ring

theorem continuousOn_monFn (n : Fin N → ℤ) {ψ : (Fin N → ℝ) → ℝ}
    (h : ContinuousOn ψ (orth (Fin N))) : ContinuousOn (monFn n ψ) (orth (Fin N)) :=
  Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul (continuousOn_finsetProd _
    fun i _ => (continuous_apply i).continuousOn.zpow₀ _ fun _ hx =>
      Or.inl (mem_orth.1 hx i).ne') h)

/-- **The step along a row**: `ψ'` is the logarithmic derivative of `ψ` along the row, with the
weight of the dimension. -/
theorem hasVal_step (u : List ℤ) (n : Fin N → ℤ) (d : ℝ) (hσ : slackR u n d ≠ 0)
    {ψ ψ' : (Fin N → ℝ) → ℝ} (hc : ContinuousOn ψ' (orth (Fin N)))
    (hd : ∀ x ∈ orth (Fin N), ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t : ℝ => t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * ψ (rowPt N u t x))
      (t⁻¹ * (t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * ψ' (rowPt N u t x))) t)
    {v : ℂ} (h : HasVal (monFn n ψ') v) : HasVal (monFn n ψ) (-v / slackR u n d) := by
  refine hasVal_of_hasDerivAt (fun i : Fin N => u.getD i 0) hσ (continuousOn_monFn n hc)
    (fun x hx t ht => ?_) h
  have h0 : 0 < t := one_pos.trans_le ht.1
  have h1 := ((hd x hx t h0).const_mul (∏ i, x i ^ (n i - 1))).ofReal_comp
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h0] with s hs
    exact dil_monFn u n d ψ hs x
  · have h2 := dil_monFn u n d ψ' h0 x
    have h3 : t ^ (-slackR u n d - 1) = t⁻¹ * t ^ (-slackR u n d) := by
      rw [Real.rpow_sub_one h0.ne', div_eq_inv_mul]
    rw [h3, Complex.ofReal_mul t⁻¹ (t ^ _), mul_assoc, h2, ← Complex.ofReal_mul]
    exact congrArg _ (by ring)

/-- The label shifted by an exponent. -/
def shiftZ (n : Fin N → ℤ) (a : List ℕ) : Fin N → ℤ := fun i => n i + expFn N a i

theorem natShift_cast (n : Fin N → ℤ) (a : List ℕ) :
    natShift (fun i => (n i : ℂ)) (expFn N a) = fun i => (shiftZ n a i : ℂ) := by
  funext i
  simp [natShift, shiftZ]

theorem prod_shiftZ (n : Fin N → ℤ) (a : List ℕ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    ∏ i, x i ^ (shiftZ n a i - 1) = mono a x * ∏ i, x i ^ (n i - 1) := by
  rw [mono, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [shiftZ, add_sub_right_comm, zpow_add₀ (mem_orth.1 hx i).ne', zpow_natCast, mul_comm, expFn]

/-- A polynomial factor as a sum over shifted labels. -/
theorem monFn_sum (n : Fin N → ℤ) (P : NPoly) (c : List ℕ × ℕ → ℤ) (χ : (Fin N → ℝ) → ℝ)
    {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (P.map fun s => (c s : ℂ) * monFn (shiftZ n s.1) χ x).sum =
      monFn n (fun x => (P.map fun s => (c s : ℝ) * mono s.1 x).sum * χ x) x := by
  induction P with
  | nil => simp [monFn]
  | cons s P ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [monFn, prod_shiftZ n s.1 hx]
    push_cast
    ring

/-! ### Lee–Pomeransky integrands -/

namespace FacetFamily

variable (F : FacetFamily N)

theorem lpIntegrand_eq_monFn (n : Fin N → ℤ) (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    lpIntegrand F.g (fun i => (n i : ℂ)) d x = monFn n (fun x => F.g x ^ (-(d / 2))) x := by
  have h1 : ∀ i, (x i : ℂ) ^ ((n i : ℂ) - 1) = ((x i ^ (n i - 1) : ℝ) : ℂ) := fun i => by
    rw [show (n i : ℂ) - 1 = ((n i - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
    push_cast
    rfl
  have h2 : (F.g x : ℂ) ^ (-((d : ℂ) / 2)) = ((F.g x ^ (-(d / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (F.g_pos hx).le]
    push_cast
    rfl
  simp only [lpIntegrand, h1, h2, monFn]
  push_cast
  rfl

/-- **The continuation along a word is the value.** -/
theorem hasVal_cont {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ F.U) {n : Fin N → ℤ} {d : ℝ}
    (hr : F.NonRes (fun i => (n i : ℂ)) d)
    (hs : ∀ u ∈ F.U, 0 < (slack u (fun i => (n i : ℂ)) (d : ℂ)).re + L.count u) :
    HasVal (lpIntegrand F.g (fun i => (n i : ℂ)) d) (F.cont L (fun i => (n i : ℂ)) d) := by
  induction L generalizing n d with
  | nil => exact .of_integrableOn (F.lpConvergent_of_slack fun u hu => by simpa using hs u hu)
  | cons u L ih =>
    have huU := hL u List.mem_cons_self
    have hd2 : ((d : ℂ) + 2) = ((d + 2 : ℝ) : ℂ) := by push_cast; rfl
    have hterm : ∀ s ∈ F.G, HasVal (fun x => ((rowNat N u s.1 * s.2 : ℤ) : ℂ) *
        lpIntegrand F.g (natShift (fun i => (n i : ℂ)) (expFn N s.1)) (d + 2) x)
        (((rowNat N u s.1 * s.2 : ℤ) : ℂ) *
          F.cont L (natShift (fun i => (n i : ℂ)) (expFn N s.1)) (d + 2)) := fun s hsG => by
      by_cases h0 : rowNat N u s.1 = 0
      · simpa [h0] using HasVal.zero
      refine HasVal.const_mul _ ?_
      have hr' := hr.shift hsG
      have hs' : ∀ u' ∈ F.U, 0 < (slack u' (natShift (fun i => (n i : ℂ)) (expFn N s.1))
          ((d : ℂ) + 2)).re + L.count u' := fun u' hu' => by
        have h1 := hs u' hu'
        have h2 := F.valid u' hu' s hsG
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
    have hsum := (HasVal.list_sum F.G hterm).const_mul (-((d : ℂ) / 2))
    have hσ : slackR u n d ≠ 0 := fun h => hr u huU 0 (by simp [slack_eq_ofReal, h])
    have hgc : ContinuousOn F.g (orth (Fin N)) := (ThreeLoop.continuous_npolyEval F.G).continuousOn
    have hstep := hasVal_step u n d hσ (ψ := fun x => F.g x ^ (-(d / 2)))
      (ψ' := fun x => -(d / 2) * rowSum N u F.G x * F.g x ^ (-(d / 2) - 1))
      (((continuous_const.mul (continuous_rowSum u F.G)).continuousOn).mul
        (hgc.rpow_const fun x hx => Or.inl (F.g_pos hx).ne'))
      (fun x hx t ht => ?_) (hsum.congr fun x hx => ?_)
    · convert hstep.congr fun x hx => (F.lpIntegrand_eq_monFn n d hx).symm using 1
      rw [cont, slack_eq_ofReal, shiftSum]
      ring
    · have hy := F.g_pos (rowPt_mem (u := u) ht hx)
      have h1 := (hasDerivAt_rowPt u F.G x ht).rpow_const (p := -(d / 2))
        (Or.inl (mul_pos (zpow_pos ht _) hy).ne')
      have h2 : ∀ (s : ℝ), 0 < s → ∀ q : ℝ, (s ^ u.getD N 0 * F.G.eval (rowPt N u s x)) ^ q =
          s ^ ((u.getD N 0 : ℝ) * q) * F.g (rowPt N u s x) ^ q := fun s hs q => by
        rw [Real.rpow_mul hs.le, Real.rpow_intCast]
        exact Real.mul_rpow (zpow_pos hs _).le (F.g_pos (rowPt_mem hs hx)).le
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds ht] with s hs
        rw [h2 s hs, mul_neg]
      · rw [h2 t ht, mul_sub, mul_one, mul_neg, Real.rpow_sub ht, Real.rpow_intCast]
        have := (zpow_pos ht (u.getD N 0)).ne'
        field_simp
    · have h1 : -(d / 2) - 1 = -((d + 2) / 2) := by ring
      have h2 := monFn_sum n F.G (fun s => rowNat N u s.1 * s.2)
        (fun x => F.g x ^ (-((d + 2) / 2))) hx
      simp only [natShift_cast, hd2, F.lpIntegrand_eq_monFn _ _ hx]
      rw [h2]
      simp only [monFn, rowSum, h1]
      push_cast
      ring

/-- For positive labels and irrational dimensions the value is the one of the line. -/
theorem hasVal_Jline {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d) :
    HasVal (lpIntegrand F.g (fun i => (n i : ℂ)) d) (F.Jline n d 0) := by
  rw [Jline, lineNu_at_zero, lineD_at_zero]
  refine F.hasVal_cont (fun u hu => F.mem_of_mem_word hu) (F.nonRes_of_pos hn hd) fun u hu => ?_
  have h1 := F.le_lineK F.w F.h n d hu
  have h2 : (F.lineK F.w F.h n d : ℝ) ≤ (F.word (F.lineK F.w F.h n d)).count u :=
    Nat.cast_le.2 (F.le_count_word _ hu)
  have h3 := neg_abs_le (slack u (fun i => (n i : ℂ)) (d : ℂ)).re
  have h4 := abs_nonneg (rowSlope u F.w F.h : ℝ)
  linarith

end FacetFamily

end QED.DimReg.LineCont
