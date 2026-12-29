/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.ChartLogs
public import QED.FourLoop.ProperTime.CauchyBinet
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The kernel of a Gaussian loop integral: integrability and continuity in the dimension

For one Wick term of a layout and fixed positive photon parameters:

* `exists_integrable_bound_kernel`: the kernel has an integrable bound in the gap variables that is
  the same for all dimensions of an interval from `4` on.
* `integrable_kernel`, `aestronglyMeasurable_integral_kernel`, `continuousOn_integral_kernel`: the
  integral exists in every dimension from `4` on, is measurable in the photon parameters, and is
  continuous in the dimension.
* `IsRationalGaussianSum`: a finite sum of Gaussian loop integrals in all dimensions from `4` on,
  with coefficients that are polynomials divided by a power of `(d - 1) * (d - 2)`. It is a Gaussian
  sum on the band (`IsRationalGaussianSum.isGaussianSum`).
* `setIntegral_gapTimes`: the change from the lengths of the gaps to the logarithmic variables.
-/

@[expose] public section

open QED QED.DimReg MeasureTheory Set Filter Matrix
open QED.DimReg.DilVal
open scoped BigOperators Topology Classical

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The length of a gap is the least square root of the parameters of the photons over it. -/
private theorem len_eq_inf' (L : Layout) (j : Fin L.gapCount) (t : Times) :
    L.gapLength t j = (L.active j).inf' (Layout.active_nonempty j) (fun i => Real.sqrt (t i)) := by
  obtain ⟨i, hi, he, hm⟩ := Layout.exists_gapLength_eq_sqrt t j
  rw [he]
  exact le_antisymm (Finset.le_inf' _ _ hm) (Finset.inf'_le _ hi)

/-- The lengths of the gaps are continuous in the photon parameters and the logarithmic variables.
-/
private theorem continuous_uAt (L : Layout) :
    Continuous (fun x : Times × L.GapVars => L.gapTimes x.1 x.2) := by
  apply continuous_pi
  intro j
  have hlen : Continuous (fun x : Times × L.GapVars => L.gapLength x.1 j) := by
    simp only [len_eq_inf']
    exact Continuous.finset_inf'_apply (Layout.active_nonempty j) fun i _ => by fun_prop
  unfold Layout.gapTimes Layout.gapScale
  exact (((continuous_const.min hlen).pow 2).mul (continuous_const.max hlen)).mul
    (Real.continuous_exp.comp ((continuous_apply j).comp continuous_snd |>.const_mul 2))

/-- The matrix of the Gaussian form is continuous in the photon parameters and the logarithmic
variables. -/
theorem continuous_gram_gapTimes (L : Layout) :
    Continuous (fun x : Times × L.GapVars => L.gram x.1 (L.gapTimes x.1 x.2)) := by
  simp only [layout_matrix_split]
  apply (continuous_fst.matrix_diagonal).add
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_uAt L)).smul continuous_const

/-- **The kernel is measurable** in the photon parameters and the gap variables together. -/
theorem measurable_kernel (L : Layout) (w : L.WickTerm) (d : ℝ) :
    Measurable fun x : Times × L.GapVars => L.kernel w d x.1 x.2 := by
  let X := Times × L.GapVars
  let U (x : X) := L.gapTimes x.1 x.2
  let A (x : X) := L.gram x.1 (U x)
  have hU : Continuous U := continuous_uAt L
  have hA : Continuous A := continuous_gram_gapTimes L
  have hInv : Measurable (fun x : X => (A x)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  have hB : Continuous (fun x : X => L.source (U x)) := by
    unfold Layout.source
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hU).smul continuous_const
  have hH {a b : X → Times} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun x : X => L.invForm x.1 (U x) (a x) (b x)) := by
    unfold Layout.invForm dotProduct Matrix.mulVec
    refine Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i |>.comp ha).mul ?_
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    exact (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp hInv).mul
      ((measurable_pi_apply k).comp hb)
  have hQ : Measurable (fun x : X => L.exponent x.1 (U x)) := hH hB.measurable hB.measurable
  have hmoment : Measurable (fun x : X => L.moment w x.1 (U x)) := by
    unfold Layout.moment
    exact (Finset.measurable_fun_prod _ fun _ _ => hH measurable_const measurable_const).mul
      (Finset.measurable_fun_prod _ fun _ _ => hH measurable_const hB.measurable)
  have hpow : Measurable (fun r : ℝ => r ^ (-d / 2)) :=
    measurable_of_continuousOn_compl_singleton 0 fun r hr =>
      (Real.continuousAt_rpow_const r _ (.inl hr)).continuousWithinAt
  have ht : Continuous (fun x : X => ∏ i, x.1 i) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_fst
  have hu : Continuous (fun x : X => ∏ j, 2 * U x j) :=
    continuous_finsetProd _ fun j _ => ((continuous_apply j).comp hU).const_mul _
  exact Complex.continuous_ofReal.measurable.comp
    ((((ht.measurable.mul hu.measurable).mul (hpow.comp hA.matrix_det.measurable)).mul
      (Real.continuous_exp.measurable.comp hQ.neg)).mul hmoment)

/-- The lengths of the gaps are positive. -/
theorem gapTimes_mem_orth (L : Layout) {t : Times} (ht : t ∈ orth Photon) (z : L.GapVars) :
    L.gapTimes t z ∈ orth (Fin L.gapCount) := mem_orth.mpr (gapTimes_pos (mem_orth.mp ht) z)

/-- Nonnegative line lengths contribute a positive semidefinite sum. -/
private theorem layout_lines_posSemidef (L : Layout) {u : L.GapVars} (hu :
    u ∈ orth (Fin L.gapCount))
    (s : Finset (Fin L.gapCount)) :
    (∑ j ∈ s, u j • vecMulVec (L.gapVec j) (L.gapVec j)).PosSemidef := by
  apply posSemidef_sum
  intro j _
  exact (by simpa using posSemidef_vecMulVec_self_star (L.gapVec j) :
    (vecMulVec (L.gapVec j) (L.gapVec j)).PosSemidef).smul (mem_orth.mp hu j).le

/-- A nonnegative rank-one update cannot lower the determinant of a positive definite matrix. -/
private theorem det_le_rank_one {A : Matrix Photon Photon ℝ} (hA : A.PosDef) (r : Times) {a : ℝ}
    (ha : 0 ≤ a) : A.det ≤ (A + a • vecMulVec r r).det := by
  have hunit := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have heq : A + a • vecMulVec r r = A * (1 + vecMulVec (A⁻¹ *ᵥ (a • r)) r) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_mulVec,
      mul_nonsing_inv _ hunit, one_mulVec, smul_vecMulVec]
  rw [heq, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hn := hA.inv.posSemidef.dotProduct_mulVec_nonneg r
  exact le_mul_of_one_le_right hA.det_pos.le (le_add_of_nonneg_right (mul_nonneg ha hn))

/-- The determinant is bounded below by the product of the axis weights. -/
theorem prod_le_det_gram (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) : (∏ i, t i) ≤ (L.gram t u).det := by
  rw [layout_matrix_split, ← det_diagonal]
  suffices h : ∀ s : Finset (Fin L.gapCount),
      (diagonal t).det ≤ (diagonal t + ∑ j ∈ s, u j • vecMulVec (L.gapVec j) (L.gapVec j)).det from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, add_left_comm, add_comm (u j • _)]
    exact ih.trans (det_le_rank_one
      ((PosDef.diagonal (mem_orth.mp ht)).add_posSemidef (layout_lines_posSemidef L hu s))
      (L.gapVec j) (mem_orth.mp hu j).le)

/-- For fixed times the determinant factor is uniformly bounded for the dimensions of an
interval. -/
private theorem layout_det_pow_le (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) {b d : ℝ} (hd : d ∈ Icc 4 b) :
    (L.gram t u).det ^ (-d / 2) ≤ max 1 ((∏ i, t i) ^ (-b / 2)) := by
  have hT : 0 < ∏ i, t i := Finset.prod_pos fun i _ => mem_orth.mp ht i
  have hlo := prod_le_det_gram L ht hu
  have hA := hT.trans_le hlo
  by_cases h : 1 ≤ (L.gram t u).det
  · have hpow := Real.rpow_le_rpow_of_exponent_le h (show -d / 2 ≤ 0 by linarith [hd.1])
    rw [Real.rpow_zero] at hpow
    exact hpow.trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hA (le_of_not_ge h) (by linarith [hd.2])).trans
      ((Real.rpow_le_rpow_of_nonpos hT hlo (by linarith [hd.1, hd.2])).trans (le_max_right _ _))

/-- A fixed positive lower bound for all axis weights. -/
private def axisFloor (t : Times) : ℝ := ∏ i, min 1 (t i)

/-- The lower bound is strictly positive on the orthant. -/
private theorem axisFloor_pos {t : Times} (ht : t ∈ orth Photon) : 0 < axisFloor t :=
  Finset.prod_pos fun i _ => lt_min zero_lt_one (mem_orth.mp ht i)

/-- The axis floor is at most each individual axis weight. -/
private theorem axisFloor_le {t : Times} (ht : t ∈ orth Photon) (i : Photon) : axisFloor t ≤ t i :=
    by
  calc
    axisFloor t ≤ ∏ k ∈ ({i} : Finset Photon), min 1 (t k) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
        (fun k _ => (lt_min zero_lt_one (mem_orth.mp ht k)).le) (fun _ _ _ => min_le_left _ _)
    _ ≤ t i := by simp

/-- The quadratic form dominates the squared Euclidean norm times the axis floor. -/
private theorem layout_quadratic_lower (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (x : Times) :
    axisFloor t * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (L.gram t u *ᵥ x) := by
  have h : (L.gram t u - diagonal (fun _ : Photon => axisFloor t)).PosSemidef := by
    rw [layout_matrix_split, add_sub_right_comm, diagonal_sub t (fun _ => axisFloor t)]
    exact (posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (axisFloor_le ht i))).add
      (layout_lines_posSemidef L hu _)
  have hn := h.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, dotProduct_sub] at hn
  refine le_trans ?_ (sub_nonneg.mp hn)
  rw [Finset.mul_sum, dotProduct]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [mulVec_diagonal]
    simp [pow_two, mul_left_comm])

/-- Each row has inverse quadratic form bounded in terms of the fixed times. -/
private theorem layout_H_diag_le (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (j : Fin L.gapCount) :
    L.invForm t u (L.gapVec j) (L.gapVec j) ≤ 4 / axisFloor t := by
  let r := L.gapVec j
  let A := L.gram t u
  let x := A⁻¹ *ᵥ r
  let h := r ⬝ᵥ x
  have hA := layout_matrix_posDef L ht hu
  have hsolve : A *ᵥ x = r := by
    rw [show x = A⁻¹ *ᵥ r from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hquad := layout_quadratic_lower L ht hu x
  change axisFloor t * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) at hquad
  rw [hsolve, dotProduct_comm x r] at hquad
  have hr : ∑ i, r i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ _ : Photon, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ L.active j <;> simp [r, Layout.gapVec, hi]
      _ = 4 := by norm_num [Photon]
  have hc : h ^ 2 ≤ (∑ i, r i ^ 2) * ∑ i, x i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r x
  have hf := axisFloor_pos ht
  have hbound : axisFloor t * h ^ 2 ≤ 4 * h := calc
    _ ≤ axisFloor t * ((∑ i, r i ^ 2) * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left hc hf.le
    _ ≤ axisFloor t * (4 * ∑ i, x i ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)) hf.le
    _ = 4 * (axisFloor t * ∑ i, x i ^ 2) := by ring
    _ ≤ 4 * h := mul_le_mul_of_nonneg_left hquad (by norm_num)
  change h ≤ 4 / axisFloor t
  by_cases hp : 0 < h
  · apply (le_div_iff₀ hf).2
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hbound]
  · exact (le_of_not_gt hp).trans (by positivity)

/-- Cauchy–Schwarz for the inverse layout matrix. -/
private theorem layout_H_sq_le (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (x y : Times) :
    L.invForm t u x y ^ 2 ≤ L.invForm t u x x * L.invForm t u y y := by
  simpa [Layout.invForm,
      pow_two] using (layout_matrix_posDef L ht hu).inv.star_dotProduct_mulVec_mul_le x y

/-- The inverse quadratic form is nonnegative. -/
private theorem layout_H_nonneg (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (x : Times) :
    0 ≤ L.invForm t u x x :=
  (layout_matrix_posDef L ht hu).inv.posSemidef.dotProduct_mulVec_nonneg x

/-- Paired factors are bounded, and unpaired factors grow at most linearly in the exponent. -/
private theorem layout_moment_bound (L : Layout) (w : L.WickTerm) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) :
    |L.moment w t u| ≤ (1 + 4 / axisFloor t) ^ (w.pairCount + w.means.card) *
      (1 + L.exponent t u) ^ w.means.card := by
  let B := 4 / axisFloor t
  have hB : 0 ≤ B := by have := axisFloor_pos ht; positivity
  have hQ : 0 ≤ L.exponent t u := layout_H_nonneg L ht hu (L.source u)
  have hpair (j k : Fin L.gapCount) : |L.invForm t u (L.gapVec j) (L.gapVec k)| ≤ 1 + B := by
    have hsq := (layout_H_sq_le L ht hu (L.gapVec j) (L.gapVec k)).trans
      (mul_le_mul (layout_H_diag_le L ht hu j) (layout_H_diag_le L ht hu k)
        (layout_H_nonneg L ht hu (L.gapVec k)) hB)
    exact (abs_le_of_sq_le_sq (by simpa only [pow_two] using hsq) hB).trans (by linarith)
  have hmean (j : Fin L.gapCount) : |L.invForm t u (L.gapVec j) (L.source u)| ≤ (1 + B) * (1 +
      L.exponent t u) := by
    let a := L.invForm t u (L.gapVec j) (L.source u)
    have hsq : a ^ 2 ≤ B * L.exponent t u :=
      (layout_H_sq_le L ht hu (L.gapVec j) (L.source u)).trans
        (mul_le_mul_of_nonneg_right (layout_H_diag_le L ht hu j) hQ)
    have habs : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
    exact habs.trans (by nlinarith only [hsq, hB, hQ])
  change |L.moment w t u| ≤ (1 + B) ^ (w.pairCount + w.means.card) * (1 +
      L.exponent t u) ^ w.means.card
  simp only [Layout.moment, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (∏ _ : Fin w.pairCount, (1 + B)) * ∏ _ ∈ w.means, (1 + B) * (1 + L.exponent t u) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hpair _ _)
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hmean j)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add,
        mul_assoc]

/-- Half of the exponential absorbs any fixed natural power of one plus the exponent. -/
private theorem power_mul_exp_bound {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (1 + q) ^ n * Real.exp (-q) ≤
      (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp (-q / 2) := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (x := (1 + q) / 2) (by positivity) n)
  calc
    _ = (2 ^ n * ((1 + q) / 2) ^ n) * Real.exp (-q) := by
      rw [← mul_pow]
      congr 2
      ring
    _ ≤ (2 ^ n * (Real.exp ((1 + q) / 2) * (n.factorial : ℝ))) * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [show (1 + q) / 2 = 1 / 2 + q / 2 by ring, Real.exp_add]
      have he : Real.exp (q / 2) * Real.exp (-q) = Real.exp (-q / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he]
      ring

/-- The rate of decay in one gap variable. -/
private def lineDecay (L : Layout) (t : Times) (j : Fin L.gapCount) : ℝ :=
  min 1 (L.gapLength t j) ^ 2 / (4 * ((L.gapCount : ℝ) + 1))

/-- Summing the per-line estimates gives a product of exponentials, one for each gap variable. -/
private theorem layout_exp_bound (L : Layout) {t : Times}
    (ht : t ∈ orth Photon) (z : L.GapVars) :
    Real.exp (-L.exponent t (L.gapTimes t z) / 2) ≤
      Real.exp (1 / 4) * ∏ j, Real.exp (-(lineDecay L t j * Real.exp (2 * z j))) := by
  let u := L.gapTimes t z
  let q := L.exponent t u
  let k : ℝ := 4 * ((L.gapCount : ℝ) + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hu := gapTimes_mem_orth L ht z
  have hq : 0 ≤ q := layout_H_nonneg L ht hu (L.source u)
  have hv (j : Fin L.gapCount) : u j / max 1 (L.gapLength t j) ≤ 2 * q + 1 := by
    by_cases h : 1 ≤ u j / max 1 (L.gapLength t j)
    · have hh : u j / max 1 (L.gapLength t j) / 2 ≤ L.exponent t u :=
        L.half_relTime_le_exponent ht hu j h
      linarith
    · linarith [lt_of_not_ge h]
  have he (j : Fin L.gapCount) : lineDecay L t j * Real.exp (2 * z j) =
      (u j / max 1 (L.gapLength t j)) / k := by
    have hm : max 1 (L.gapLength t j) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
    dsimp [lineDecay, k, u, Layout.gapTimes, Layout.gapScale]
    field_simp
  have hsum : ∑ j, lineDecay L t j * Real.exp (2 * z j) ≤ q / 2 + 1 / 4 := calc
    _ ≤ ∑ _ : Fin L.gapCount, (2 * q + 1) / k :=
      Finset.sum_le_sum fun j _ => (he j).trans_le (div_le_div_of_nonneg_right (hv j) hk.le)
    _ = (L.gapCount : ℝ) * ((2 * q + 1) / k) := by simp
    _ ≤ ((L.gapCount : ℝ) + 1) * ((2 * q + 1) / k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = q / 2 + 1 / 4 := by
      dsimp [k]
      field_simp
      ring
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_neg_distrib]
  change -q / 2 ≤ 1 / 4 + -(∑ j, lineDecay L t j * Real.exp (2 * z j))
  linarith

/-- The change of variable by the exponential gives an integrable one-line envelope. -/
private theorem integrable_chart_factor (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => 2 * a * Real.exp (2 * x) * Real.exp (-(c * Real.exp (2 * x)))) := by
  have h₁ : IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) 0 hc).2
      (by simpa using integrableOn_exp_neg_Ioi 0)
  have h₂ := (integrable_comp_exp (fun x : ℝ => Real.exp (-(c * x)))).2 h₁
  have h₃ := (integrable_comp_mul_left_iff
    (fun x : ℝ => Real.exp x * Real.exp (-(c * Real.exp x))) (by norm_num : (2 : ℝ) ≠ 0)).2 h₂
  simpa only [mul_assoc] using h₃.const_mul (2 * a)

/-- **A bound of the kernel that is uniform in the dimension** between `4` and `b`, at fixed photon
parameters: an integrable function of the gap variables. -/
theorem exists_integrable_bound_kernel (L : Layout) (w : L.WickTerm) {t : Times}
    (ht : t ∈ orth Photon) (b : ℝ) : ∃ g : L.GapVars → ℝ, Integrable g ∧
      ∀ d ∈ Icc 4 b, ∀ z, ‖L.kernel w d t z‖ ≤ g z := by
  let T : ℝ := ∏ i, t i
  let D : ℝ := max 1 (T ^ (-b / 2))
  let n := w.means.card
  let M : ℝ := (1 + 4 / axisFloor t) ^ (w.pairCount + n)
  let F : ℝ := 2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)
  let C : ℝ := T * D * M * F * Real.exp (1 / 4)
  let f (j : Fin L.gapCount) (x : ℝ) : ℝ :=
    2 * L.gapScale t j * Real.exp (2 * x) * Real.exp (-(lineDecay L t j * Real.exp (2 * x)))
  have hf (j : Fin L.gapCount) : Integrable (f j) := by
    apply integrable_chart_factor
    have hl := gapLength_pos (mem_orth.mp ht) j
    exact div_pos (pow_pos (lt_min zero_lt_one hl) 2) (by positivity)
  have hg : Integrable (fun z : L.GapVars => ∏ j, f j (z j)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod hf
  refine ⟨fun z => C * ∏ j, f j (z j), hg.const_mul C, ?_⟩
  intro d hd z
  let u := L.gapTimes t z
  let q := L.exponent t u
  let J : ℝ := ∏ j, 2 * u j
  let E : ℝ := ∏ j, Real.exp (-(lineDecay L t j * Real.exp (2 * z j)))
  have hu := gapTimes_mem_orth L ht z
  have hq : 0 ≤ q := layout_H_nonneg L ht hu (L.source u)
  have hT : 0 ≤ T := Finset.prod_nonneg fun i _ => (mem_orth.mp ht i).le
  have hJ : 0 ≤ J := Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (mem_orth.mp hu j).le
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hM : 0 ≤ M := by dsimp [M]; have := axisFloor_pos ht; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hdet : 0 < (L.gram t u).det := (layout_matrix_posDef L ht hu).det_pos
  have hmoment : Real.exp (-q) * |L.moment w t u| ≤ M * F * Real.exp (-q / 2) := calc
    _ ≤ Real.exp (-q) * (M * (1 + q) ^ n) :=
      mul_le_mul_of_nonneg_left (layout_moment_bound L w ht hu) (Real.exp_pos _).le
    _ = M * ((1 + q) ^ n * Real.exp (-q)) := by ring
    _ ≤ M * (F * Real.exp (-q / 2)) :=
      mul_le_mul_of_nonneg_left (power_mul_exp_bound hq n) hM
    _ = _ := by ring
  have hprod : (∏ j, f j (z j)) = J * E := by
    rw [show J = ∏ j, 2 * L.gapScale t j * Real.exp (2 * z j) by
      simp only [J, u, Layout.gapTimes, mul_assoc], show E = _ from rfl, ← Finset.prod_mul_distrib]
  change ‖L.kernel w d t z‖ ≤ C * (∏ j, f j (z j))
  rw [hprod]
  calc
    ‖L.kernel w d t z‖ = T * J * (L.gram t u).det ^ (-d / 2) *
        (Real.exp (-q) * |L.moment w t u|) := by
      change ‖((T * J * (L.gram t u).det ^ (-d / 2) * Real.exp (-q) * L.moment w t u : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [abs_mul, abs_of_nonneg hT, abs_of_nonneg hJ,
        abs_of_nonneg (Real.rpow_nonneg hdet.le (-d / 2)), abs_of_pos (Real.exp_pos _), mul_assoc]
    _ ≤ T * J * D * (M * F * Real.exp (-q / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (layout_det_pow_le L ht hu hd) (mul_nonneg hT hJ))
        hmoment (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (mul_nonneg (mul_nonneg hT hJ) hD)
    _ = (T * J * D * M * F) * Real.exp (-q / 2) := by ring
    _ ≤ (T * J * D * M * F) * (Real.exp (1 / 4) * E) :=
      mul_le_mul_of_nonneg_left (layout_exp_bound L ht z)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT hJ) hD) hM) hF)
    _ = C * (J * E) := by dsimp [C]; ring

/-- At positive times all dimension dependence lies in a power of a fixed positive determinant. -/
private theorem kernel_continuous_dim (L : Layout) (w : L.WickTerm) {t : Times}
    (ht : t ∈ orth Photon) (z : L.GapVars) : Continuous (fun d => L.kernel w d t z) := by
  let u := L.gapTimes t z
  have hdet := (layout_matrix_posDef L ht (gapTimes_mem_orth L ht z)).det_pos
  have hp : Continuous (fun d : ℝ => (L.gram t u).det ^ (-d / 2)) :=
    (Real.continuous_const_rpow hdet.ne').comp (continuous_id.neg.div_const 2)
  apply Complex.continuous_ofReal.comp
  exact (((hp.const_mul _).mul_const _).mul_const _)

/-- The kernel is measurable in the gap variables. -/
private theorem aestronglyMeasurable_kernel (L : Layout) (w : L.WickTerm) (d : ℝ) (t : Times) :
    AEStronglyMeasurable (L.kernel w d t) volume :=
  ((measurable_kernel L w d).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- **The integral of the kernel is measurable** in the photon parameters. -/
theorem aestronglyMeasurable_integral_kernel (L : Layout) (w : L.WickTerm) (d : ℝ) :
    AEStronglyMeasurable (fun t => ∫ z, L.kernel w d t z) (volume.restrict (orth Photon)) :=
  (measurable_kernel L w d).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- **The kernel is integrable** in the gap variables at positive photon parameters, in every
dimension from `4` on. -/
theorem integrable_kernel (L : Layout) (w : L.WickTerm) {t : Times} (ht : t ∈ orth Photon) {d : ℝ}
    (hd : 4 ≤ d) : Integrable (L.kernel w d t) := by
  obtain ⟨g, hg, hbound⟩ := exists_integrable_bound_kernel L w ht d
  exact hg.mono' (aestronglyMeasurable_kernel L w d t)
    (Eventually.of_forall (hbound d (right_mem_Icc.mpr hd)))

/-- **The integral of the kernel is continuous in the dimension** at positive photon parameters. -/
theorem continuousOn_integral_kernel (L : Layout) (w : L.WickTerm) {t : Times} (ht :
    t ∈ orth Photon) :
    ContinuousOn (fun d => ∫ z, L.kernel w d t z) dimBand := by
  obtain ⟨g, hg, hbound⟩ := exists_integrable_bound_kernel L w ht (4 + 1 / 16)
  intro d _
  refine continuousWithinAt_of_dominated
    (Eventually.of_forall fun e => aestronglyMeasurable_kernel L w e t) ?_ hg ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact Eventually.of_forall (hbound e he)
  · exact Eventually.of_forall fun z => (kernel_continuous_dim L w ht z).continuousWithinAt

/-- **A finite sum of Gaussian loop integrals in all dimensions from `4` on**: the coefficients are
polynomials in the dimension, divided by a power of `(d - 1) * (d - 2)`. -/
def IsRationalGaussianSum (F : ℝ → Times → ℂ) : Prop := ∃ N n : ℕ, ∃ L : Fin n → Layout,
  ∃ w : (i : Fin n) → (L i).WickTerm, ∃ a : Fin n → Polynomial ℝ,
    ∀ d : ℝ, 4 ≤ d → ∀ t ∈ orth Photon,
      ((((d - 1) * (d - 2)) ^ N : ℝ) : ℂ) * F d t =
        ∑ i, (((a i).eval d : ℝ) : ℂ) * ∫ z, (L i).kernel (w i) d t z

/-- Rational coefficients without a pole from dimension `4` on are continuous on the band. -/
theorem IsRationalGaussianSum.isGaussianSum {F : ℝ → Times → ℂ} (hF : IsRationalGaussianSum F) :
    IsGaussianSum F := by
  obtain ⟨N, n, L, w, a, h⟩ := hF
  have hne {d : ℝ} (hd : d ∈ dimBand) : ((d - 1) * (d - 2)) ^ N ≠ 0 := by
    have hd4 : 4 ≤ d := hd.1
    exact pow_ne_zero _ (mul_ne_zero (by linarith) (by linarith))
  refine ⟨n, L, w, fun i d => (((((d - 1) * (d - 2)) ^ N)⁻¹ * (a i).eval d : ℝ) : ℂ), fun i => ?_,
    fun t ht => ⟨fun i d hd => integrable_kernel (L i) (w i) ht hd.1, fun d hd => ?_⟩⟩
  · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_
      (a i).continuous.continuousOn)
    exact ContinuousOn.inv₀ (by fun_prop) fun d hd => hne hd
  · simp only [Complex.ofReal_mul, mul_assoc]
    rw [← Finset.mul_sum, ← h d hd.1 t ht, Complex.ofReal_inv,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hne hd))]

/-- Positive coordinate scales give a bijection from all real vectors to the positive orthant. -/
private theorem image_scaled_exp {ι : Type*} (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (fun z : ι → ℝ => fun i => c i * Real.exp (2 * z i)) '' univ = orth ι := by
  ext u
  constructor
  · rintro ⟨z, -, rfl⟩
    exact mem_orth.2 fun i => mul_pos (hc i) (Real.exp_pos _)
  · intro hu
    refine ⟨fun i => Real.log (u i / c i) / 2, mem_univ _, funext fun i => ?_⟩
    change c i * Real.exp (2 * (Real.log (u i / c i) / 2)) = u i
    rw [show 2 * (Real.log (u i / c i) / 2) = Real.log (u i / c i) by ring,
      Real.exp_log (div_pos (mem_orth.mp hu i) (hc i))]
    field_simp [(hc i).ne']

/-- The derivative of a scaled coordinate exponential is the diagonal Jacobian. -/
private theorem hasFDerivAt_scaled_exp {ι : Type*} [Fintype ι] (c z : ι → ℝ) :
    HasFDerivAt (fun w : ι → ℝ => fun i => c i * Real.exp (2 * w i))
      (ContinuousLinearMap.pi fun i => (2 * (c i * Real.exp (2 * z i))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  convert (((hasFDerivAt_apply i z).const_mul 2).exp.const_mul (c i)) using 1
  ext w
  simp [ContinuousLinearMap.proj_apply]
  ring

/-- The determinant of coordinatewise multiplication is the product of its entries. -/
private theorem det_pi_smul_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (ContinuousLinearMap.pi fun i => a i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).det =
      ∏ i, a i := by
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix']
  have hm : LinearMap.toMatrix' (ContinuousLinearMap.pi fun i => a i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).toLinearMap =
      Matrix.diagonal a := by
    ext i j
    by_cases h : i = j <;> simp [LinearMap.toMatrix'_apply, h]
  rw [hm, Matrix.det_diagonal]

/-- Change variables from the lengths of the gaps to the logarithmic variables; the Jacobian matrix
is diagonal and positive. -/
theorem setIntegral_gapTimes (L : Layout) {t : Times} (ht : t ∈ orth Photon) (f : L.GapVars → ℝ) :
    ∫ u in orth (Fin L.gapCount), f u = ∫ z, (∏ j, 2 * L.gapTimes t z j) * f (L.gapTimes t z) := by
  have hc (j : Fin L.gapCount) : 0 < L.gapScale t j :=
    mul_pos (pow_pos (lt_min zero_lt_one (gapLength_pos (mem_orth.mp ht) j)) _)
      (lt_max_of_lt_left zero_lt_one)
  have hi : Function.Injective (L.gapTimes t) := by
    intro x y hxy
    funext i
    have h := congrFun hxy i
    change L.gapScale t i * Real.exp (2 * x i) = L.gapScale t i * Real.exp (2 * y i) at h
    have he := Real.exp_injective (mul_left_cancel₀ (hc i).ne' h)
    linarith
  have hj := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure L.GapVars) MeasurableSet.univ
    (fun z _ => (hasFDerivAt_scaled_exp (L.gapScale t) z).hasFDerivWithinAt) hi.injOn f
  rw [image_scaled_exp _ hc, Measure.restrict_univ] at hj
  refine hj.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  change |(ContinuousLinearMap.pi fun i => (2 * L.gapTimes t z i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L.gapCount =>
          ℝ) i).det| • f (L.gapTimes t z) =
    (∏ i, 2 * L.gapTimes t z i) * f (L.gapTimes t z)
  have hpos : 0 ≤ ∏ i, 2 * L.gapTimes t z i := Finset.prod_nonneg fun i _ =>
    mul_nonneg (by norm_num) (mul_pos (hc i) (Real.exp_pos _)).le
  rw [det_pi_smul_proj, abs_of_nonneg hpos]
  rfl

end

end QED.FourLoop.ProperTime

end
