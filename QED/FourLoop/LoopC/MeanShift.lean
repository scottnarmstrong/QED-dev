/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceParity
public import QED.FourLoop.LoopC.Link
public import QED.FourLoop.LoopC.PathLines

/-!
# Group IV(c): the closed loop with scaled photon momenta

In the momenta of the closed loop the photon momenta get a complex factor `s`. At `s = 1` this is
the closed loop, and at `s = 0` it is odd in its loop momentum.

* `nrm`: the length of a complex vector; `norm_dot_le`: the Cauchy-Schwarz inequality;
* `compS s v`, `dotS s`, `lineS s`: the components, scalar products and lines with the factor `s`;
* `dotS_one`, `lineS_one`: the values at `s = 1`;
* `dotS_zero_reflect`, `lineS_zero_reflect`: **the values at `s = 0` after the reflection**;
* `nrm_compS_le`, `le_norm_lineS`: bounds for photon momenta that are small against the loop
  momentum.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (compAt lenAt lenAt_nonneg lenAt_sq dotOf_gramAt)

/-! ### Lengths of complex vectors -/

/-- The length of a complex vector. -/
noncomputable def nrm (f : Fin 5 → ℂ) : ℝ := √(∑ μ, ‖f μ‖ ^ 2)

theorem nrm_eq (f : Fin 5 → ℂ) : nrm f = ‖WithLp.toLp 2 f‖ := (EuclideanSpace.norm_eq _).symm

theorem nrm_nonneg (f : Fin 5 → ℂ) : 0 ≤ nrm f := Real.sqrt_nonneg _

theorem nrm_add_le (f g : Fin 5 → ℂ) : nrm (fun μ => f μ + g μ) ≤ nrm f + nrm g := by
  simp only [nrm_eq]
  exact norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)

theorem nrm_mul (c : ℂ) (f : Fin 5 → ℂ) : nrm (fun μ => c * f μ) = ‖c‖ * nrm f := by
  simp only [nrm_eq]
  exact norm_smul c (WithLp.toLp 2 f)

theorem norm_dot_le (f g : Fin 5 → ℂ) : ‖∑ μ, f μ * g μ‖ ≤ nrm f * nrm g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ### The scaled closed loop -/

/-- The components of a combination. If it contains the loop momentum, the rest has the factor
`s`. -/
noncomputable def compS (x : Point) (s : ℂ) (v : Mom) (μ : Fin 5) : ℂ :=
  if v 2 = 0 then compAt path x v μ
  else v 2 * compAt path x lU μ + s * compAt path x (v - v 2 • lU) μ

/-- The scalar products of these vectors. -/
noncomputable def dotS (x : Point) (s : ℂ) (v w : Mom) : ℂ := ∑ μ, compS x s v μ * compS x s w μ

/-- The lines for these vectors. -/
noncomputable def lineS (M : ℝ) (x : Point) (s : ℂ) (h : Fin 13) : ℂ :=
  ∑ μ, compS x s (coefC h) μ ^ 2 + (massC M h : ℝ)

theorem compAt_sub_smul (x : Point) (v : Mom) (μ : Fin 5) :
    compAt path x (v - v 2 • lU) μ = compAt path x v μ - v 2 * compAt path x lU μ := by
  simp only [compAt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem compS_one (x : Point) (v : Mom) (μ : Fin 5) : compS x 1 v μ = compAt path x v μ := by
  unfold compS
  split_ifs
  · rfl
  · rw [compAt_sub_smul]
    ring

theorem dotS_one (x : Point) : dotS x 1 = dotOf (gramAt path 2 x) := by
  funext v w
  refine Eq.trans ?_ (dotOf_gramAt path x v w).symm
  simp only [dotS, compS_one]

theorem lineS_one (M : ℝ) (x : Point) (h : Fin 13) :
    lineS M x 1 h = (formU M).lineAt (gramAt path 2 x) (linesU h) := by
  rw [lineAt_path]
  simp only [lineS, compS_one]

theorem differentiable_dotS (x : Point) (v w : Mom) : Differentiable ℂ fun s => dotS x s v w := by
  have h (v : Mom) (μ : Fin 5) : Differentiable ℂ fun s => compS x s v μ := by
    unfold compS
    split_ifs <;> fun_prop
  exact Differentiable.fun_sum fun μ _ => (h v μ).mul (h w μ)

theorem lineS_eq (M : ℝ) (x : Point) (s : ℂ) (h : Fin 13) :
    lineS M x s h = dotS x s (coefC h) (coefC h) + (massC M h : ℝ) := by
  simp only [lineS, dotS, sq]

theorem differentiable_lineS (M : ℝ) (x : Point) (h : Fin 13) :
    Differentiable ℂ fun s => lineS M x s h := by
  simp only [lineS_eq]
  exact (differentiable_dotS x _ _).add_const _

/-! ### The reflection -/

theorem spatial_reflect (x : Point) (i : Fin 4) (hi : i ≠ 2) :
    spatial (reflect 2 x).1 i = spatial x.1 i := by
  funext b
  simp [spatial, reflect, Function.update_of_ne hi]

theorem momAt_reflect (x : Point) (a : Fin 5) (ha : a ≠ 2) :
    momAt path 2 (reflect 2 x) a = momAt path 2 x a := by
  induction a using Fin.lastCases with
  | last =>
    funext μ
    simp only [momAt, Fin.snoc_last]
  | cast i =>
    have hi : i ≠ 2 := fun h => ha (by rw [h]; rfl)
    have h1 : path (spatial (reflect 2 x).1) i = path (spatial x.1) i := by
      simp only [pathShiftOn, spatial_reflect x i hi]
    funext μ
    simp only [momAt, Fin.snoc_castSucc, h1]
    simp [reflect, Function.update_of_ne hi]

/-- Combinations without the loop momentum do not change. -/
theorem compAt_reflect (x : Point) {v : Mom} (hv : v 2 = 0) (μ : Fin 5) :
    compAt path (reflect 2 x) v μ = compAt path x v μ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = 2
  · rw [ha, hv, Int.cast_zero, zero_mul, zero_mul]
  · rw [momAt_reflect x a ha]

theorem compAt_lU (x : Point) (μ : Fin 5) : compAt path x lU μ = momAt path 2 x 2 μ := by
  rw [compAt, Finset.sum_eq_single 2 (fun a _ ha => ?_) (by simp)]
  · simp [lU]
  · have : lU a = 0 := by fin_cases a <;> simp_all [lU]
    rw [this, Int.cast_zero, zero_mul]

theorem path_two (q : Fin 4 → Fin 3 → ℝ) : path q 2 = 0 := by
  have h : (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) := by decide
  simp [pathShiftOn, h]

theorem compAt_lU_castSucc (x : Point) (b : Fin 4) :
    compAt path x lU b.castSucc = (x.1 2 b : ℂ) := by
  have h2 : (2 : Fin 5) = (2 : Fin 4).castSucc := rfl
  rw [compAt_lU, momAt, h2, Fin.snoc_castSucc, Fin.snoc_castSucc, path_two]
  induction b using Fin.cases with
  | zero => simp
  | succ b => simp

theorem compAt_lU_last (x : Point) : compAt path x lU (Fin.last 4) = (x.2 : ℂ) := by
  have h2 : (2 : Fin 5) = (2 : Fin 4).castSucc := rfl
  rw [compAt_lU, momAt, h2, Fin.snoc_castSucc, Fin.snoc_last]
  simp

theorem compAt_last_zero (x : Point) {v : Mom} (hv : v 2 = 0) :
    compAt path x v (Fin.last 4) = 0 := by rw [compAt_last, hv]; simp

/-- The sign of a combination under the reflection of the loop momentum. -/
def sgnL (v : Mom) : ℝ := if v 2 = 0 then 1 else -1

/-- **Without the photon momenta the reflection changes the signs** of the momenta of the loop. -/
theorem dotS_zero_reflect (x : Point) (v w : Mom) :
    dotS (reflect 2 x) 0 v w = sgnL v * sgnL w * dotS x 0 v w := by
  have hl (b : Fin 4) : compAt path (reflect 2 x) lU b.castSucc =
      -compAt path x lU b.castSucc := by
    simp [compAt_lU_castSucc, reflect]
  have ht : compAt path (reflect 2 x) lU (Fin.last 4) = compAt path x lU (Fin.last 4) := by
    rw [compAt_lU_last, compAt_lU_last]
    rfl
  unfold dotS compS sgnL
  by_cases hv : v 2 = 0 <;> by_cases hw : w 2 = 0
  · simp only [hv, hw, ite_true, compAt_reflect x hv, compAt_reflect x hw]
    simp
  · simp only [hv, hw, ite_true, ite_false, compAt_reflect x hv, Fin.sum_univ_castSucc (n := 4), hl,
      compAt_last_zero x hv]
    simp [Finset.sum_neg_distrib]
  · simp only [hv, hw, ite_true, ite_false, compAt_reflect x hw, Fin.sum_univ_castSucc (n := 4), hl,
      compAt_last_zero x hw]
    simp [Finset.sum_neg_distrib]
  · simp only [hv, hw, ite_false, Fin.sum_univ_castSucc (n := 4), hl, ht]
    simp

theorem lineS_zero_reflect (M : ℝ) (x : Point) (h : Fin 13) :
    lineS M (reflect 2 x) 0 h = lineS M x 0 h := by
  have h1 : (sgnL (coefC h) : ℂ) * sgnL (coefC h) = 1 := by
    unfold sgnL
    split_ifs <;> simp
  rw [lineS_eq, lineS_eq, dotS_zero_reflect, h1, one_mul]

theorem lenAt_reflect (x : Point) {v : Mom} (hv : v 2 = 0) :
    lenAt path (reflect 2 x) v = lenAt path x v := by simp only [lenAt, compAt_reflect x hv]

theorem lenAt_lU (x : Point) : lenAt path x lU ^ 2 = ∑ μ, x.1 2 μ ^ 2 + x.2 ^ 2 := by
  rw [lenAt_sq, Fin.sum_univ_castSucc]
  simp only [compAt_lU_castSucc, compAt_lU_last, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem lenAt_lU_reflect (x : Point) : lenAt path (reflect 2 x) lU = lenAt path x lU := by
  refine (sq_eq_sq₀ (lenAt_nonneg _ _ _) (lenAt_nonneg _ _ _)).1 ?_
  rw [lenAt_lU, lenAt_lU]
  simp [reflect]

/-! ### Bounds -/

theorem nrm_compS_of_eq (x : Point) (s : ℂ) {v : Mom} (hv : v 2 = 0) :
    nrm (compS x s v) = lenAt path x v := by simp only [nrm, lenAt, compS, hv, ite_true]

/-- The length of a momentum of the closed loop. -/
theorem nrm_compS_le (x : Point) {s : ℂ} {v : Mom} (hv : v 2 = 1) {κ a : ℝ}
    (hκ : lenAt path x (v - lU) ≤ κ) (hs : ‖s‖ * κ ≤ a) :
    nrm (compS x s v) ≤ lenAt path x lU + a := by
  have h1 : compS x s v = fun μ => compAt path x lU μ + s * compAt path x (v - lU) μ := by
    funext μ
    simp [compS, hv]
  rw [h1]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hκ (norm_nonneg _)).trans hs)

/-- **A line of the closed loop is not small** if the photon momenta are small against the loop
momentum. -/
theorem le_norm_lineS {M : ℝ} (hM : 1 / 2 ≤ M) (x : Point) {s : ℂ} {h : Fin 13}
    (hh : h = 9 ∨ h = 10 ∨ h = 11) {κ : ℝ} (hκ : lenAt path x (coefC h - lU) ≤ κ)
    (hs : ‖s‖ * κ ≤ (1 + lenAt path x lU) / 50) :
    (1 + lenAt path x lU) ^ 2 / 32 ≤ ‖lineS M x s h‖ := by
  have hv : coefC h 2 = 1 := by rw [coefC_two]; rcases hh with rfl | rfl | rfl <;> rfl
  have hm : massC M h = M ^ 2 := by rw [massC_eq]; rcases hh with rfl | rfl | rfl <;> rfl
  set L := lenAt path x lU with hL
  have hL0 : 0 ≤ L := lenAt_nonneg _ _ _
  set u := lenAt path x (coefC h - lU) with hu
  have hu0 : 0 ≤ u := lenAt_nonneg _ _ _
  set f := compAt path x lU with hf
  set g := compAt path x (coefC h - lU) with hg
  have e1 : lineS M x s h = ((L ^ 2 + M ^ 2 : ℝ) : ℂ) +
      (2 * s * ∑ μ, f μ * g μ + s ^ 2 * ∑ μ, g μ * g μ) := by
    have e2 : ∑ μ, f μ ^ 2 = ((L ^ 2 : ℝ) : ℂ) := by
      rw [hL, lenAt_lU, Fin.sum_univ_castSucc]
      simp only [hf, compAt_lU_castSucc, compAt_lU_last]
      push_cast
      rfl
    have e3 : ∑ μ, compS x s (coefC h) μ ^ 2 = ∑ μ, f μ ^ 2 +
        (2 * s * ∑ μ, f μ * g μ + s ^ 2 * ∑ μ, g μ * g μ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [compS, hv, one_ne_zero, ite_false, Int.cast_one, one_mul, one_smul]
      ring
    rw [lineS, e3, e2, hm]
    push_cast
    ring
  have h1 : ‖∑ μ, f μ * g μ‖ ≤ L * u := norm_dot_le f g
  have h2 : ‖∑ μ, g μ * g μ‖ ≤ u * u := norm_dot_le g g
  have ha : ‖s‖ * u ≤ (1 + L) / 50 := (mul_le_mul_of_nonneg_left hκ (norm_nonneg _)).trans hs
  have ha0 : 0 ≤ ‖s‖ * u := by positivity
  have h3 : ‖2 * s * ∑ μ, f μ * g μ + s ^ 2 * ∑ μ, g μ * g μ‖ ≤
      2 * L * (‖s‖ * u) + (‖s‖ * u) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_two]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ‖s‖ by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖s‖)
    linarith
  have h6 : ‖((L ^ 2 + M ^ 2 : ℝ) : ℂ)‖ = L ^ 2 + M ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h7 := norm_sub_le_norm_add ((L ^ 2 + M ^ 2 : ℝ) : ℂ)
    (2 * s * ∑ μ, f μ * g μ + s ^ 2 * ∑ μ, g μ * g μ)
  rw [← e1, h6] at h7
  have h8 : 2 * L * (‖s‖ * u) ≤ 2 * L * ((1 + L) / 50) := by gcongr
  have h9 : (‖s‖ * u) ^ 2 ≤ ((1 + L) / 50) ^ 2 := by gcongr
  nlinarith [sq_nonneg (L - 1)]

end QED.FourLoop.LoopC

end
