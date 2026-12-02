/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8
public import QED.DimReg.ThreeLoopFaceHolo

/-!
# Convergence bounds near the face with the last parameter zero

The term `x₄ x₆ x₈` of the full Lee–Pomeransky polynomial controls integration in
the last parameter. A beta-prime majorant bounds this integration by a shifted
eight-variable Lee–Pomeransky integral.
-/

public section

open Complex Set MeasureTheory QED.DimReg QED.DimReg.Sector

namespace QED.DimReg.ThreeLoop

private theorem mono_snoc_zero8 (α : List ℕ) (x : Fin 8 → ℝ) :
    mono α (Fin.snoc x 0) = if α.getD 8 0 = 0 then mono (α.take 8) x else 0 := by
  rw [mono, Fin.prod_univ_castSucc]
  have hprod : ∏ i : Fin 8, (Fin.snoc x 0 : Fin 9 → ℝ) (Fin.castSucc i) ^
      α.getD (Fin.castSucc i) 0 = mono (α.take 8) x := by
    unfold mono
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, getD_take_of_lt _ i.isLt]
    rfl
  rw [hprod, Fin.snoc_last]
  change mono (α.take 8) x * 0 ^ α.getD 8 0 = _
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · rw [zero_pow h, mul_zero]

/-- Restricting a polynomial to the last face commutes with evaluation. -/
theorem eval_faceZ8_aux (P : ZPoly) (x : Fin 8 → ℝ) :
    ZPoly.eval ((P.filter fun t => t.1.getD 8 0 == 0).map fun t => (t.1.take 8, t.2)) x =
      ZPoly.eval P (Fin.snoc x 0) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : t.1.getD 8 0 = 0
    · simp only [List.filter_cons, beq_iff_eq, h, ite_true, List.map_cons,
        ZPoly.eval_cons, mono_snoc_zero8, ih]
    · simp only [List.filter_cons, beq_iff_eq, h, ite_false,
        ZPoly.eval_cons, mono_snoc_zero8, mul_zero, zero_add, ih]

/-- Evaluation with the last coordinate zero gives the eight-variable polynomial. -/
theorem lpPoly_eval_snoc_zero8 (x : Fin 8 → ℝ) :
    lpPoly.eval (Fin.snoc x 0) = g8.eval x := by
  rw [lpPoly_eq_lit, ← ZPoly.eval_ofN, ← eval_faceZ8_aux, ← ZPoly.eval_ofN]
  simp only [g8, faceRestrict8, ZPoly.ofN, List.filter_map, List.map_map, Function.comp_def]

/-- The face polynomial is positive throughout its positive orthant. -/
theorem g8_pos {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) : 0 < g8.eval x := by
  rw [← lpPoly_eval_snoc_zero8]
  exact G_pos_snoc hx le_rfl

private theorem g8_add_last_le {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    g8.eval (Fin.init x) + x 4 * x 6 * x 8 ≤ 3 * lpPoly.eval x := by
  have hn : ∀ i : Fin 9, 0 ≤ (Fin.snoc (Fin.init x) 0 : Fin 9 → ℝ) i := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa [Fin.init] using hx (Fin.castSucc j)
  have he : ∀ i : Fin 9, (Fin.snoc (Fin.init x) 0 : Fin 9 → ℝ) i ≤ x i := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hx (Fin.last 8)
    | cast j => simp [Fin.init]
  have ha := npolyEval_mono lpPoly hn he
  rw [lpPoly_eval_snoc_zero8] at ha
  have hb := term_le_npolyEval mem_lpPoly_x8 hx
  simp only [mono, Fin.prod_univ_succ, Fin.prod_univ_zero] at hb
  norm_num at hb
  rw [← mul_assoc] at hb
  have hnonneg : 0 ≤ lpPoly.eval x := by
    exact (mul_nonneg (mul_nonneg (hx 4) (hx 6)) (hx 8)).trans hb
  linarith

/-- Shifting the two exponents contributed by the monomial used in the majorant. -/
@[expose] def shiftLast8 {R : Type*} [Ring R] (μ : Fin 8 → R) (u : R) : Fin 8 → R :=
  fun i => μ i - (if i = 4 ∨ i = 6 then u else 0)

private noncomputable def weight8 (μ : Fin 8 → ℝ) (x : Fin 8 → ℝ) : ℝ :=
  ∏ i, x i ^ (μ i - 1)

private noncomputable def scale8 (x : Fin 8 → ℝ) : ℝ := x 4 * x 6 / g8.eval x

private theorem scale8_pos {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) : 0 < scale8 x :=
  div_pos (mul_pos (mem_posOrthant.mp hx 4) (mem_posOrthant.mp hx 6)) (g8_pos hx)

private theorem weight8_shift {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8)
    (μ : Fin 8 → ℝ) (u : ℝ) :
    weight8 (shiftLast8 μ u) x = weight8 μ x * (x 4 * x 6) ^ (-u) := by
  unfold weight8
  have h (i : Fin 8) :
      x i ^ (shiftLast8 μ u i - 1) = x i ^ (μ i - 1) *
        x i ^ (if i = 4 ∨ i = 6 then -u else 0) := by
    rw [← Real.rpow_add (mem_posOrthant.mp hx i)]
    unfold shiftLast8
    split_ifs <;> congr 1 <;> ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Real.mul_rpow (mem_posOrthant.mp hx 4).le
    (mem_posOrthant.mp hx 6).le]
  congr 1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_zero]
  norm_num [Fin.succ]

private noncomputable def majorant8 (μ : Fin 8 → ℝ) (u σ : ℝ) (x : Fin 9 → ℝ) : ℂ :=
  ((3 ^ σ * weight8 μ (Fin.init x) * g8.eval (Fin.init x) ^ (-σ) : ℝ) : ℂ) *
    betaPrimeIntegrand u 1 (scale8 (Fin.init x)) (x (Fin.last 8))

private theorem measurable_majorant8 (μ : Fin 8 → ℝ) (u σ : ℝ) :
    Measurable (majorant8 μ u σ) := by
  have hg := (continuous_npolyEval (N := 8) g8).measurable
  unfold majorant8 weight8 scale8 betaPrimeIntegrand Fin.init
  fun_prop

private theorem integrableOn_majorant8 {μ : Fin 8 → ℝ} {u σ : ℝ} (hu : 0 < u)
    (h : IntegrableOn (fun x => weight8 (shiftLast8 μ u) x * g8.eval x ^ (-(σ - u)))
      (posOrthant 8)) :
    IntegrableOn (majorant8 μ u σ) (posOrthant 9) := by
  rw [integrableOn_posOrthant_snoc]
  refine integrableOn_prod_betaPrime (measurableSet_posOrthant 8) (a := (u : ℂ)) (b := 1)
    (by simpa using hu) (by simp)
    ((measurable_majorant8 μ u σ).comp (measurable_snoc_swap 8)).aestronglyMeasurable
    (A := fun w => ((3 ^ σ * weight8 μ w * g8.eval w ^ (-σ) : ℝ) : ℂ))
    (c := scale8) (fun w hw => scale8_pos hw)
    (fun t _ w _ => by simp only [majorant8, Fin.init_snoc, Fin.snoc_last]) ?_
  refine IntegrableOn.congr_fun ((h.const_mul (3 ^ σ)).ofReal) (fun x hx => ?_)
    (measurableSet_posOrthant 8)
  have hG := g8_pos hx
  have hB := mul_pos (mem_posOrthant.mp hx 4) (mem_posOrthant.mp hx 6)
  have hc : ((scale8 x : ℝ) : ℂ) ^ (-(u : ℂ)) = ((scale8 x ^ (-u) : ℝ) : ℂ) := by
    rw [ofReal_cpow (scale8_pos hx).le]
    push_cast
    rfl
  rw [hc, ← ofReal_mul]
  congr 1
  rw [weight8_shift hx, scale8, Real.div_rpow hB.le hG.le,
    show -(σ - u) = -σ - (-u) by ring, Real.rpow_sub hG]
  change _ = (_ : ℝ) * _
  ring

/-- Integrability on the last face implies full integrability after the shifts
from the beta-prime majorant. -/
theorem integrableOn_conv8 {μ : Fin 9 → ℝ} {σ : ℝ} (hu : 0 < μ 8) (hσ : μ 8 + 1 ≤ σ)
    (h : IntegrableOn (fun x : Fin 8 → ℝ =>
      (∏ i, x i ^ (shiftLast8 (Fin.init μ) (μ 8) i - 1)) * g8.eval x ^ (-(σ - μ 8)))
      (posOrthant 8)) :
    IntegrableOn (fun x => (∏ i, x i ^ (μ i - 1)) * lpPoly.eval x ^ (-σ)) (posOrthant 9) := by
  have hM := (integrableOn_majorant8 hu h).norm
  refine hM.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_posOrthant 9) fun x hx => ?_)
  · have hG := measurable_lpPoly
    exact (by fun_prop : Measurable fun x : Fin 9 → ℝ =>

      (∏ i, x i ^ (μ i - 1)) * lpPoly.eval x ^ (-σ)).aestronglyMeasurable
  have hpos := mem_posOrthant.mp hx
  have hr := init_mem_posOrthant hx
  have hA := g8_pos hr
  have hw : 0 ≤ weight8 (Fin.init μ) (Fin.init x) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.mp hr i).le _
  have hx8 : 0 < x (Fin.last 8) := hpos 8
  have e : scale8 (Fin.init x) * x 8 = x 4 * x 6 * x 8 / g8.eval (Fin.init x) := by
    unfold scale8
    change x 4 * x 6 / g8.eval (Fin.init x) * x 8 = _
    ring
  have hbound := rpow_neg_le_three hA
    (mul_nonneg (mul_nonneg (hpos 4).le (hpos 6).le) (hpos 8).le) (C := 0)
    le_rfl (by rw [add_zero]; exact g8_add_last_le fun i => (hpos i).le)
    (p := μ 8 + 1) (q := 0) (by linarith) le_rfl (by simpa using hσ)
  rw [neg_zero, Real.rpow_zero, mul_one, ← e] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (hpos i).le _) (Real.rpow_nonneg (G_pos hx).le _)), majorant8, norm_mul,
    norm_betaPrimeIntegrand _ _ (scale8_pos hr) hx8, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Fin.prod_univ_castSucc]
  simp only [ofReal_re, one_re]
  change weight8 (Fin.init μ) (Fin.init x) * x 8 ^ (μ 8 - 1) * lpPoly.eval x ^ (-σ) ≤ _
  calc
    _ ≤ weight8 (Fin.init μ) (Fin.init x) * x 8 ^ (μ 8 - 1) * _ :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hw (Real.rpow_nonneg hx8.le _))
    _ = _ := by rw [show (8 : Fin 9) = Fin.last 8 from rfl]; ring

end QED.DimReg.ThreeLoop
