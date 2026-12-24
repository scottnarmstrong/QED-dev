/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDensInt
import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The one-loop factors of the counterterm density are integrable against the regulator

`ctOneInt_factors`: for `0 < μ < M` each of the seven one-loop factors at `d = 4` is integrable
against `ctReg μ M`. `integrableOn_ctDens_of_two`: the integrability of `ctDens 4` follows from that
of the four two-loop factors. **Conditional** on these four.

The estimate is joint in the photon parameter `b` and the electron parameter `s`:
`ctReg μ M b ≤ M b ^ (1/2) exp (-μ² b)`, `(b + s) ^ (-2) ≤ b ^ (-5/4) s ^ (-3/4)` and
`s² / (b + s) ≥ θ s - θ² b` for `0 < θ ≤ 1`.
-/

public section

open Complex MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE.SetEShp QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock
open QED.ThreeLoopE.J2aFix (eikFix)

namespace QED.ThreeLoopE

variable {μ M : ℝ}

theorem ctReg_nonneg (hμ : 0 < μ) (hM : μ < M) {b : ℝ} (hb : 0 < b) : 0 ≤ ctReg μ M b :=
  sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le hM.le 2) hb.le)))

theorem ctReg_le (hμ : 0 < μ) (hM : μ < M) {b : ℝ} (hb : 0 < b) :
    ctReg μ M b ≤ M * b ^ (1 / 2 : ℝ) * Real.exp (-(μ ^ 2 * b)) := by
  have hM0 : 0 < M := hμ.trans hM
  set t := M ^ 2 * b with ht
  have ht0 : 0 < t := by positivity
  have h1 : 1 - Real.exp (-t) ≤ √t := by
    rcases le_total t 1 with h | h
    · have h2 : √t ≤ 1 := Real.sqrt_le_one.2 h
      nlinarith [Real.add_one_le_exp (-t), Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg t]
    · linarith [Real.exp_pos (-t), Real.one_le_sqrt.2 h]
  have h2 : √t = M * b ^ (1 / 2 : ℝ) := by
    rw [ht, Real.sqrt_mul (by positivity), Real.sqrt_sq hM0.le, Real.sqrt_eq_rpow]
  have h3 : Real.exp (-(μ ^ 2 * b)) * Real.exp (-t) ≤ Real.exp (-t) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg μ]))
  rw [← h2, ctReg, ← ht]
  nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(μ ^ 2 * b))).le]

private theorem oneW_le {θ b s : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hb : 0 < b) (hs : 0 < s) :
    oneW 4 b s ≤ b ^ (-(5 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * (Real.exp (θ ^ 2 * b) *
      Real.exp (-(θ * s))) := by
  have hv : 0 < b + s := add_pos hb hs
  have e1 : (b + s) ^ (-(4 / 2) : ℝ) = (b + s) ^ (-(5 / 4) : ℝ) * (b + s) ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add hv]; norm_num
  have e2 : θ * s - θ ^ 2 * b ≤ s ^ 2 / (b + s) := by
    rw [le_div_iff₀ hv]
    nlinarith [sq_nonneg (s - θ * (b + s)), mul_nonneg (mul_nonneg h0.le hs.le)
      (mul_nonneg (sub_nonneg.2 h1) hv.le)]
  rw [oneW, e1, ← Real.exp_add]
  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos hb (by linarith) (by norm_num)
  · exact Real.rpow_le_rpow_of_nonpos hs (by linarith) (by norm_num)

private theorem integrableOn_gamma {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-(c * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hp one_pos hc
  simpa only [Real.rpow_one, neg_mul] using h

/-- **One-loop integrals of at most cubic numerators** are integrable against the regulator. -/
private theorem ctOneInt_integral (hμ : 0 < μ) (hM : μ < M) {N : ℝ → ℝ → ℝ}
    (hN : Measurable fun p : ℝ × ℝ => N p.1 p.2) {C : ℝ}
    (hC : ∀ b s : ℝ, 0 < b → 0 < s → |N b s| ≤ C * (1 + s) ^ 3) :
    CtOneInt μ M fun b => ((∫ s in Ioi 0, N b s * oneW 4 b s : ℝ) : ℂ) := by
  have hM0 : 0 < M := hμ.trans hM
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 1 one_pos one_pos)
    norm_num at h1; linarith
  let θ : ℝ := min 1 (μ / 2)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : θ ^ 2 ≤ μ ^ 2 / 2 := by
    have : θ ≤ μ / 2 := min_le_right _ _
    nlinarith
  have hpoly : ∀ s : ℝ, 0 < s → (1 + s) ^ 3 * Real.exp (-(θ * s)) ≤
      (6 / θ) ^ 3 * Real.exp (-(θ / 2 * s)) := fun s hs => by
    have h1 : 1 + s ≤ 6 / θ * Real.exp (θ * s / 6) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      nlinarith [Real.add_one_le_exp (θ * s / 6)]
    have h2 : (1 + s) ^ 3 ≤ (6 / θ) ^ 3 * Real.exp (θ / 2 * s) := by
      refine (pow_le_pow_left₀ (by linarith) h1 3).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc _ ≤ (6 / θ) ^ 3 * Real.exp (θ / 2 * s) * Real.exp (-(θ * s)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmaj : Integrable (fun p : ℝ × ℝ => M * C * (6 / θ) ^ 3 *
      ((p.1 ^ (-(3 / 4) : ℝ) * Real.exp (-(μ ^ 2 / 2 * p.1))) *
        (p.2 ^ (-(3 / 4) : ℝ) * Real.exp (-(θ / 2 * p.2)))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (Integrable.mul_prod (integrableOn_gamma (by norm_num) (by positivity))
      (integrableOn_gamma (by norm_num) (by positivity))).const_mul _
  have hint : Integrable (fun p : ℝ × ℝ => ctReg μ M p.1 * (N p.1 p.2 * oneW 4 p.1 p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine hmaj.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold ctReg oneW
      fun_prop
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2 (.of_forall ?_)
      rintro ⟨b, s⟩ ⟨hb, hs⟩
      replace hb : 0 < b := hb
      replace hs : 0 < s := hs
      have hw : 0 ≤ oneW 4 b s := by unfold oneW; positivity
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ctReg_nonneg hμ hM hb),
        abs_of_nonneg hw]
      calc ctReg μ M b * (|N b s| * oneW 4 b s)
          ≤ M * b ^ (1 / 2 : ℝ) * Real.exp (-(μ ^ 2 * b)) * (C * (1 + s) ^ 3 *
            (b ^ (-(5 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * (Real.exp (θ ^ 2 * b) *
              Real.exp (-(θ * s))))) := by
            refine mul_le_mul (ctReg_le hμ hM hb) (mul_le_mul (hC b s hb hs)
              (oneW_le hθ hθ1 hb hs) hw (by positivity)) (by positivity) (by positivity)
        _ = M * C * (b ^ (1 / 2 : ℝ) * b ^ (-(5 / 4) : ℝ)) * s ^ (-(3 / 4) : ℝ) *
            (Real.exp (-(μ ^ 2 * b)) * Real.exp (θ ^ 2 * b)) *
              ((1 + s) ^ 3 * Real.exp (-(θ * s))) := by ring
        _ ≤ M * C * b ^ (-(3 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * Real.exp (-(μ ^ 2 / 2 * b)) *
              ((6 / θ) ^ 3 * Real.exp (-(θ / 2 * s))) := by
            rw [← Real.rpow_add hb, ← Real.exp_add, show (1 / 2 : ℝ) + -(5 / 4) = -(3 / 4) by
              norm_num]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
              (hpoly s hs) (by positivity) (by positivity)
            nlinarith
        _ = _ := by ring
  have h := hint.integral_prod_left.ofReal (𝕜 := ℂ)
  refine h.congr (.of_forall fun b => ?_)
  simp only [integral_const_mul]
  push_cast
  rfl

/-! ### The basis functions -/

private theorem basis_bound {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 ≤ s / (b + s) ∧ s / (b + s) ≤ 1 :=
  ⟨by positivity, (div_le_one (add_pos hb hs)).2 (by linarith)⟩

/-- A combination of integrable functions. -/
private theorem comb (hμ : 0 < μ) (hM : μ < M) (c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) :
    CtOneInt μ M fun b => ((c₁ * eikFix 4 b + c₂ * eik2Fix 4 b + c₃ * m1Fix 4 b + c₄ * zFix 4 b +
      c₅ * fFix 4 b + c₆ * fmFix 4 b + c₇ * fmmFix 4 b : ℝ) : ℂ) := by
  have cub {s : ℝ} (hs : 0 < s) : s ≤ (1 + s) ^ 3 ∧ s ^ 2 ≤ (1 + s) ^ 3 ∧ s ^ 3 ≤ (1 + s) ^ 3 ∧
      1 ≤ (1 + s) ^ 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos hs hs, mul_pos (mul_pos hs hs) hs]
  have i1 : CtOneInt μ M fun b => (eikFix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun _ s => s) (by fun_prop) (C := 1) fun b s _ hs => by
      rw [abs_of_pos hs, one_mul]; exact (cub hs).1
  have i2 : CtOneInt μ M fun b => (eik2Fix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun _ s => s ^ 2) (by fun_prop) (C := 1) fun b s _ hs => by
      rw [abs_of_pos (by positivity), one_mul]; exact (cub hs).2.1
  have i3 : CtOneInt μ M fun b => (m1Fix 4 b : ℂ) := by
    refine ((ctOneInt_integral hμ hM (N := fun b s => 2 + (4 - 2) * (s / (b + s))) (by fun_prop)
      (C := 4) fun b s hb hs => ?_).const_mul 2).congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun b hb => ?_))
    · obtain ⟨h0, h1⟩ := basis_bound hb hs
      rw [abs_of_nonneg (by linarith)]
      linarith [(cub hs).2.2.2]
    · beta_reduce; rw [m1Fix_eq four_pos hb]; push_cast; ring
  have i4 : CtOneInt μ M fun b => (zFix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun b s => (1 - s / (b + s)) *
      (2 * s * (2 + (4 - 2) * (s / (b + s))) - (4 - 2))) (by fun_prop) (C := 10) fun b s hb hs => by
      obtain ⟨h0, h1⟩ := basis_bound hb hs
      have hx := mul_nonneg hs.le h0
      have hx' := mul_le_mul_of_nonneg_left h1 hs.le
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s / (b + s))]
      have h2 : |2 * s * (2 + (4 - 2) * (s / (b + s))) - (4 - 2)| ≤ 10 * (1 + s) ^ 3 :=
        abs_le.2 ⟨by nlinarith [(cub hs).1, (cub hs).2.2.2],
          by nlinarith [(cub hs).1, (cub hs).2.2.2]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h2
  have i5 : CtOneInt μ M fun b => (fFix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun b s => s * (4 * (s / (b + s)) -
      2 * (4 - 2) * (s / (b + s)) ^ 2)) (by fun_prop) (C := 4) fun b s hb hs => by
      obtain ⟨h0, h1⟩ := basis_bound hb hs
      have h2 : |4 * (s / (b + s)) - 2 * (4 - 2) * (s / (b + s)) ^ 2| ≤ 4 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      rw [abs_mul, abs_of_pos hs]
      nlinarith [(cub hs).1]
  have i6 : CtOneInt μ M fun b => (fmFix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun b s => s ^ 2 * (s / (b + s)) ^ 2) (by fun_prop) (C := 1)
      fun b s hb hs => by
      obtain ⟨h0, h1⟩ := basis_bound hb hs
      rw [abs_of_nonneg (by positivity), one_mul]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)).trans (cub hs).2.1
  have i7 : CtOneInt μ M fun b => (fmmFix 4 b : ℂ) :=
    ctOneInt_integral hμ hM (N := fun b s => s ^ 3 * (s / (b + s)) ^ 2) (by fun_prop) (C := 1)
      fun b s hb hs => by
      obtain ⟨h0, h1⟩ := basis_bound hb hs
      rw [abs_of_nonneg (by positivity), one_mul]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)).trans (cub hs).2.2.1
  refine ((((((i1.const_mul (c₁ : ℂ)).add (i2.const_mul (c₂ : ℂ))).add
    (i3.const_mul (c₃ : ℂ))).add (i4.const_mul (c₄ : ℂ))).add (i5.const_mul (c₅ : ℂ))).add
    (i6.const_mul (c₆ : ℂ))).add (i7.const_mul (c₇ : ℂ)) |>.congr (.of_forall fun b => ?_)
  simp only [Pi.add_apply]
  push_cast
  ring

/-! ### The seven factors -/

private theorem of_comb (hμ : 0 < μ) (hM : μ < M) {g : ℝ → ℂ} (c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ)
    (h : ∀ b : ℝ, 0 < b → g b = ((c₁ * eikFix 4 b + c₂ * eik2Fix 4 b + c₃ * m1Fix 4 b +
      c₄ * zFix 4 b + c₅ * fFix 4 b + c₆ * fmFix 4 b + c₇ * fmmFix 4 b : ℝ) : ℂ)) :
    CtOneInt μ M g :=
  (comb hμ hM c₁ c₂ c₃ c₄ c₅ c₆ c₇).congr ((ae_restrict_iff' measurableSet_Ioi).2
    (.of_forall fun b hb => by beta_reduce; rw [h b hb]))

/-- **The seven one-loop factors at `d = 4` are integrable against the regulator.** -/
theorem ctOneInt_factors (hμ : 0 < μ) (hM : μ < M) : ∀ g ∈ [ctF₁ 4, ctS₁ 4, ctF₁' 4, ctS₁' 4,
    ctV0One 4, ctV1One 4, ctV2One 4], CtOneInt μ M g := by
  have e4 : ((4 : ℝ) : ℂ) = 4 := by norm_num
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨of_comb hμ hM 0 0 0 (-1) 0 0 0 fun b hb => ?_,
    of_comb hμ hM 0 0 (1 / 2) 0 0 0 0 fun b hb => ?_,
    of_comb hμ hM (-3) 8 (-3 / 8) (-9 / 4) (3 / 2) (-8) 0 fun b hb => ?_,
    of_comb hμ hM (-6) 0 (3 / 4) (1 / 2) 0 0 0 fun b hb => ?_,
    of_comb hμ hM 0 0 0 0 48 0 0 fun b hb => ?_,
    of_comb hμ hM 0 0 0 0 0 192 0 fun b hb => ?_,
    of_comb hμ hM 48 (-192) 6 36 (-24) 288 (-192) fun b hb => ?_⟩
  · have h := ctF₁_eq (d := 4) four_pos hb
    rw [e4] at h; rw [h]; congr 1; ring
  · have h := ctS₁_eq (d := 4) four_pos hb
    rw [e4] at h; rw [h]; congr 1; ring
  · have h := ctF₁'_eq (d := 4) four_pos hb
    rw [e4] at h
    refine mul_left_cancel₀ (show (8 * (4 ^ 2 - 11 * 4 + 12) : ℂ) ≠ 0 by norm_num) (h.trans ?_)
    push_cast; ring
  · have h := ctS₁'_eq (d := 4) hb
    have h1 := s1Fix_eq (d := 4) four_pos hb
    rw [e4] at h; rw [h]; congr 1; linarith
  · have h := ctV0One_eq (d := 4) hb
    rw [e4] at h; rw [h]; congr 1; ring
  · have h := ctV1One_eq (d := 4) four_pos hb
    rw [e4] at h; rw [h]; congr 1; ring
  · have h := ctV2One_eq (d := 4) four_pos hb
    rw [e4] at h
    refine mul_left_cancel₀ (show (2 * (4 ^ 2 - 11 * 4 + 12) : ℂ) ≠ 0 by norm_num) (h.trans ?_)
    push_cast; ring

/-- **The counterterm density is integrable against the regulator, if its two-loop factors are.** -/
theorem integrableOn_ctDens_of_two {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    (h2 : ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4], CtTwoInt (mγ / m) (Λ / m) g) :
    IntegrableOn (fun a => (setERegulator Finset.univ m (mγ, Λ) a : ℂ) * ctDens 4 a)
      (orth (Fin 3)) :=
  integrableOn_ctDens (ctOneInt_factors (div_pos hmγ hm) (div_lt_div_of_pos_right hΛ hm)) h2

end QED.ThreeLoopE

end
