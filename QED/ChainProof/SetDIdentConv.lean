/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdentJet
public import QED.DimReg.LPLiftSetDPoly
public import QED.DimReg.ThreeLoopFace8Sector
public import QED.DimReg.TwoLoopSELine
import QED.DimReg.IBP
import QED.DimReg.ThreeLoopFace8Bounds
import QED.DimReg.ThreeLoopFaceConv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Convergence of the mixed set (d) jets on the eight-dimensional face

At every integer label and at large real part of the line parameter, a jet family of
`QED/ChainProof/SetDIdentJet.lean` restricted to the face `x₈ = 0` is absolutely integrable with
the Mellin weight. The bound is the Lee–Pomeransky convergence of the certified face family
`QED.DimReg.ThreeLoop.F8`, with exponents shifted by the monomials of the numerator.
-/

public section

open Complex MvPolynomial Filter MeasureTheory Set
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.LPLift
open QED.DimReg.TwoLoopSESector (atRe)

namespace QED.ChainProof.SetDIdent

/-- Jet families of the set (d) Symanzik polynomials. -/
abbrev IsSetDJet (g : ℂ → (Fin 9 → ℝ) → ℂ) : Prop :=
  IsJet setDProjectiveFamily.U setDProjectiveFamily.F g

private theorem exists_exp_neg_le (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → Real.exp (-q) ≤ C * (1 + q) ^ (-b) := by
  let n := ⌈b⌉₊
  refine ⟨Real.exp 1 * n.factorial, by positivity, fun q hq => ?_⟩
  have hq' : 0 < 1 + q := by positivity
  have h1 : (1 + q) ^ b ≤ (1 + q) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil b)
  have h2 := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (1 + q) hq'.le n)
  rw [Real.exp_add] at h2
  rw [Real.rpow_neg hq'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hq' _)]
  calc
    Real.exp (-q) * (1 + q) ^ b ≤ Real.exp (-q) * (Real.exp 1 * Real.exp q * n.factorial) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp 1 * n.factorial := by
      rw [show ∀ x y z w : ℝ, x * (y * z * w) = (x * z) * (y * w) by intros; ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem norm_factor_le (p : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : ℝ, 0 < u → 0 ≤ f →
      ‖(u : ℂ) ^ (-p) * exp (-((f / u : ℝ) : ℂ))‖ ≤ C * ‖((u + f : ℝ) : ℂ) ^ (-p)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_exp_neg_le p.re
  refine ⟨C, hC, fun u f hu hf => ?_⟩
  have hg : 0 < u + f := add_pos_of_pos_of_nonneg hu hf
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos hg,
    neg_re, norm_exp, neg_re, ofReal_re]
  calc
    u ^ (-p.re) * Real.exp (-(f / u)) ≤ u ^ (-p.re) * (C * (1 + f / u) ^ (-p.re)) :=
      mul_le_mul_of_nonneg_left (hbound _ (div_nonneg hf hu.le)) (Real.rpow_nonneg hu.le _)
    _ = C * (u + f) ^ (-p.re) := by
      rw [mul_left_comm, ← Real.mul_rpow hu.le (by positivity)]
      congr 2
      field_simp

/-- The polynomials `U` and `F` add up to the face polynomial on `x₈ = 0`. -/
theorem setD_face_add (x : Fin 8 → ℝ) :
    eval (Fin.snoc x 0 : Fin 9 → ℝ) setDProjectiveFamily.U +
      eval (Fin.snoc x 0 : Fin 9 → ℝ) setDProjectiveFamily.F = g8.eval x := by
  rw [← map_add, ← lpPoly_eval_snoc_zero8, ← setDProjectiveFamily_lpPoly, FeynmanFamily.lpPoly]

private theorem measurable_snoc_zero :
    Measurable fun x : Fin 8 → ℝ => (Fin.snoc x 0 : Fin 9 → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  induction i using Fin.lastCases with
  | last => exact measurable_const (a := (0 : ℝ))
  | cast j => simpa using measurable_pi_apply j

theorem measurable_mellinWeight (ν : Fin 8 → ℂ) :
    Measurable fun x : Fin 8 → ℝ => ∏ i, (x i : ℂ) ^ (ν i - 1) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_ofReal.comp (measurable_pi_apply i)).pow_const _

/-- Face restrictions of jet families are measurable on the orthant. -/
theorem IsSetDJet.aestronglyMeasurable {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g) (d : ℂ) :
    AEStronglyMeasurable (fun x : Fin 8 → ℝ => g d (Fin.snoc x 0))
      (volume.restrict (posOrthant 8)) := by
  obtain ⟨R, m, hR⟩ := hg
  refine AEStronglyMeasurable.congr
    (((measurable_jetTerm setDProjectiveFamily.U setDProjectiveFamily.F R m d).comp
      measurable_snoc_zero).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
  exact (hR d _ (setDProjectiveFamily_U_pos_snoc hx le_rfl)).symm

/-- At every integer label a jet family on the face is integrable for large real part. -/
theorem IsSetDJet.eventually_integrable {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g)
    (n : Fin 8 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, IntegrableOn (fun x => (∏ i, (x i : ℂ) ^ (lineNu w8 n l i - 1)) *
      g (lineD h8 d₀ l) (Fin.snoc x 0)) (posOrthant 8) := by
  have hgm := hg.aestronglyMeasurable
  obtain ⟨R, m, hR⟩ := hg
  let B : ℕ := R.support.sup fun α => Finset.univ.sup α
  have hB : ∀ α ∈ R.support, ∀ a, α a ≤ B := fun α hα a =>
    (Finset.le_sup (f := α) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun α : Fin 9 →₀ ℕ => Finset.univ.sup α) hα)
  filter_upwards [eventually_reGt_near F8 n d₀ (B + 2 * m)] with l hl
  let ν := lineNu w8 n l
  let d := lineD h8 d₀ l
  let p : ℂ := d / 2 + m
  let z (x : Fin 8 → ℝ) : Fin 9 → ℝ := Fin.snoc x 0
  let w (x : Fin 8 → ℝ) : ℂ := ∏ i, (x i : ℂ) ^ (ν i - 1)
  let K (x : Fin 8 → ℝ) : ℂ := (eval (z x) setDProjectiveFamily.U : ℂ) ^ (-p) *
    exp (-((eval (z x) setDProjectiveFamily.F / eval (z x) setDProjectiveFamily.U : ℝ) : ℂ))
  obtain ⟨C, hC, hbound⟩ := norm_factor_le p
  have hz : Measurable z := measurable_snoc_zero
  have hu : Measurable fun x => eval (z x) setDProjectiveFamily.U :=
    (MvPolynomial.continuous_eval _).measurable.comp hz
  have hf : Measurable fun x => eval (z x) setDProjectiveFamily.F :=
    (MvPolynomial.continuous_eval _).measurable.comp hz
  have hK : Measurable K := ((measurable_ofReal.comp hu).pow_const _).mul
    (measurable_ofReal.comp (hf.div hu)).neg.cexp
  have hterm : ∀ α ∈ R.support, IntegrableOn (fun x => w x *
      (((R.coeff α).eval d * ∏ a, (z x a : ℂ) ^ α a) * K x)) (posOrthant 8) := by
    intro α hα
    let β : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => α i.castSucc
    have hL : LPConvergent (fun x : Fin 8 → ℝ => g8.eval x) (shiftExp ν β) (d + 2 * m) := by
      refine F8.S.lpConvergent_of_re (ν := fun _ => shiftExp ν β) (d := fun _ => d + 2 * m)
        (differentiable_const _) (hl _ _ (fun i => ?_) ?_)
      · have hi : ((α i.castSucc : ℕ) : ℝ) ≤ B := by exact_mod_cast hB α hα _
        change |(ν i + ((α i.castSucc : ℕ) : ℂ)).re - (ν i).re| ≤ _
        rw [add_re, natCast_re, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · change |(d + 2 * (m : ℂ)).re - d.re| ≤ _
        rw [add_re, add_sub_cancel_left, show (2 * (m : ℂ)).re = 2 * m by simp,
          abs_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) B]
    refine (hL.norm.const_mul (‖(R.coeff α).eval d‖ * C)).mono' ?_ ?_
    · refine ((measurable_mellinWeight ν).mul (Measurable.mul (Measurable.const_mul
        (Finset.measurable_prod _ fun a _ => ?_) _) hK)).aestronglyMeasurable
      exact (measurable_ofReal.comp ((measurable_pi_apply a).comp hz)).pow_const _
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
      have hU := setDProjectiveFamily_U_pos_snoc hx le_rfl
      have hF := (setDProjectiveFamily_F_pos_snoc hx le_rfl).le
      have hm : ‖∏ a, (z x a : ℂ) ^ α a‖ ≤ ‖∏ i, (x i : ℂ) ^ β i‖ := by
        rw [Fin.prod_univ_castSucc, norm_mul]
        have h0 : ‖(z x (Fin.last 8) : ℂ) ^ α (Fin.last 8)‖ ≤ 1 := by
          rw [show z x (Fin.last 8) = 0 from Fin.snoc_last _ _, ofReal_zero, norm_pow, norm_zero]
          exact pow_le_one₀ le_rfl zero_le_one
        have h1 : (∏ i : Fin 8, (z x i.castSucc : ℂ) ^ α i.castSucc) = ∏ i, (x i : ℂ) ^ β i := by
          simp [z, β]
        rw [h1]
        exact mul_le_of_le_one_right (norm_nonneg _) h0
      have he : (d + 2 * (m : ℂ)) / 2 = p := by dsimp only [p]; ring
      have hb := hbound _ _ hU hF
      rw [setD_face_add] at hb
      rw [lpIntegrand_shiftExp _ ν β _ hx, lpIntegrand, he]
      simp only [norm_mul]
      calc
        _ ≤ ‖w x‖ * (‖(R.coeff α).eval d‖ * ‖∏ i, (x i : ℂ) ^ β i‖ *
            (C * ‖(g8.eval x : ℂ) ^ (-p)‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) ?_ (norm_nonneg _) (by positivity))
            (norm_nonneg _)
          exact hb
        _ = _ := by ring
  refine IntegrableOn.congr_fun (integrable_finsetSum R.support hterm) (fun x hx => ?_)
    (measurableSet_posOrthant 8)
  change (∑ α ∈ R.support, w x * (((R.coeff α).eval d * ∏ a, (z x a : ℂ) ^ α a) * K x)) =
    w x * g d (z x)
  rw [hR d (z x) (setDProjectiveFamily_U_pos_snoc hx le_rfl), ← Finset.mul_sum,
    ← Finset.sum_mul, jetTerm]
  congr 2
  exact (eval₂_eq' (Polynomial.evalRingHom d) (fun a => (z x a : ℂ)) R).symm

end QED.ChainProof.SetDIdent
