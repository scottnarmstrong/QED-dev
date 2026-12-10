/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LPLiftRadial
public import QED.DimReg.IBP
import QED.Integration.LoopWickPolynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Signed coordinate derivatives of the Schwinger kernel

A single polynomial numerator represents each derivative. The denominator
increases by two powers of the first polynomial at each step.
-/

public section

open Complex Set MeasureTheory Filter MvPolynomial
open QED.Integration.LoopWick (hasDerivAt_eval_loopWick)

namespace QED.DimReg.LPLift

variable {N : ℕ}

private noncomputable def schwingerNumerator (P : FeynmanFamily N) (d : ℂ) (i : Fin N) :
    ℕ → MvPolynomial (Fin N) ℂ
  | 0 => 1
  | j + 1 =>
    let U := map ofRealHom P.U
    let F := map ofRealHom P.F
    let U' := map ofRealHom (pderiv i P.U)
    let F' := map ofRealHom (pderiv i P.F)
    let R := schwingerNumerator P d i j
    0 - U ^ 2 * pderiv i R + (C (d / 2 + 2 * j) * U * U' + U * F' - F * U') * R

/-- The jth signed coordinate derivative of the unweighted Schwinger kernel. -/
noncomputable def schwingerJet (P : FeynmanFamily N) (d : ℂ) (i : Fin N) (j : ℕ)
    (x : Fin N → ℝ) : ℂ :=
  eval (fun a => (x a : ℂ)) (schwingerNumerator P d i j) *
    (eval x P.U : ℂ) ^ (-(d / 2 + 2 * j)) *
    exp (-((eval x P.F / eval x P.U : ℝ) : ℂ))

/-- The zero jet is the unweighted kernel. -/
theorem schwingerJet_zero (P : FeynmanFamily N) (d : ℂ) (i : Fin N) (x : Fin N → ℝ) :
    schwingerJet P d i 0 x =
      (eval x P.U : ℂ) ^ (-(d / 2)) * exp (-((eval x P.F / eval x P.U : ℝ) : ℂ)) := by
  simp [schwingerJet, schwingerNumerator]

private theorem eval_mapped_real (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    eval (fun a => (x a : ℂ)) (map ofRealHom P) = (eval x P : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp ofRealHom x P).symm

private theorem hasDerivAt_complex_eval_update (R : MvPolynomial (Fin N) ℂ)
    (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t => eval (fun a => (Function.update x i t a : ℂ)) R)
      (eval (fun a => (x a : ℂ)) (pderiv i R)) (x i) := by
  classical
  have hd (a : Fin N) :
      HasDerivAt (fun t : ℝ => (Function.update x i t a : ℂ))
        (if a = i then 1 else 0) (x i) := by
    by_cases h : a = i
    · subst a
      simpa only [Function.update_self, ite_true, ofReal_one, id_eq] using
        (hasDerivAt_id (x i)).ofReal_comp
    · simpa only [Function.update_of_ne h, ite_eq_right h] using
        (hasDerivAt_const (x i) (x a : ℂ))
  have h := hasDerivAt_eval_loopWick R hd
  rwa [Function.update_eq_self, Finset.sum_eq_single i, ite_eq_left rfl, one_mul] at h
  · intro j _ hj
    rw [ite_eq_right hj, zero_mul]
  · simp

/-- A negative derivative sends one Schwinger jet to the next. -/
theorem hasDerivAt_schwingerJet (P : FeynmanFamily N) (d : ℂ) (i : Fin N) (j : ℕ)
    {x : Fin N → ℝ} (hU : 0 < eval x P.U) :
    HasDerivAt (fun t => schwingerJet P d i j (Function.update x i t))
      (-schwingerJet P d i (j + 1) x) (x i) := by
  let R := schwingerNumerator P d i j
  let c : ℂ := d / 2 + 2 * j
  let u : ℂ := eval x P.U
  let f : ℂ := eval x P.F
  let u' : ℂ := eval x (pderiv i P.U)
  let f' : ℂ := eval x (pderiv i P.F)
  let r := eval (fun a => (x a : ℂ)) R
  let r' := eval (fun a => (x a : ℂ)) (pderiv i R)
  have hu0 : u ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  have huDer := (hasDerivAt_eval_update P.U x i (x i)).ofReal_comp
  have hfDer := (hasDerivAt_eval_update P.F x i (x i)).ofReal_comp
  simp only [Function.update_eq_self] at huDer hfDer
  have hu₀ : (eval (Function.update x i (x i)) P.U : ℂ) ≠ 0 := by
    simpa only [Function.update_eq_self] using hu0
  have hquot := (hfDer.div huDer hu₀).neg.cexp
  have hc : (eval (Function.update x i (x i)) P.U : ℂ) ∈ slitPlane := by
    rw [Function.update_eq_self]
    exact ofReal_mem_slitPlane.mpr hU
  have hpow := (Complex.hasStrictDerivAt_cpow_const (c := -c) hc).hasDerivAt.comp (x i) huDer
  simp only [Function.comp_def, Function.update_eq_self] at hpow hquot
  have hh := ((hasDerivAt_complex_eval_update R x i).mul hpow).mul hquot
  refine hh.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, Function.update_eq_self]
    change (r' * u ^ (-c) + r * ((-c) * u ^ (-c - 1) * u')) * exp (-(f / u)) +
        r * u ^ (-c) * (exp (-(f / u)) * -((f' * u - f * u') / u ^ 2)) =
      -schwingerJet P d i (j + 1) x
    have hc' : -(d / 2 + 2 * ((j + 1 : ℕ) : ℂ)) = -c - 2 := by dsimp [c]; push_cast; ring
    simp only [schwingerJet, schwingerNumerator, map_add, map_sub, map_mul, map_pow,
      eval_C, eval_mapped_real, hc', ofReal_div]
    change _ = -((0 - u ^ 2 * r' + (c * u * u' + u * f' - f * u') * r) *
      u ^ (-c - 2) * exp (-(f / u)))
    rw [cpow_sub (-c) 2 hu0, cpow_two, cpow_sub (-c) 1 hu0, cpow_one]
    field_simp
    ring
  · simp only [schwingerJet, ofReal_div, Pi.mul_apply, Pi.neg_apply, Pi.div_apply, R, c]

/-- Every Schwinger jet is measurable. -/
theorem measurable_schwingerJet (P : FeynmanFamily N) (d : ℂ) (i : Fin N) (j : ℕ) :
    Measurable (schwingerJet P d i j) := by
  unfold schwingerJet
  have hu : Measurable fun x : Fin N → ℝ => eval x P.U := (continuous_eval P.U).measurable
  have hf : Measurable fun x : Fin N → ℝ => eval x P.F := (continuous_eval P.F).measurable
  refine Measurable.mul (Measurable.mul ?_ ((measurable_ofReal.comp hu).pow_const _)) ?_
  · exact (continuous_eval _).measurable.comp
      (Measurable.of_eval fun a => measurable_ofReal.comp (measurable_pi_apply a))
  · exact ((measurable_ofReal.comp (hf.div hu)).neg).cexp

private theorem exists_exp_neg_le_rpow (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → Real.exp (-q) ≤ C * (1 + q) ^ (-b) := by
  let n := ⌈b⌉₊
  let C := Real.exp 1 * n.factorial
  refine ⟨C, by dsimp [C]; positivity, fun q hq => ?_⟩
  have hq' : 0 < 1 + q := by positivity
  have h1 : (1 + q) ^ b ≤ (1 + q) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil b)
  have hn := Real.pow_div_factorial_le_exp (1 + q) hq'.le n
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have h2 := (div_le_iff₀ hfac).mp hn
  rw [Real.exp_add] at h2
  rw [Real.rpow_neg hq'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hq' _)]
  calc
    Real.exp (-q) * (1 + q) ^ b ≤ Real.exp (-q) * (Real.exp 1 * Real.exp q * n.factorial) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = C := by
      rw [show ∀ x y z w : ℝ, x * (y * z * w) = (x * z) * (y * w) by intros; ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem norm_schwinger_factor_le (p : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : ℝ, 0 < u → 0 ≤ f →
      ‖(u : ℂ) ^ (-p) * exp (-((f / u : ℝ) : ℂ))‖ ≤ C * ‖((u + f : ℝ) : ℂ) ^ (-p)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_exp_neg_le_rpow p.re
  refine ⟨C, hC, fun u f hu hf => ?_⟩
  have hg : 0 < u + f := add_pos_of_pos_of_nonneg hu hf
  have hq : 0 ≤ f / u := div_nonneg hf hu.le
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos hg,
    neg_re, norm_exp, neg_re, ofReal_re]
  calc
    u ^ (-p.re) * Real.exp (-(f / u)) ≤ u ^ (-p.re) * (C * (1 + f / u) ^ (-p.re)) :=
      mul_le_mul_of_nonneg_left (hbound _ hq) (Real.rpow_nonneg hu.le _)
    _ = C * (u + f) ^ (-p.re) := by
      rw [mul_left_comm, ← Real.mul_rpow hu.le (by positivity)]
      congr 2
      field_simp

private theorem totalDegree_sub_le (A B : MvPolynomial (Fin N) ℂ) :
    (A - B).totalDegree ≤ max A.totalDegree B.totalDegree := by
  rw [sub_eq_add_neg]
  simpa only [totalDegree_neg] using totalDegree_add A (-B)

private noncomputable def schwingerDegreeBound (P : FeynmanFamily N) (i : Fin N) : ℕ :=
  2 * (map ofRealHom P.U).totalDegree + (map ofRealHom P.F).totalDegree +
    (map ofRealHom (pderiv i P.U)).totalDegree + (map ofRealHom (pderiv i P.F)).totalDegree

private theorem totalDegree_schwingerNumerator (P : FeynmanFamily N) (d : ℂ) (i : Fin N)
    (j : ℕ) :
    (schwingerNumerator P d i j).totalDegree ≤ j * schwingerDegreeBound P i := by
  induction j with
  | zero => simp [schwingerNumerator]
  | succ j ih =>
    let U := map ofRealHom P.U
    let F := map ofRealHom P.F
    let U' := map ofRealHom (pderiv i P.U)
    let F' := map ofRealHom (pderiv i P.F)
    let R := schwingerNumerator P d i j
    let A := C (d / 2 + 2 * j) * U * U' + U * F' - F * U'
    let B := schwingerDegreeBound P i
    have hB : B = 2 * U.totalDegree + F.totalDegree + U'.totalDegree + F'.totalDegree := rfl
    have hA : A.totalDegree ≤ B := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · have h1 := totalDegree_mul (C (d / 2 + 2 * j)) U
          have h2 := totalDegree_mul (C (d / 2 + 2 * j) * U) U'
          rw [totalDegree_C] at h1
          omega
        · have h2 := totalDegree_mul U F'
          omega
      · have h2 := totalDegree_mul F U'
        omega
    have hR : (pderiv i R).totalDegree ≤ R.totalDegree :=
      (QED.Integration.LoopWick.loopWick_pderiv_totalDegree_le R i).trans (Nat.sub_le _ _)
    have h1 := totalDegree_mul (U ^ 2) (pderiv i R)
    have h2 := totalDegree_pow U 2
    have h3 := totalDegree_mul A R
    change R.totalDegree ≤ j * B at ih
    change ((0 - U ^ 2 * pderiv i R) + A * R).totalDegree ≤ (j + 1) * B
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h4 := totalDegree_sub_le 0 (U ^ 2 * pderiv i R)
      rw [totalDegree_zero, zero_max] at h4
      rw [Nat.add_mul, one_mul]
      omega
    · rw [Nat.add_mul, one_mul]
      omega

/-- A fixed bound on the monomial exponents of all derivative numerators, uniform in dimension. -/
theorem exists_schwingerJet_lp_shifts (P : FeynmanFamily N) (i : Fin N) (J : ℕ) :
    ∃ B : ℕ, ∀ (ν : Fin N → ℂ) (d : ℂ) (j : ℕ), j ≤ J →
      (∀ x ∈ posOrthant N, 0 < eval x P.U) →
      (∀ x ∈ posOrthant N, 0 ≤ eval x P.F) →
      (∀ α : Fin N →₀ ℕ, (∀ a, α a ≤ B) →
        LPConvergent P.lpPoly (shiftExp ν α) (d + 4 * j)) →
      IntegrableOn (fun x => (∏ a, (x a : ℂ) ^ (ν a - 1)) * schwingerJet P d i j x)
        (posOrthant N) := by
  refine ⟨J * schwingerDegreeBound P i, fun ν d j hj hu hf hLP => ?_⟩
  classical
  let R := schwingerNumerator P d i j
  let p : ℂ := d / 2 + 2 * j
  let w (x : Fin N → ℝ) := ∏ a, (x a : ℂ) ^ (ν a - 1)
  let K (x : Fin N → ℝ) := (eval x P.U : ℂ) ^ (-p) *
    exp (-((eval x P.F / eval x P.U : ℝ) : ℂ))
  obtain ⟨C, hC, hbound⟩ := norm_schwinger_factor_le p
  have hdeg : ∀ α ∈ R.support, ∀ a, α a ≤ J * schwingerDegreeBound P i := by
    intro α hα a
    refine le_trans ?_ ((le_totalDegree hα).trans
      ((totalDegree_schwingerNumerator P d i j).trans (Nat.mul_le_mul_right _ hj)))
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (α b)) (Finset.mem_univ a)
  have hterm : ∀ α ∈ R.support, IntegrableOn
      (fun x => (R.coeff α * ∏ a, (x a : ℂ) ^ (α a)) * w x * K x) (posOrthant N) := by
    intro α hα
    have hL := hLP α (hdeg α hα)
    refine (hL.norm.const_mul (‖R.coeff α‖ * C)).mono' ?_ ?_
    · have hu' := (continuous_eval P.U).measurable
      have hf' := (continuous_eval P.F).measurable
      have hxt (a : Fin N) : Measurable fun x : Fin N → ℝ => (x a : ℂ) :=
        measurable_ofReal.comp (measurable_pi_apply a)
      have hK : Measurable K :=
        ((measurable_ofReal.comp hu').pow_const _).mul
          ((measurable_ofReal.comp (hf'.div hu')).neg.cexp)
      exact (((Finset.measurable_prod _ fun a _ => (hxt a).pow_const _).const_mul _).mul
        (Finset.measurable_prod _ fun a _ => (hxt a).pow_const _)).mul
          hK |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx
      have he : (d + 4 * (j : ℂ)) / 2 = p := by dsimp [p]; ring
      rw [lpIntegrand_shiftExp _ ν α _ hx, lpIntegrand, he, FeynmanFamily.lpPoly, map_add]
      simp only [norm_mul]
      have hb := hbound (eval x P.U) (eval x P.F) (hu x hx) (hf x hx)
      have hg := mul_le_mul_of_nonneg_left hb
        (show 0 ≤ ‖R.coeff α‖ * ‖∏ a, (x a : ℂ) ^ (α a)‖ * ‖w x‖ by positivity)
      simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hg
  refine IntegrableOn.congr_fun (integrable_finsetSum R.support hterm) (fun x _ => ?_)
    (measurableSet_posOrthant N)
  simp only [← Finset.sum_mul, schwingerJet]
  rw [eval_eq' (fun a => (x a : ℂ)) (schwingerNumerator P d i j)]
  dsimp [R, w, K, p]
  ring

end QED.DimReg.LPLift
