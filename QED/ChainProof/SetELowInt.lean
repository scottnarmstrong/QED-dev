/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetERegCont
public import QED.ThreeLoopE.SetECtLift
import all QED.ChainProof.SetERegCont
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Convergence of the electron integrals of the counterterm factors

`integrable_term`: for lines with three photons and any number of electrons (`RcLines`), a monomial
times the Gaussian factor times a polynomial in the means and covariances is integrable over the
electrons, at fixed positive photon parameters and for every dimension with `0 ≤ Re d`. The bounds
are those of `tendsto_eInt`, at one dimension.
-/

public section

open Complex MeasureTheory Matrix
open QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss QED.ChainProof.SetEThree QED.ThreeLoopE.CtLift

namespace QED.ChainProof.SetECrossDom

/-- **The integrands of the counterterm factors are integrable over the electrons.** -/
theorem integrable_term {q : ℕ} (hq : 3 + q ≤ 9) {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    (h : RcLines (3 + q) L e) (k : Fin (3 + q) → ℕ) (P : MvPolynomial (Fin 10) ℤ) {d : ℂ}
    (hd : 0 ≤ d.re) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    IntegrableOn (fun y => term L e k P d (Fin.append a y)) (orth (Fin q)) := by
  have ha' := mem_orth.1 ha
  let β : (Fin q → ℝ) → Fin 9 → ℝ := fun y => extT (Fin.append a y)
  have hpos : ∀ y ∈ orth (Fin q), ∀ i, 0 < Fin.append a y i := fun y hy i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact ha' j
    · rw [Fin.append_right]; exact mem_orth.1 hy j
  have hβ0 : ∀ y ∈ orth (Fin q), ∀ i, 0 ≤ β y i := fun y hy i => by
    simp only [β, extT]; split_ifs; exacts [(hpos y hy _).le, le_rfl]
  let m : ℝ := min (a 0 * a 1 * a 2) 1
  have hm : 0 < m := lt_min (mul_pos (mul_pos (ha' 0) (ha' 1)) (ha' 2)) one_pos
  have hU : ∀ y ∈ orth (Fin q), m ≤ gU L (β y) := fun y hy => by
    refine (min_le_left _ _).trans (le_of_eq_of_le ?_ (rc_gU_ge h (hβ0 y hy)))
    have hv : ∀ i : Fin 3, β y (i.castLE (by decide)) = a i := fun i => by
      have hi : i.val < 3 + q := by omega
      simp only [β, extT, Fin.val_castLE, hi, dite_true]
      exact Fin.append_left a y i
    rw [← hv 0, ← hv 1, ← hv 2]
    rfl
  have hF : ∀ y ∈ orth (Fin q), 5 / 9 * ∑ j, y j - 1 / 9 * ∑ i, a i ≤
      gF L e (β y) / gU L (β y) := fun y hy => by
    refine le_of_eq_of_le ?_ (rc_exponent h (hβ0 y hy) (fun i hi => by
      simp only [β, extT, not_lt.2 hi, dite_false]) (hm.trans_le (hU y hy)))
    rw [rc_extT_sum hq, Fin.sum_univ_add]
    have e1 : ∀ i : Fin 3, ((Fin.castAdd q i).castLE hq).val < 3 := fun i => i.2
    have e2 : ∀ j : Fin q, ¬ ((Fin.natAdd 3 j).castLE hq).val < 3 := fun j => by simp
    simp only [Fin.append_left, Fin.append_right, e1, e2, ite_true, ite_false, ← Finset.sum_mul]
    ring
  -- the polynomial part
  let ι := {y : Fin q → ℝ // y ∈ orth (Fin q)}
  let w : ι → ℝ := fun p => 1 + ∑ j, p.1 j
  have hs : ∀ y ∈ orth (Fin q), ∀ j, 0 ≤ y j := fun y hy j => (mem_orth.1 hy j).le
  have hw : ∀ p, 1 ≤ w p := fun p =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hs _ p.2 j)
  have hbα : ∀ i, RcBdd w fun p : ι => ((Fin.append a p.1 i : ℝ) : ℂ) := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact .const _
    · simp only [Fin.append_right]
      refine ⟨1, 1, zero_le_one, fun p => ?_⟩
      rw [norm_real, Real.norm_of_nonneg (hs _ p.2 j), one_mul, pow_one]
      exact (Finset.single_le_sum (fun i _ => hs _ p.2 i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hbβ : ∀ i, RcBdd w fun p : ι => (β p.1 i : ℂ) := fun i => by
    simp only [β, extT]
    split_ifs
    · exact hbα _
    · exact .const _
  obtain ⟨K, N, hK, hB⟩ := (RcBdd.prod hw Finset.univ fun i => (hbα i).pow hw (k i)).mul hw
    (rc_aeval (p := RcBdd w) RcBdd.const (fun _ _ h1 h2 => h1.add hw h2)
      (fun _ _ h1 h2 => h1.mul hw h2)
      (rc_bdd_gPt L e hw hbβ (.const d) hm fun p => hU _ p.2) P)
  -- the majorant
  let K' : ℝ := K * ((18 / 5) ^ N * N.factorial) * m ^ (-d.re / 2) *
    Real.exp (5 / 18 + 1 / 9 * ∑ i, a i)
  have hint : IntegrableOn (fun y : Fin q → ℝ => K' * ∏ j, Real.exp (-(5 / 18) * y j))
      (orth (Fin q)) := by
    refine Integrable.const_mul ?_ _
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ => exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hdom : ∀ y ∈ orth (Fin q), ‖term L e k P d (Fin.append a y)‖ ≤
      K' * ∏ j, Real.exp (-(5 / 18) * y j) := fun y hy => by
    have hB' := hB ⟨y, hy⟩
    have hUp := hm.trans_le (hU y hy)
    have hc : ‖(gU L (β y) : ℂ) ^ (-d / 2)‖ ≤ m ^ (-d.re / 2) := by
      rw [norm_cpow_eq_rpow_re_of_pos hUp]
      have he : (-d / 2).re = -d.re / 2 := by simp
      rw [he]
      exact Real.rpow_le_rpow_of_nonpos hm (hU y hy) (by linarith)
    set S := ∑ j, y j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hs y hy j
    have hp : (1 + S) ^ N ≤ (18 / 5) ^ N * N.factorial * Real.exp (5 / 18 * (1 + S)) := by
      have h1 := Real.pow_div_factorial_le_exp (5 / 18 * (1 + S)) (by positivity) N
      rw [div_le_iff₀ (by positivity), mul_pow] at h1
      calc (1 + S) ^ N = (18 / 5) ^ N * ((5 / 18) ^ N * (1 + S) ^ N) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (18 / 5) ^ N * (Real.exp (5 / 18 * (1 + S)) * N.factorial) := by gcongr
        _ = _ := by ring
    have hE : Real.exp (-(gF L e (β y) / gU L (β y))) ≤
        Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S) := Real.exp_le_exp.2 (by linarith [hF y hy])
    have hprod : ∏ j, Real.exp (-(5 / 18) * y j) = Real.exp (-(5 / 18) * S) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
    rw [term, hprod, mul_right_comm, norm_mul, gGauss,
      norm_mul ((gU L (extT (Fin.append a y)) : ℂ) ^ (-d / 2)), norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ (K * (1 + S) ^ N) * (m ^ (-d.re / 2) *
          Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by
          refine mul_le_mul hB' (mul_le_mul hc hE (Real.exp_pos _).le (by positivity))
            (by positivity) (by positivity)
      _ ≤ (K * ((18 / 5) ^ N * N.factorial * Real.exp (5 / 18 * (1 + S)))) *
          (m ^ (-d.re / 2) * Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by gcongr
      _ = K * ((18 / 5) ^ N * N.factorial) * m ^ (-d.re / 2) *
          (Real.exp (5 / 18 * (1 + S)) * Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by ring
      _ = K' * Real.exp (-(5 / 18) * S) := by
          rw [← Real.exp_add]
          simp only [K']
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
          congr 2
          ring
  have hβm : Measurable β := rc_measurable_extT a
  have hg : Measurable fun y : Fin q → ℝ => (∏ i, ((Fin.append a y i : ℝ) : ℂ) ^ k i) *
      gGauss L e d (β y) * MvPolynomial.aeval (gPt L e d (β y)) P := by
    refine .mul (.mul (Finset.measurable_fun_prod _ fun i _ => .pow_const ?_ _) ?_) ?_
    · refine measurable_ofReal.comp ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact measurable_const
      · simp only [Fin.append_right]; exact measurable_pi_apply j
    · have h1 := (rc_continuous_gU L).measurable.comp hβm
      have h2 := (rc_measurable_gF L e).comp hβm
      exact ((measurable_ofReal.comp h1).pow_const _).mul
        (measurable_ofReal.comp (Real.measurable_exp.comp (h2.div h1).neg))
    · exact rc_aeval (p := Measurable) (fun _ => measurable_const) (fun _ _ => .add)
        (fun _ _ => .mul) (fun j => (rc_measurable_gPt L e d j).comp hβm) P
  exact Integrable.mono' hint hg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_orth).mono fun y hy => hdom y hy)

end QED.ChainProof.SetECrossDom
