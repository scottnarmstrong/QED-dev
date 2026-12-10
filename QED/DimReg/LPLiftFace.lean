/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LPLiftAnalytic
public import QED.DimReg.LPLiftOrthant
import QED.DimReg.ThreeLoopFace8Thm
import QED.DimReg.TwoLoopBridgeLP
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Mellin continuation in the last coordinate

The Mellin transform of a kernel with integrable signed derivatives extends through
a nonpositive integer. The continuation is defined by a shifted moment, and its
value at that integer is a boundary integral. The strip is determined by the
available moments.
-/

public section

open Complex Set MeasureTheory Metric Filter
open QED.DimReg.ThreeLoop (integral_posOrthant_deriv_last)
open QED.DimReg.LPChange (cpow_ofReal_pos)

namespace QED.DimReg.LPLift

variable {N : ℕ}

/-- The Mellin weight in the last coordinate, with the other weights absorbed in the kernel. -/
@[expose] noncomputable def lastMellinWeight (s : ℂ) (x : Fin (N + 1) → ℝ) : ℂ :=
  (x (Fin.last N) : ℂ) ^ (s - 1)

/-- The Gamma-normalized moment of a kernel with a Mellin parameter in the last coordinate. -/
@[expose] noncomputable def lastMellin (f : (Fin (N + 1) → ℝ) → ℂ) (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * ∫ x in posOrthant (N + 1), lastMellinWeight s x * f x

private theorem analytic_lastMellin {f : (Fin (N + 1) → ℝ) → ℂ} (hm : Measurable f)
    {A B : ℝ}
    (hi : ∀ a : ℝ, A < a → a < B →
      IntegrableOn (fun x => lastMellinWeight a x * f x) (posOrthant (N + 1))) :
    AnalyticOnNhd ℂ (lastMellin f) {s | A < s.re ∧ s.re < B} := by
  let V : Set ℂ := {s | A < s.re ∧ s.re < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hI : AnalyticOnNhd ℂ
      (fun s => ∫ x in posOrthant (N + 1), lastMellinWeight s x * f x) V := by
    refine analyticOnNhd_integral_of_dominated hV (fun s _ => ?_) ?_ ?_
    · exact (((measurable_ofReal.comp (measurable_pi_apply _)).pow_const _).mul
        hm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant (N + 1))] with x hx s _
      have ht := (mem_posOrthant.mp hx) (Fin.last N)
      unfold lastMellinWeight
      simp only [cpow_ofReal_pos ht]
      fun_prop
    · intro s hs
      have hs' : A < s.re ∧ s.re < B := hs
      let r := min (s.re - A) (B - s.re) / 2
      have hr : 0 < r :=
        div_pos (lt_min (sub_pos.mpr hs'.1) (sub_pos.mpr hs'.2)) (by norm_num)
      have hr₁ : r ≤ (s.re - A) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr₂ : r ≤ (B - s.re) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      let a := s.re - r
      let b := s.re + r
      refine ⟨r, hr, fun x => ‖lastMellinWeight a x * f x‖ + ‖lastMellinWeight b x * f x‖,
        (hi a (by dsimp [a]; linarith [hs'.1]) (by dsimp [a]; linarith [hs'.2])).norm.add
          (hi b (by dsimp [b]; linarith [hs'.1]) (by dsimp [b]; linarith [hs'.2])).norm, ?_⟩
      intro z hz
      have hz' : |z.re - s.re| < r := by
        have hle : |(z - s).re| ≤ ‖z - s‖ := abs_re_le_norm _
        rw [mem_ball, dist_eq_norm] at hz
        simpa only [sub_re] using hle.trans_lt hz
      have hzlo : a ≤ z.re := by dsimp [a]; linarith [(abs_lt.mp hz').1]
      have hzhi : z.re ≤ b := by dsimp [b]; linarith [(abs_lt.mp hz').2]
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant (N + 1))] with x hx
      have ht := (mem_posOrthant.mp hx) (Fin.last N)
      simp only [lastMellinWeight, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
        sub_re, one_re, ofReal_re]
      by_cases h : x (Fin.last N) ≤ 1
      · have hbnd := Real.rpow_le_rpow_of_exponent_ge ht h (sub_le_sub_right hzlo 1)
        exact (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))
      · have hbnd := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (sub_le_sub_right hzhi 1)
        exact (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))
  intro s hs
  unfold lastMellin
  have hΓ : AnalyticAt ℂ (fun z => (Gamma z)⁻¹) s := by
    simpa only [one_div] using differentiable_one_div_Gamma.analyticAt s
  exact hΓ.mul (hI s hs)

private theorem lastMellin_step {f g : (Fin (N + 1) → ℝ) → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hd : ∀ w ∈ posOrthant N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun v => f (Fin.snoc w v)) (-g (Fin.snoc w t)) t)
    (hf : IntegrableOn (fun x => lastMellinWeight s x * f x) (posOrthant (N + 1)))
    (hg : IntegrableOn (fun x => lastMellinWeight (s + 1) x * g x) (posOrthant (N + 1))) :
    lastMellin f s = lastMellin g (s + 1) := by
  have hd' : ∀ x ∈ posOrthant (N + 1),
      HasDerivAt (fun v => f (Function.update x (Fin.last N) v))
        (-g x) (x (Fin.last N)) := by
    intro x hx
    have hw : Fin.init x ∈ posOrthant N := mem_posOrthant.mpr fun i => mem_posOrthant.mp hx _
    have ht := (mem_posOrthant.mp hx) (Fin.last N)
    have hu (v : ℝ) : Function.update x (Fin.last N) v = Fin.snoc (Fin.init x) v := by
      nth_rw 1 [← Fin.snoc_init_self x]
      exact Fin.update_snoc_last _ _ _
    simpa only [hu, Fin.snoc_init_self] using hd _ hw _ ht.le
  have hg' : IntegrableOn (fun x => (x (Fin.last N) : ℂ) ^ s * -g x)
      (posOrthant (N + 1)) := by
    simpa only [lastMellinWeight, add_sub_cancel_right, Pi.neg_def, mul_neg] using hg.neg
  simpa only [lastMellin, lastMellinWeight, add_sub_cancel_right, neg_neg] using
    orthant_gamma_step (Fin.last N) hs hd' hf hg'

/-- The first k+1 negative last-coordinate derivatives give the Mellin continuation.
The available moments determine the upper end of the strip. At the nonpositive
integer the value is the integral of the kth signed derivative on the face. -/
theorem lastMellin_shifted_face (D : ℕ → (Fin (N + 1) → ℝ) → ℂ) (k : ℕ) {M : ℝ}
    (hM : 0 < M) (hm : Measurable (D (k + 1)))
    (hd : ∀ j ≤ k, ∀ w ∈ posOrthant N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun v => D j (Fin.snoc w v)) (-D (j + 1) (Fin.snoc w t)) t)
    (hi : ∀ j ≤ k + 1, ∀ s : ℂ, 0 < s.re → s.re < M + k + 1 →
      IntegrableOn (fun x => lastMellinWeight s x * D j x) (posOrthant (N + 1))) :
    AnalyticOnNhd ℂ (fun s => lastMellin (D (k + 1)) (s + ((k + 1 : ℕ) : ℂ)))
      {s | -(k : ℝ) - 1 < s.re ∧ s.re < M} ∧
    (∀ s : ℂ, 0 < s.re → s.re < M →
      lastMellin (D 0) s = lastMellin (D (k + 1)) (s + ((k + 1 : ℕ) : ℂ))) ∧
    (lastMellin (D (k + 1)) (-(k : ℂ) + ((k + 1 : ℕ) : ℂ)) =
      ∫ w in posOrthant N, D k (Fin.snoc w 0)) := by
  have h0 := Nat.cast_nonneg (α := ℝ) k
  refine ⟨?_, ?_, ?_⟩
  · have hh := analytic_lastMellin hm (A := 0) (B := M + k + 1)
      (fun a ha hb => hi (k + 1) le_rfl a (by simpa) (by simpa))
    intro s hs
    have hs' : -(k : ℝ) - 1 < s.re ∧ s.re < M := hs
    have hsx : s + ((k + 1 : ℕ) : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < M + k + 1} := by
      simp only [mem_ofPred_eq, add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
      constructor <;> linarith [hs'.1, hs'.2]
    have hcomp : AnalyticAt ℂ (fun z : ℂ => z + ((k + 1 : ℕ) : ℂ)) s :=
      analyticAt_id.add analyticAt_const
    exact (hh _ hsx).comp (f := fun z : ℂ => z + ((k + 1 : ℕ) : ℂ)) hcomp
  · intro s hsp hsM
    have hiter : ∀ j ≤ k + 1, lastMellin (D 0) s = lastMellin (D j) (s + (j : ℂ)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hx : j ≤ k := by omega
        have hcast : (j : ℝ) ≤ k := by exact_mod_cast hx
        have hj₁ : 0 < (s + (j : ℂ)).re := by
          simp only [add_re, natCast_re]
          positivity
        have hj₂ : (s + (j : ℂ)).re < M + k + 1 := by
          simp only [add_re, natCast_re]
          linarith
        have hj₃ : (s + (j : ℂ) + 1).re < M + k + 1 := by
          simp only [add_re, natCast_re, one_re]
          linarith
        have hj₄ : 0 < (s + (j : ℂ) + 1).re := by
          rw [add_re, one_re]
          positivity
        rw [ih (by omega), Nat.cast_succ, ← add_assoc]
        exact lastMellin_step hj₁ (hd j hx) (hi j (by omega) _ hj₁ hj₂)
          (hi (j + 1) hj _ hj₄ hj₃)
    exact hiter _ le_rfl
  · have hOne : -(k : ℂ) + ((k + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
    have hInt : ∀ j ≤ k + 1, IntegrableOn (D j) (posOrthant (N + 1)) := by
      intro j hj
      simpa only [lastMellinWeight, sub_self, cpow_zero, one_mul] using
        hi j hj 1 (by simp) (by rw [one_re]; linarith)
    have hNeg : IntegrableOn (fun x => -D (k + 1) x) (posOrthant (N + 1)) := by
      simpa only [Pi.neg_def] using (hInt _ le_rfl).neg
    have hFace := (integral_posOrthant_deriv_last (hd k le_rfl) (hInt k (by omega)) hNeg).2
    rw [hOne, lastMellin, Gamma_one, inv_one, one_mul]
    rw [integral_neg] at hFace
    simpa only [lastMellinWeight, sub_self, cpow_zero, one_mul] using neg_injective hFace

end QED.DimReg.LPLift
