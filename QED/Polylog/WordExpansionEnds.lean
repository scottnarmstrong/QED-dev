/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionDecay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-variable functions of the class from their two ends

`WexpE.of_near`: a continuous function that is exponentially near a polynomial at both ends is in
the class. With it come the closure properties of `WexpReg`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {h g : ℝ → ℝ}

/-- **A continuous function with polynomial behaviour at both ends is in the class.** -/
theorem WexpE.of_near (hc : Continuous h) {p q : Polynomial ℝ} (hp : ReparNear h p)
    (hq : ReparNear (fun Y => h (-Y)) q) : WexpE h := by
  set σ : ℝ → ℝ := fun X => exp X * (exp X + 1)⁻¹ with hσ
  have hσE : WexpE σ := wexpE_kernel one_pos
  have hσc : Continuous σ := by
    refine continuous_exp.mul (Continuous.inv₀ (by fun_prop) fun X => ?_)
    have := exp_pos X
    positivity
  have hσ1 (X : ℝ) : |1 - σ X| ≤ exp (-X) := by
    have h0 := exp_pos X
    have : 1 - σ X = (exp X + 1)⁻¹ := by simp only [hσ]; field_simp; ring
    rw [this, abs_of_pos (by positivity), exp_neg]
    exact inv_anti₀ h0 (by linarith)
  have hσ0 (X : ℝ) : |σ X| ≤ exp X := by
    have h0 := exp_pos X
    simp only [hσ]
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right h0.le (inv_le_one_of_one_le₀ (by linarith))
  set q' : Polynomial ℝ := q.comp (-.X) with hq'
  have hqe (X : ℝ) : q'.eval X = q.eval (-X) := by simp [hq']
  set r : ℝ → ℝ := fun X => h X - (σ X * p.eval X + (1 - σ X) * q'.eval X) with hr
  have n1 : ReparNear (fun X => 1 - σ X) 0 :=
    ⟨1, 1, one_pos, zero_le_one, fun X _ => by simpa using hσ1 X⟩
  have n0 : ReparNear (fun X => σ (-X)) 0 :=
    ⟨1, 1, one_pos, zero_le_one, fun X _ => by simpa using hσ0 (-X)⟩
  have r1 : ReparNear r 0 := by
    have := (hp.add ((reparNear_poly (-p)))).add
      (n1.mul ((reparNear_poly p).add (reparNear_poly (-q'))))
    simp only [zero_mul, add_zero, add_neg_cancel] at this
    refine this.congr' fun X _ => ?_
    simp only [hr, Polynomial.eval_neg]
    ring
  have r2 : ReparNear (fun Y => r (-Y)) 0 := by
    have := (hq.add ((reparNear_poly (-q)))).add
      (n0.mul ((reparNear_poly q).add (reparNear_poly (-(p.comp (-.X))))))
    simp only [zero_mul, add_zero, add_neg_cancel] at this
    refine this.congr' fun X _ => ?_
    simp only [hr, hqe, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X, neg_neg]
    ring
  have hrc : Continuous r := hc.sub ((hσc.mul p.continuous).add
    ((continuous_const.sub hσc).mul q'.continuous))
  have hrE : WexpE r := by
    obtain ⟨ε, A, hε, hA, h1⟩ := r1
    obtain ⟨δ, B, hδ, hB, h2⟩ := r2
    have hb (X : ℝ) : |r X| ≤ (A + B) * exp (-min ε δ * |X|) := by
      rcases le_total 0 X with h0 | h0
      · have := h1 X h0
        rw [Polynomial.eval_zero, sub_zero] at this
        rw [abs_of_nonneg h0]
        refine this.trans (mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le (by linarith))
        nlinarith [min_le_left ε δ]
      · have := h2 (-X) (by linarith)
        beta_reduce at this
        rw [Polynomial.eval_zero, sub_zero, neg_neg] at this
        rw [abs_of_nonpos h0]
        refine this.trans (mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le (by linarith))
        nlinarith [min_le_right ε δ]
    have h3 := WexpFam.of_bound (f := fun X Y => r X * exp (-min ε δ * Y))
      ((hrc.measurable.comp measurable_fst).mul (by fun_prop)) (fun Y _ => by fun_prop)
      (lt_min hε hδ) (add_nonneg hA hB) fun X Y _ => by
        rw [abs_mul, abs_of_pos (exp_pos _), sub_eq_add_neg, exp_add, ← mul_assoc, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (hb X) (exp_pos _).le
    simpa using WexpE.of_fam h3
  have h4 := hrE.add ((hσE.mul (.poly p)).add
    (((WexpE.const 1).add ((WexpE.const (-1)).mul hσE)).mul (.poly q')))
  convert h4 using 2 with X
  simp only [hr]
  ring

theorem WexpReg.add (hh : WexpReg h) (hg : WexpReg g) : WexpReg fun T => h T + g T := by
  obtain ⟨h1, h', h2, h3⟩ := hh
  obtain ⟨g1, g', g2, g3⟩ := hg
  exact ⟨h1.add g1, _, h2.add g2, fun T => HasDerivAt.fun_add (h3 T) (g3 T)⟩

theorem WexpReg.mul (hh : WexpReg h) (hg : WexpReg g) : WexpReg fun T => h T * g T := by
  obtain ⟨h1, h', h2, h3⟩ := hh
  obtain ⟨g1, g', g2, g3⟩ := hg
  exact ⟨h1.mul g1, _, (h2.mul g1).add (h1.mul g2), fun T => HasDerivAt.fun_mul (h3 T) (g3 T)⟩

theorem WexpReg.const (c : ℝ) : WexpReg fun _ => c :=
  ⟨.const c, _, .const 0, fun T => hasDerivAt_const T c⟩

theorem WexpReg.id : WexpReg fun T => T := ⟨.id, _, .const 1, fun T => hasDerivAt_id T⟩

theorem WexpReg.const_mul (hh : WexpReg h) (c : ℝ) : WexpReg fun T => c * h T :=
  (WexpReg.const c).mul hh

theorem WexpReg.pow (hh : WexpReg h) (n : ℕ) : WexpReg fun T => h T ^ n := by
  induction n with
  | zero => simpa using WexpReg.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hh

theorem WexpReg.list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} (hF : ∀ b ∈ L, WexpReg (F b)) :
    WexpReg fun T => (L.map (F · T)).sum := by
  induction L with
  | nil => simpa using WexpReg.const 0
  | cons b L ih =>
    simpa using (hF b List.mem_cons_self).add (ih fun c hc => hF c (List.mem_cons_of_mem _ hc))

end QED.Polylog

end
