/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRows
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Variable Laurent shifts and exact base rows -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Filter Topology Finset
open QED.FourLoop.Ends (theta)
open QED.FourLoop.Passage (isGoodEnd_zero)

noncomputable section

variable {N : ℕ}

private theorem analytic_eval (P : ℝ[X]) : AnalyticAt ℝ (fun t : ℝ => P.eval t) 0 := by
  exact AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P 0 (by simp)

/-- A common power of the variable can be cancelled from a representation. -/
theorem Rep.unshift {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s M b : ℕ}
    {R : Fin N → ℝ[X]} (h : Rep H Y (s+b) (M+b) (fun j => X^b * R j)) :
    Rep H Y s M R := by
  obtain ⟨ρ, hρ, heq⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [heq, isGoodEnd_zero.pos] with t ht hpos
  apply mul_left_cancel₀ (pow_ne_zero b hpos.ne')
  rw [mul_sum, ← mul_assoc, mul_comm (t^b) (t^s), ← pow_add, ht]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_pow, eval_X, pow_add]
  ring

/-- A Laurent row can use a smaller shift `d` than the uniform Euler pole bound `p`.
The error in the unscaled row loses `p` orders. The additional common power `sh` can be removed. -/
theorem shifted_step {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s snew p d sh M Mnew : ℕ}
    {D L : Fin N → ℝ[X]} {v : Fin N → ℕ} {A : Fin N → Fin N → ℝ[X]}
    {R q Rnew : Fin N → ℝ[X]}
    (hrep : Rep H Y s (s+M) R)
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : System H p D (fun j l => X^(p+1-v j) * A j l))
    (hunit : ∀ j, (D j).eval 0 ≠ 0)
    (hfact : ∀ j, L j = X^(v j) * D j) (hv : ∀ j, v j ≤ p+1)
    (hd : d ≤ p) (hsh : snew + sh = s+d) (hM : Mnew+p ≤ M)
    (hq : ∀ j, X^(s+d+Mnew+v j) ∣ L j * q j - X^(d+1) * R j)
    (hnew : ∀ l, X^(s+d+Mnew) ∣ X^d * (X * derivative (R l) - C (s : ℝ) * R l) +
      ∑ j, q j * A j l - X^sh * Rnew l) : Rep H (theta Y) snew (snew+Mnew) Rnew := by
  let b := p-d+sh
  have hb : snew+b = s+p := by dsimp [b]; omega
  have hK : snew+Mnew+b = s+p+Mnew := by omega
  apply Rep.unshift (b := b)
  rw [hb, hK]
  refine step_same (q := fun j => X^(p-d) * q j) (hrep.weaken (by omega)) hH hY hsys hunit
    (fun j => ?_) (fun l => ?_)
  · obtain ⟨w, hw⟩ := hq j
    refine ⟨w, mul_left_cancel₀ (pow_ne_zero (v j) X_ne_zero) ?_⟩
    have hB : v j + (p+1-v j) = p+1 := by have := hv j; omega
    have hP : p-d+(d+1) = p+1 := by omega
    calc
      _ = X^(p-d) * (L j * q j - X^(d+1) * R j) := by
        rw [hfact j, mul_sub, mul_sub, ← mul_assoc (X^(v j)) (X^(p+1-v j)), ← pow_add, hB]
        rw [← mul_assoc (X^(p-d)) (X^(d+1)), ← pow_add, hP]
        ring
      _ = _ := by
        rw [hw, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
        congr 2; omega
  · obtain ⟨w, hw⟩ := hnew l
    refine ⟨w, ?_⟩
    have hP : p-d+d = p := by omega
    calc
      _ = X^(p-d) * (X^d * (X * derivative (R l) - C (s : ℝ) * R l) +
          ∑ j, q j * A j l - X^sh * Rnew l) := by
        have hpower : (X : ℝ[X])^(p-d) * X^d = X^p := by rw [← pow_add,hP]
        simp only [mul_sub, mul_add, mul_sum, b, pow_add]
        rw [← hpower]
        simp only [mul_assoc]
      _ = _ := by rw [hw, ← mul_assoc, ← pow_add]; congr 2; omega

/-- A row known exactly with a polynomial lead is a Laurent approximation when its
cross products agree to precision `K` plus the valuation of the lead. -/
theorem base {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s K v : ℕ}
    {L D : ℝ[X]} {R g : Fin N → ℝ[X]}
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), L.eval t * Y t = ∑ j, (g j).eval t * H t j)
    (hfact : L = X^v * D) (hunit : D.eval 0 ≠ 0)
    (hcheck : ∀ j, X^(K+v) ∣ L * R j - X^s * g j) : Rep H Y s K R := by
  choose w hw using hcheck
  refine ⟨fun j t => -(w j).eval t / D.eval t,
    fun j => (analytic_eval _).neg.div (analytic_eval _) hunit, ?_⟩
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), D.eval t ≠ 0 :=
    ((analytic_eval D).continuousAt.eventually_ne hunit).filter_mono nhdsWithin_le_nhds
  filter_upwards [heq, isGoodEnd_zero.pos, hd] with t ht hpos hdt
  have Hfact : L.eval t = t^v * D.eval t := by rw [hfact]; simp
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero v hpos.ne') hdt)
  calc
    _ = t^s * ∑ j, (g j).eval t * H t j := by rw [← Hfact, ← ht]; ring
    _ = _ := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hh := congrArg (Polynomial.eval t) (hw j)
      simp only [eval_sub, eval_mul, eval_pow, eval_X, Hfact, pow_add] at hh
      have hz : t^v * D.eval t * (t^K * (-(w j).eval t / D.eval t)) =
          -(t^K * t^v * (w j).eval t) := by
        field_simp
      rw [← mul_assoc (t^v * D.eval t) _ (H t j), mul_add, hz]
      linear_combination -(H t j) * hh

end

end QED.FourLoop.GroupV.CutRows
