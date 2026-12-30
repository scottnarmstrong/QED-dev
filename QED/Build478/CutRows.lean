/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRowTests
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Polynomial approximations of Euler derivative rows at zero -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Filter Topology Finset
open QED.FourLoop.Ends (theta)
open QED.FourLoop.Passage (isGoodEnd_zero)

noncomputable section

variable {N : ℕ}

/-- Multiplication by `t^s` makes the row polynomial up to analytic coefficients of order `M`. -/
def Rep (H : ℝ → Fin N → ℝ) (Y : ℝ → ℝ) (s M : ℕ)
    (R : Fin N → ℝ[X]) : Prop :=
  ∃ ρ : Fin N → ℝ → ℝ, (∀ j, AnalyticAt ℝ (ρ j) 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ s * Y t = ∑ j, ((R j).eval t + t ^ M * ρ j t) * H t j

/-- An approximation of order `M` is also one of every smaller order. -/
theorem Rep.weaken {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s M K : ℕ}
    {R : Fin N → ℝ[X]} (h : Rep H Y s M R) (hk : K ≤ M) : Rep H Y s K R := by
  obtain ⟨ρ, hρ, heq⟩ := h
  refine ⟨fun j t => t ^ (M-K) * ρ j t, fun j => ?_, ?_⟩
  · exact (analyticAt_id.pow _).mul (hρ j)
  · filter_upwards [heq] with t ht
    rw [ht]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

/-- A system in which multiplying the Euler derivatives by `t^p` clears all poles. -/
def System (H : ℝ → Fin N → ℝ) (p : ℕ) (D : Fin N → ℝ[X])
    (A : Fin N → Fin N → ℝ[X]) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
    (D j).eval t * t ^ p * theta (fun x => H x j) t = ∑ l, (A j l).eval t * H t l

/-- Polynomial evaluation is analytic at zero. -/
private theorem analytic_eval (P : ℝ[X]) : AnalyticAt ℝ (fun t : ℝ => P.eval t) 0 := by
  exact AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P 0 (by simp)

/-- Differentiate the exact representation by analytic coefficients on the punctured interval. -/
private theorem update {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s p : ℕ}
    {D : Fin N → ℝ[X]} {A : Fin N → Fin N → ℝ[X]} {r : Fin N → ℝ → ℝ}
    (hr : ∀ j, AnalyticAt ℝ (r j) 0)
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ s * Y t = ∑ j, r j t * H t j)
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : System H p D A) (hunit : ∀ j, (D j).eval 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (s+p) * theta Y t =
      ∑ l, (t^p * (theta (r l) t - (s : ℝ) * r l t) +
        ∑ j, r j t / (D j).eval t * (A j l).eval t) * H t l := by
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, AnalyticAt ℝ (r j) t :=
    (eventually_all.2 fun j => (hr j).eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (D j).eval t ≠ 0 :=
    (eventually_all.2 fun j => (analytic_eval (D j)).continuousAt.eventually_ne (hunit j)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [isGoodEnd_zero.nhds heq, isGoodEnd_zero.pos, ha, hd, hsys] with t ht hpos hra hD hS
  have h1 := ((hasDerivAt_pow s t).mul (hY t hpos).hasDerivAt)
  have h2 := HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (Fin N))) =>
    ((hra j).differentiableAt.hasDerivAt).mul (hH t hpos j).hasDerivAt
  have ht' : (fun x => x^s * Y x) =ᶠ[𝓝 t] (fun x => ∑ j, r j x * H x j) := ht
  have h3 := h1.unique (h2.congr_of_eventuallyEq ht')
  have h4 := ht.self_of_nhds
  have hp : t * (↑s * t ^ (s-1) * Y t) = (s : ℝ) * (t ^ s * Y t) := by
    cases s with
    | zero => simp
    | succ s => simp [pow_succ]; ring
  have he : t ^ (s+p) * theta Y t =
      t ^ p * (∑ j, (theta (r j) t * H t j + r j t * theta (fun x => H x j) t) -
        (s : ℝ) * ∑ j, r j t * H t j) := by
    have hθ : (∑ j, (theta (r j) t * H t j + r j t * theta (fun x => H x j) t)) =
        t * ∑ j, (deriv (r j) t * H t j + r j t * deriv (fun x => H x j) t) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [theta]
      ring
    rw [hθ, ← h3, mul_add, hp, h4]
    simp only [theta, pow_add]
    ring
  have hm (j : Fin N) : t^p * (r j t * theta (fun x => H x j) t) =
      ∑ l, (r j t / (D j).eval t * (A j l).eval t) * H t l := by
    calc
      _ = r j t / (D j).eval t * ((D j).eval t * t^p * theta (fun x => H x j) t) := by
        field_simp [hD j]
      _ = _ := by
        rw [hS j, mul_sum]
        exact sum_congr rfl fun l _ => by ring
  rw [he, sum_add_distrib, mul_sub, mul_add, ← mul_assoc, mul_sum, mul_sum, mul_sum]
  simp_rw [hm]
  rw [sum_comm (s := univ) (t := univ)]
  simp only [add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [add_mul, sum_mul]
  ring

/-- One Euler step preserves the common precision after increasing the row shift by `p`. -/
theorem step_same {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s p K : ℕ}
    {D B : Fin N → ℝ[X]} {A : Fin N → Fin N → ℝ[X]} {R q Rnew : Fin N → ℝ[X]}
    (hrep : Rep H Y s K R)
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : System H p D (fun j l => B j * A j l)) (hunit : ∀ j, (D j).eval 0 ≠ 0)
    (hq : ∀ j, X ^ K ∣ D j * q j - B j * R j)
    (hnew : ∀ l, X ^ K ∣ X ^ p * (X * derivative (R l) - C (s : ℝ) * R l) +
      ∑ j, q j * A j l - Rnew l) : Rep H (theta Y) (s+p) K Rnew := by
  classical
  obtain ⟨ρ, hρ, heq⟩ := hrep
  choose v hv using hq
  choose w hw using hnew
  let r (j : Fin N) (t : ℝ) := (R j).eval t + t^K * ρ j t
  let err (l : Fin N) (t : ℝ) := (w l).eval t + t^p *
    (((K : ℝ) - s) * ρ l t + t * deriv (ρ l) t) +
      ∑ j, (((B j).eval t * ρ j t - (v j).eval t) / (D j).eval t) * (A j l).eval t
  have hr (j : Fin N) : AnalyticAt ℝ (r j) 0 :=
    (analytic_eval _).add ((analyticAt_id.pow _).mul (hρ j))
  refine ⟨err, fun l => ?_, ?_⟩
  · exact (analytic_eval _).add ((analyticAt_id.pow _).mul
      ((analyticAt_const.mul (hρ l)).add (analyticAt_id.mul (hρ l).deriv))) |>.add
      (Finset.analyticAt_fun_sum _ fun j _ => ((((analytic_eval _).mul (hρ j)).sub (analytic_eval _)).div
        (analytic_eval _) (hunit j)).mul (analytic_eval _))
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, AnalyticAt ℝ (ρ j) t :=
    (eventually_all.2 fun j => (hρ j).eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (D j).eval t ≠ 0 :=
    (eventually_all.2 fun j => (analytic_eval (D j)).continuousAt.eventually_ne (hunit j)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [update hr heq hH hY hsys hunit, ha, hd] with t ht hρt hDt
  rw [ht]
  refine sum_congr rfl fun l _ => congrArg (· * H t l) ?_
  have hq' (j : Fin N) : (D j).eval t * (q j).eval t - (B j).eval t * (R j).eval t = t^K * (v j).eval t := by
    simpa using congrArg (Polynomial.eval t) (hv j)
  have hw' : t^p * (t * (R l).derivative.eval t - (s : ℝ) * (R l).eval t) +
      ∑ j, (q j).eval t * (A j l).eval t - (Rnew l).eval t = t^K * (w l).eval t := by
    simpa [eval_finsetSum] using congrArg (Polynomial.eval t) (hw l)
  have hdiv (j : Fin N) : ((B j).eval t * r j t) / (D j).eval t = (q j).eval t +
      t^K * (((B j).eval t * ρ j t - (v j).eval t) / (D j).eval t) := by
    dsimp [r]
    apply (div_eq_iff (hDt j)).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ (hDt j)]
    linear_combination -hq' j
  have hpow : t * ((K : ℝ) * t^(K-1)) = (K : ℝ) * t^K := by
    cases K with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  have htheta : theta (r l) t = t * (R l).derivative.eval t +
      t^K * ((K : ℝ) * ρ l t + t * deriv (ρ l) t) := by
    have hder := ((R l).hasDerivAt t).add ((hasDerivAt_pow K t).mul
      (hρt l).differentiableAt.hasDerivAt)
    change HasDerivAt (r l) _ t at hder
    rw [theta, hder.deriv]
    linear_combination ρ l t * hpow
  have hrewrite (j : Fin N) : r j t / (D j).eval t * (B j * A j l).eval t =
      ((B j).eval t * r j t / (D j).eval t) * (A j l).eval t := by
    rw [eval_mul]
    ring
  simp_rw [hrewrite, hdiv, htheta]
  dsimp [r, err]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linear_combination hw'

/-- One Euler step retains the smaller of the old and newly checked precisions. -/
theorem step {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s p M K : ℕ}
    {D B : Fin N → ℝ[X]} {A : Fin N → Fin N → ℝ[X]} {R q Rnew : Fin N → ℝ[X]}
    (hrep : Rep H Y s M R)
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : System H p D (fun j l => B j * A j l)) (hunit : ∀ j, (D j).eval 0 ≠ 0)
    (hq : ∀ j, X ^ K ∣ D j * q j - B j * R j)
    (hnew : ∀ l, X ^ K ∣ X ^ p * (X * derivative (R l) - C (s : ℝ) * R l) +
      ∑ j, q j * A j l - Rnew l) : Rep H (theta Y) (s+p) (min M K) Rnew := by
  have hdiv : (X : ℝ[X]) ^ min M K ∣ X ^ K := pow_dvd_pow _ (min_le_right _ _)
  exact step_same (hrep.weaken (min_le_left _ _)) hH hY hsys hunit
    (fun j => hdiv.trans (hq j)) (fun l => hdiv.trans (hnew l))


end

end QED.FourLoop.GroupV.CutRows
