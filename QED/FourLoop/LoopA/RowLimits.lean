/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.RowSizes
public import QED.FourLoop.Passage.RowStoredEnds
import Mathlib.Tactic.Linarith

/-!
# The limits of a stored row for the squared mass at both ends

A stored row for the 58 functions, whose first leg begins at `0`, with radius `1`, and whose last
leg has the variable `32 / T`.

* `sol_deriv`: the functions of the further rows are derivatives, by the test `derivTest`;
* `tendsto_sol_zero`: **the limit of the row at `0`** is a rational number, the coefficient of the
  constant function times its value `1 / 16`;
* `tendsto_sol_inf`: **the limit of the row at infinity** is a multiple of the integral over the
  photon mass, and a rational number from the constant function.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg Finset Set Filter Topology Matrix

noncomputable section

/-- **The derivatives of the further rows of the 58 functions**, near an end. -/
theorem sol_deriv (hF : FnEqns) (hH : TargetEqn) {S : List Col} (hS : sysTest S = true)
    (hi : incrs S = true) (hN : 58 ≤ S.length) {l : Filter ℝ} (hl : OpenEnd l)
    (h0 : ∀ᶠ T in l, 0 < T) {X X' : Further} {c : List ℤ} {Y : List (ℕ × List ℤ)}
    (h : derivTest S 58 X X' c Y = true) (h1 : nonzeroL X.1 = true) (h2 : nonzeroL X'.1 = true) :
    X'.fn sol =ᶠ[l] deriv (X.fn sol) :=
  Further.fn_deriv hl h hi hN h1 h2
    (h0.mono fun _ hT i => (analyticAt_sol hT i).differentiableAt)
    (h0.mono fun _ hT i => sol_eqn hF hH hS hT i)

variable {D : Stored} {Es : List EndData} {M d : ℕ} {Xs : List Further} {σ τ : ℕ → Size}

private theorem sum_one {f : Fin 58 → ℝ} {v : ℝ} (hv : f 56 = v) (a : ℝ) :
    ∑ j : Fin 58, f j * (if (j : ℕ) = 56 then a else 0) = v * a := by
  rw [sum_eq_single 56]
  · rw [hv, ite_eq_left (by rfl)]
  · intro j _ hj
    have h1 : (j : ℕ) ≠ 56 := fun h => hj (Fin.ext h)
    rw [ite_eq_right h1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem sum_two {f : Fin 58 → ℝ} {v w : ℝ} (hv : f 56 = v) (hw : f 57 = w) (a b : ℝ) :
    ∑ j : Fin 58, f j * (if (j : ℕ) = 56 then a else if (j : ℕ) = 57 then b else 0) =
      v * a + w * b := by
  rw [← sum_one hv a, ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single 57 (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ _) h, hw]
  · simp
  · have h1 : (j : ℕ) ≠ 57 := fun h => hj (Fin.ext h)
    simp [h1]

/-- **The limit of the row at `0`.** -/
theorem tendsto_sol_zero (hK : 0 < D.K) (hE : (D.leg 0).length = Es.length)
    (hp : D.pt 0 = (0, 1)) (h : FinEnd ((D.leg 0).zip Es) D.sys 58 0 1 1 M d Xs σ τ)
    (hσ : zeroSolTest σ = true) (h56 : σ 56 = .lim 0) (hτ : zeroRowTest Xs τ = true)
    (hX : Xs.length = 32) (h0 : (Xs.all fun X => nonzeroL X.1) = true)
    (hd : ∀ k < 16, (Xs.getD (2 * k + 1) ([], [])).fn sol =ᶠ[𝓝[>] 0]
      deriv ((Xs.getD (2 * k) ([], [])).fn sol)) {v : ℚ}
    (hv : endFun (((D.leg 0).zip Es).map fun B => B.1.finEnd B.2.den B.2.w B.2.coef)
      (fun l => cvFin 0 1 1 l d) Xs σ M (1 ^ d) 56 = v) :
    Tendsto (fun T => (D.row 58).lam 0 T ⬝ᵥ fun s => sol T s.1) (𝓝[>] (D.row 58).p 0)
      (𝓝 (v * (1 / 16))) := by
  have key := Stored.tendsto_first (N := 58) hK hE hp Nat.one_pos Nat.one_pos h
    (G := sol) (H := fun T e => Xs[e].fn sol T)
    (c := fun j => if (j : ℕ) = 56 then 1 / 16 else 0) (b := fun _ => 0)
    (by simpa only [Nat.cast_zero, zero_div] using
      Further.eventually_fn (N := 58) (G := sol) (openEnd_right 0) h0)
    (fun j => zero_sol hσ h56 j) (fun e => by
      have h1 := zero_further hτ hd e (e.2.trans_eq hX)
      rwa [getD_of_lt _ _ e.2] at h1)
  simp only [mul_zero, sum_const_zero, add_zero] at key
  rwa [sum_one (v := (v : ℝ)) (congrArg _ hv)] at key

/-- **The limit of the row at infinity.** -/
theorem tendsto_sol_inf (hH : TargetEqn) (hE : D.far.length = Es.length)
    (h : FarEnd ((D.far.map Prod.fst).zip Es) D.sys 58 1 32 M d Xs σ τ)
    (hσ : infSolTest σ = true) (h56 : σ 56 = .lim 0) (h57 : σ 57 = .lim (-1))
    (hτ : infRowTest Xs τ = true) (hX : Xs.length = 12)
    (h0 : (Xs.all fun X => nonzeroL X.1) = true)
    (hd : ∀ e < 12, e ∈ [1, 2, 3, 4, 5, 6, 7, 9, 11] → (Xs.getD e ([], [])).fn sol =ᶠ[atTop]
      deriv ((Xs.getD (e - 1) ([], [])).fn sol)) {v w : ℚ}
    (hv : endFun (((D.far.map Prod.fst).zip Es).map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef)
      (fun l => cvFar 1 32 l d) Xs σ (M + d) (1 ^ d) 56 = v)
    (hw : endFun (((D.far.map Prod.fst).zip Es).map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef)
      (fun l => cvFar 1 32 l d) Xs σ (M + d) (1 ^ d) 57 = w) {c : ℝ}
    (hc : Tendsto massInt atTop (𝓝 c)) :
    Tendsto (fun T => (D.row 58).lam D.K T ⬝ᵥ fun s => sol T s.1) atTop
      (𝓝 (v * (1 / 16) + w * (32 * c))) := by
  have key := Stored.tendsto_last (N := 58) hE Nat.one_pos (by decide) h
    (G := sol) (H := fun T e => Xs[e].fn sol T)
    (c := fun j => if (j : ℕ) = 56 then 1 / 16 else if (j : ℕ) = 57 then 32 * c else 0)
    (b := fun _ => 0) (Further.eventually_fn openEnd_top h0)
    (fun j => inf_sol hσ h56 h57 hc j) (fun e => by
      have h1 := inf_further hH hτ hd e (e.2.trans_eq hX)
      rwa [getD_of_lt _ _ e.2] at h1)
  simp only [mul_zero, sum_const_zero, add_zero] at key
  rwa [sum_two (v := (v : ℝ)) (w := (w : ℝ)) (congrArg _ hv) (congrArg _ hw)] at key

end

end QED.FourLoop.LoopA

end
