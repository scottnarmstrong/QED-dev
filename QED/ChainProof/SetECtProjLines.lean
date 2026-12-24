/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjContour
public import QED.Algebra.DiracTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Rational loop integrands on the shifted contour

`ProjLines L ι` is a family of lines `i` with integer rows, real offsets `q i`, transfer
coefficients `c i` and masses `M i`. At the transfer `t`, along the spatial axis `a`, the line `i`
has the momentum `qx t w i = ∑ₛ row i s • w s + q i + t c i e_a` and the denominator `den ε t w i`.

`exists_le_norm_den`: on the shifted contour, if every line has `|energy offset| < M i`, all the
denominators are at least `c (1 + ‖row i ℓ‖)²`, uniformly in `ε ≥ 0`, in the angle and in complex
transfers `‖t‖ ≤ δ`.

For a numerator `P t w`, analytic and bounded by `∏ᵢ (1 + ‖qx t w i‖) ^ d i`, with the power
counting `PowerCount`, the integrand `ratF` satisfies the hypotheses of `ShiftBound`
(`tendsto_ratF`), and its integral over the contour is differentiable in `t` at `0`, under the
integral sign (`hasDerivAt_ratF`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.Integration.ThreeLoop (rotRect)
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (joinMomenta)
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetECtProj

/-- Lines with integer rows, offsets, transfer coefficients and masses. -/
structure ProjLines (L : ℕ) (ι : Type*) where
  /-- The coefficients of the loop momenta. -/
  row : ι → Fin L → ℤ
  /-- The offset at zero transfer. -/
  q : ι → Fin 4 → ℝ
  /-- The coefficient of the transfer. -/
  c : ι → ℝ
  /-- The mass. -/
  M : ι → ℝ

/-- The linear form of a row. -/
noncomputable def rowv {L : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (r : Fin L → ℤ)
    (ℓ : Fin L → E) : E := ∑ s, (r s : ℝ) • ℓ s

theorem continuous_rowv {L : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Fin L → ℤ) : Continuous (rowv (E := E) r) :=
  continuous_finsetSum _ fun s _ => (continuous_apply s).const_smul _

namespace ProjLines

variable {L : ℕ} {ι : Type*} (S : ProjLines L ι) (a : Fin 3)

/-- The momentum of the line `i` at the transfer `t`. -/
def qx (t : ℂ) (w : Fin L → Fin 4 → ℂ) (i : ι) : Fin 4 → ℂ := fun μ =>
  ∑ s, (S.row i s : ℂ) * w s μ + S.q i μ + t * S.c i * if μ = a.succ then 1 else 0

/-- The denominator of the line `i`. -/
noncomputable def den (ε : ℝ) (t : ℂ) (w : Fin L → Fin 4 → ℂ) (i : ι) : ℂ :=
  dotV (S.qx a t w i) (S.qx a t w i) + (S.M i : ℂ) ^ 2 - (ε : ℂ) * I

/-- The real energy of the line `i` on the contour with shifts `b`. -/
def off (b : Fin L → ℝ) (i : ι) : ℝ := ∑ s, (S.row i s : ℝ) * b s + S.q i 0

variable {S a}

theorem qx_shiftPt_zero (t z : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (i : ι) :
    S.qx a t (shiftPt z b ℓ) i 0 = z * (rowv (S.row i) ℓ 0 : ℝ) + (S.off b i : ℝ) := by
  have h : (0 : Fin 4) ≠ a.succ := (Fin.succ_ne_zero a).symm
  simp only [qx, shiftPt, Fin.cons_zero, h, ite_false, rowv, off, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_zero, add_zero]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem qx_shiftPt_succ (t z : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (i : ι) (j : Fin 3) :
    S.qx a t (shiftPt z b ℓ) i j.succ =
      ((rowv (S.row i) ℓ j.succ + S.q i j.succ : ℝ) : ℂ) + t * S.c i * if j = a then 1 else 0 := by
  simp only [qx, shiftPt, Fin.cons_succ, rowv, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Fin.succ_inj]
  push_cast
  rfl

theorem dotV_self (k : Fin 4 → ℂ) : dotV k k = -k 0 ^ 2 + ∑ j : Fin 3, k j.succ ^ 2 := by
  simp only [dotV, Fin.sum_univ_four, Minkowski.metric, Fin.sum_univ_three]
  simp
  ring

/-- The denominator at a real transfer. -/
theorem den_shiftPt_real (ε t : ℝ) (z : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (i : ι) :
    S.den a ε t (shiftPt z b ℓ) i = shiftDen (∑ j : Fin 3, (rowv (S.row i) ℓ j.succ + S.q i j.succ +
      t * S.c i * if j = a then 1 else 0) ^ 2 + S.M i ^ 2) ε z (S.off b i)
        (rowv (S.row i) ℓ 0) := by
  simp only [den, dotV_self, qx_shiftPt_zero, qx_shiftPt_succ, shiftDen]
  push_cast
  simp only [apply_ite ((↑) : ℝ → ℂ), ofReal_one, ofReal_zero]
  ring

/-- The denominator at a complex transfer, against the one at transfer `0`. -/
theorem den_shiftPt_sub (ε : ℝ) (t z : ℂ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (i : ι) :
    S.den a ε t (shiftPt z b ℓ) i = S.den a ε ((0 : ℝ) : ℂ) (shiftPt z b ℓ) i +
      (2 * t * S.c i * ((rowv (S.row i) ℓ a.succ + S.q i a.succ : ℝ) : ℂ) + (t * S.c i) ^ 2) := by
  simp only [den, dotV_self, qx_shiftPt_zero, qx_shiftPt_succ, Fin.sum_univ_three]
  fin_cases a <;> simp <;> ring

theorem norm_succ_le (x : Fin 4 → ℝ) (j : Fin 4) : |x j| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x j

theorem sq_norm_le (x : Fin 4 → ℝ) : ‖x‖ ^ 2 ≤ x 0 ^ 2 + ∑ j : Fin 3, x j.succ ^ 2 := by
  rw [← Fin.sum_univ_succ (f := fun j => x j ^ 2)]
  obtain ⟨j, hj⟩ : ∃ j, ‖x‖ = ‖x j‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun j => ‖x j‖₊
    exact ⟨j, by rw [Pi.norm_def, hj]; rfl⟩
  rw [hj, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- **The uniform lower bound of one denominator.** -/
theorem exists_le_norm_den_one {b : Fin L → ℝ} {i : ι} (hb : S.off b i ^ 2 < S.M i ^ 2) :
    ∃ c δ, 0 < c ∧ 0 < δ ∧ ∀ (z : ℂ) (ε : ℝ) (t : ℂ) (ℓ : Fin L → Fin 4 → ℝ),
      1 / 4 ≤ z.im → |z.re| + z.im ≤ 2 → 0 ≤ z.re * ε → ‖t‖ ≤ δ →
        c * (1 + ‖rowv (S.row i) ℓ‖) ^ 2 ≤ ‖S.den a ε t (shiftPt z b ℓ) i‖ := by
  set g := S.M i ^ 2 - S.off b i ^ 2 with hg
  have hg0 : 0 < g := by linarith
  set Q := ∑ j : Fin 3, S.q i j.succ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the bound at zero transfer
  set c₀ := 1 / 8 * (min (1 / 32) (g / (4 * (1 + Q))) / 2) with hc₀
  have hmin : 0 < min (1 / 32) (g / (4 * (1 + Q))) := by positivity
  have hc₀0 : 0 < c₀ := by positivity
  have h0 : ∀ (z : ℂ) (ε : ℝ) (ℓ : Fin L → Fin 4 → ℝ), 1 / 4 ≤ z.im → |z.re| + z.im ≤ 2 →
      0 ≤ z.re * ε → c₀ * (1 + ‖rowv (S.row i) ℓ‖) ^ 2 ≤
        ‖S.den a ε ((0 : ℝ) : ℂ) (shiftPt z b ℓ) i‖ := by
    intro z ε ℓ h1 h2 h3
    set r := rowv (S.row i) ℓ
    set κ := min (1 / 32) (g / (4 * (1 + Q)))
    have hκ1 : κ ≤ 1 / 32 := min_le_left _ _
    have hκ2 : κ * (4 * (1 + Q)) ≤ g := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    rw [den_shiftPt_real]
    simp only [zero_mul, add_zero]
    have hw : S.off b i ^ 2 ≤ ∑ j : Fin 3, (r j.succ + S.q i j.succ) ^ 2 + S.M i ^ 2 := by
      have : 0 ≤ ∑ j : Fin 3, (r j.succ + S.q i j.succ) ^ 2 := by positivity
      linarith
    refine le_trans ?_ (le_norm_shiftDen (by norm_num) h1 h2 h3 hw)
    have h4 : ∑ j : Fin 3, r j.succ ^ 2 ≤
        2 * ∑ j : Fin 3, (r j.succ + S.q i j.succ) ^ 2 + 2 * Q := by
      rw [hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (r j.succ + 2 * S.q i j.succ)]
    have h5 := sq_norm_le r
    have h6 : (1 + ‖r‖) ^ 2 ≤ 2 * (1 + ‖r‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖r‖)]
    set Y := ∑ j : Fin 3, (r j.succ + S.q i j.succ) ^ 2
    have hY : 0 ≤ Y := by positivity
    have h7 : κ * (1 + ‖r‖ ^ 2) ≤ Y + g + (1 / 4) ^ 2 * r 0 ^ 2 := by
      have h8 : κ * (1 + ‖r‖ ^ 2) ≤ κ * (1 + r 0 ^ 2 + 2 * Y + 2 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) hmin.le
      nlinarith [mul_le_mul_of_nonneg_right hκ1 hY,
        mul_le_mul_of_nonneg_right hκ1 (sq_nonneg (r 0)),
        mul_nonneg hmin.le hQ0]
    calc c₀ * (1 + ‖r‖) ^ 2 ≤ c₀ * (2 * (1 + ‖r‖ ^ 2)) := mul_le_mul_of_nonneg_left h6 hc₀0.le
      _ = 1 / 8 * (κ * (1 + ‖r‖ ^ 2)) := by rw [hc₀]; ring
      _ ≤ 1 / 8 * (Y + g + (1 / 4) ^ 2 * r 0 ^ 2) := by linarith
      _ = _ := by rw [hg]; ring
  -- the perturbation
  set K := 2 * |S.c i| * (1 + |S.q i a.succ|) + S.c i ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨c₀ / 2, min 1 (c₀ / 2 / (1 + K)), by positivity, by positivity,
    fun z ε t ℓ h1 h2 h3 ht => ?_⟩
  set r := rowv (S.row i) ℓ
  have ht1 : ‖t‖ ≤ 1 := ht.trans (min_le_left _ _)
  have ht2 : ‖t‖ * (1 + K) ≤ c₀ / 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact ht.trans (min_le_right _ _)
  rw [den_shiftPt_sub]
  have h5 : ‖2 * t * S.c i * ((r a.succ + S.q i a.succ : ℝ) : ℂ) + (t * S.c i) ^ 2‖ ≤
      ‖t‖ * K * (1 + ‖r‖) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    have h6 : |r a.succ + S.q i a.succ| ≤ (1 + |S.q i a.succ|) * (1 + ‖r‖) ^ 2 := by
      have h7 := norm_succ_le r a.succ
      have h8 := abs_add_le (r a.succ) (S.q i a.succ)
      have h9 := norm_nonneg r
      nlinarith [abs_nonneg (S.q i a.succ), mul_nonneg (abs_nonneg (S.q i a.succ)) h9,
        mul_nonneg (abs_nonneg (S.q i a.succ)) (sq_nonneg ‖r‖), sq_nonneg ‖r‖]
    have h10 : (‖t‖ * |S.c i|) ^ 2 ≤ ‖t‖ * S.c i ^ 2 * (1 + ‖r‖) ^ 2 := by
      rw [mul_pow, sq_abs]
      have h11 : 1 ≤ (1 + ‖r‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg r])
      have h12 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
      calc ‖t‖ ^ 2 * S.c i ^ 2 ≤ ‖t‖ * S.c i ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h11
    calc _ ≤ 2 * ‖t‖ * |S.c i| * ((1 + |S.q i a.succ|) * (1 + ‖r‖) ^ 2) +
          ‖t‖ * S.c i ^ 2 * (1 + ‖r‖) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h6 (by positivity)) h10
      _ = _ := by rw [hK]; ring
  have h6 : ‖t‖ * K * (1 + ‖r‖) ^ 2 ≤ c₀ / 2 * (1 + ‖r‖) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg t]) (by positivity)
  have h7 := h0 z ε ℓ h1 h2 h3
  have h8 := norm_sub_le_norm_add (S.den a ε ((0 : ℝ) : ℂ) (shiftPt z b ℓ) i)
    (2 * t * S.c i * ((r a.succ + S.q i a.succ : ℝ) : ℂ) + (t * S.c i) ^ 2)
  linarith

/-! ### The bounds for all lines -/

theorem rowv_join_zero (r : Fin L → ℤ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    rowv r (joinMomenta τ v) 0 = rowv r τ := by
  simp [rowv, joinMomenta, Finset.sum_apply]

theorem rowv_join_succ (r : Fin L → ℤ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) (j : Fin 3) :
    rowv r (joinMomenta τ v) j.succ = rowv r v j := by
  simp [rowv, joinMomenta, Finset.sum_apply]

theorem abs_rowv_le (r : Fin L → ℤ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    |rowv r τ| ≤ ‖rowv r (joinMomenta τ v)‖ := by
  rw [← rowv_join_zero r τ v]
  exact norm_succ_le _ 0

theorem norm_rowv_join_le (r : Fin L → ℤ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    1 + ‖rowv r (joinMomenta τ v)‖ ≤ (1 + ‖rowv r v‖) * (1 + |rowv r τ|) := by
  have h : ‖rowv r (joinMomenta τ v)‖ ≤ |rowv r τ| + ‖rowv r v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    refine Fin.cases ?_ (fun j => ?_) μ
    · rw [rowv_join_zero, Real.norm_eq_abs]
      linarith [norm_nonneg (rowv r v)]
    · rw [rowv_join_succ]
      linarith [norm_le_pi_norm (rowv r v) j, abs_nonneg (rowv r τ)]
  nlinarith [mul_nonneg (norm_nonneg (rowv r v)) (abs_nonneg (rowv r τ))]

/-- The lower bound at a fixed `ε > 0` and fixed spatial momenta, on the first part of the
rotation. -/
theorem exists_le_norm_den_rect {b : Fin L → ℝ} {i : ι} (hb : S.off b i ^ 2 < S.M i ^ 2) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) (v : Fin L → Fin 3 → ℝ) :
    ∃ c, 0 < c ∧ ∀ z ∈ rotRect 2, ∀ τ : Fin L → ℝ, c * (1 + |rowv (S.row i) τ|) ^ 2 ≤
      ‖S.den a ε t (shiftPt z b (joinMomenta τ v)) i‖ := by
  have hw : S.off b i ^ 2 ≤ ∑ j : Fin 3, (rowv (S.row i) v j + S.q i j.succ +
      t * S.c i * if j = a then 1 else 0) ^ 2 + S.M i ^ 2 := by
    have : 0 ≤ ∑ j : Fin 3, (rowv (S.row i) v j + S.q i j.succ +
      t * S.c i * if j = a then 1 else 0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  obtain ⟨c, hc, h⟩ := exists_le_norm_shiftDen hε hw
  refine ⟨c, hc, fun z hz τ => ?_⟩
  rw [den_shiftPt_real, rowv_join_zero]
  simp only [rowv_join_succ]
  exact h z hz _

theorem exists_norm_qx_le (b : Fin L → ℝ) (i : ι) : ∃ K, 0 < K ∧ ∀ (z t : ℂ)
    (ℓ : Fin L → Fin 4 → ℝ), ‖z‖ ≤ 4 → ‖t‖ ≤ 1 →
      1 + ‖S.qx a t (shiftPt z b ℓ) i‖ ≤ K * (1 + ‖rowv (S.row i) ℓ‖) := by
  refine ⟨5 + |S.off b i| + ‖S.q i‖ + |S.c i|, by positivity, fun z t ℓ hz ht => ?_⟩
  set r := rowv (S.row i) ℓ
  have h : ‖S.qx a t (shiftPt z b ℓ) i‖ ≤ 4 * ‖r‖ + |S.off b i| + ‖S.q i‖ + |S.c i| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    refine Fin.cases ?_ (fun j => ?_) μ
    · rw [qx_shiftPt_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : ‖z‖ * |r 0| ≤ 4 * ‖r‖ :=
        mul_le_mul hz (norm_succ_le r 0) (abs_nonneg _) (by norm_num)
      linarith [norm_nonneg (S.q i), abs_nonneg (S.c i)]
    · rw [qx_shiftPt_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : ‖t‖ * |S.c i| * ‖(if j = a then 1 else 0 : ℂ)‖ ≤ |S.c i| := by
        have h2 : ‖(if j = a then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
        calc _ ≤ 1 * |S.c i| * 1 := by gcongr
          _ = _ := by ring
      have h3 := abs_add_le (r j.succ) (S.q i j.succ)
      linarith [norm_succ_le r j.succ, norm_succ_le (S.q i) j.succ, norm_nonneg r,
        abs_nonneg (S.off b i)]
  nlinarith [norm_nonneg r, mul_nonneg (abs_nonneg (S.off b i)) (norm_nonneg r),
    mul_nonneg (norm_nonneg (S.q i)) (norm_nonneg r), mul_nonneg (abs_nonneg (S.c i))
      (norm_nonneg r)]

theorem exists_pos_le {κ : Type*} [Fintype κ] {f : κ → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
    positivity
  · rw [inv_le_comm₀ (by
      have : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
      positivity) (hf i)]
    have := Finset.single_le_sum (f := fun i => (f i)⁻¹) (fun i _ => (inv_pos.2 (hf i)).le)
      (Finset.mem_univ i)
    linarith

theorem exists_le_all {κ : Type*} [Fintype κ] (f : κ → ℝ) : ∃ K, 0 < K ∧ ∀ i, f i ≤ K := by
  refine ⟨1 + ∑ i, |f i|, by positivity, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (f i)]

/-! ### The rational integrand -/

variable [Fintype ι]

variable (S a) in
/-- The integrand `P / ∏ᵢ Dᵢ`. -/
noncomputable def ratF (P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ) (ε : ℝ) (t : ℂ)
    (w : Fin L → Fin 4 → ℂ) : ℂ := P t w * ∏ i, (S.den a ε t w i)⁻¹

variable (S a) in
/-- An analytic numerator with growth of degree `d i` in the momentum of the line `i`. -/
structure Numer (P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ) (d : ι → ℕ) : Prop where
  an : ∀ x, AnalyticAt ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => P x.1 x.2) x
  growth : ∃ C, 0 ≤ C ∧ ∀ t w, ‖t‖ ≤ 1 → ‖P t w‖ ≤ C * ∏ i, (1 + ‖S.qx a t w i‖) ^ d i

/-- The majorant of the integrand. -/
noncomputable def maj (S : ProjLines L ι) (d : ι → ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : Fin L → E) : ℝ :=
  ∏ i, ((1 + ‖rowv (S.row i) ℓ‖) ^ d i * ((1 + ‖rowv (S.row i) ℓ‖) ^ 2)⁻¹)

/-- The power counting in the energies and in the four-momenta. -/
def PowerCount (S : ProjLines L ι) (d : ι → ℕ) : Prop :=
  Integrable (S.maj d (E := ℝ)) ∧ Integrable (S.maj d (E := Fin 4 → ℝ))

theorem norm_ratF_le {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ t w, ‖t‖ ≤ 1 → ‖P t w‖ ≤ C * ∏ i, (1 + ‖S.qx a t w i‖) ^ d i) {K c : ℝ} (hK : 0 < K)
    (hc : 0 < c) {n : ι → ℝ} (hn : ∀ i, 0 < n i) {ε : ℝ} {t : ℂ} (ht : ‖t‖ ≤ 1)
    {w : Fin L → Fin 4 → ℂ} (h1 : ∀ i, 1 + ‖S.qx a t w i‖ ≤ K * n i)
    (h2 : ∀ i, c * n i ^ 2 ≤ ‖S.den a ε t w i‖) :
    ‖S.ratF a P ε t w‖ ≤ C * (∏ i, (K ^ d i * c⁻¹)) * ∏ i, (n i ^ d i * (n i ^ 2)⁻¹) := by
  rw [ratF, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  calc _ ≤ (C * ∏ i, (1 + ‖S.qx a t w i‖) ^ d i) * ∏ i, ‖(S.den a ε t w i)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (hP t w ht) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = C * ∏ i, ((1 + ‖S.qx a t w i‖) ^ d i * ‖(S.den a ε t w i)⁻¹‖) := by
        rw [Finset.prod_mul_distrib, mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity)
          fun i _ => ?_) hC
        rw [norm_inv]
        have h3 : 0 < c * n i ^ 2 := mul_pos hc (pow_pos (hn i) 2)
        calc _ ≤ (K * n i) ^ d i * (c * n i ^ 2)⁻¹ :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) (h1 i) _) (inv_anti₀ h3 (h2 i))
                (by positivity) (pow_nonneg (mul_pos hK (hn i)).le _)
          _ = _ := by rw [mul_pow, mul_inv]; ring

omit [Fintype ι] in
theorem analyticAt_qx (i : ι) (μ : Fin 4) (x : ℂ × (Fin L → Fin 4 → ℂ)) :
    AnalyticAt ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => S.qx a x.1 x.2 i μ) x := by
  have h : ∀ s, AnalyticAt ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => x.2 s μ) x := fun s =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L => Fin 4 → ℂ) s)).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin L → Fin 4 → ℂ))).analyticAt x
  unfold qx
  exact ((Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (h s)).add
    analyticAt_const).add ((analyticAt_fst.mul analyticAt_const).mul analyticAt_const)

omit [Fintype ι] in
theorem analyticAt_den (ε : ℝ) (i : ι) (x : ℂ × (Fin L → Fin 4 → ℂ)) :
    AnalyticAt ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => S.den a ε x.1 x.2 i) x := by
  unfold den
  simp only [dotV_self]
  exact ((((analyticAt_qx i 0 x).pow 2).neg.add (Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_qx i j.succ x).pow 2)).add analyticAt_const).sub analyticAt_const

theorem analyticAt_ratF {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d)
    {ε : ℝ} {x : ℂ × (Fin L → Fin 4 → ℂ)} (hx : ∀ i, S.den a ε x.1 x.2 i ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => S.ratF a P ε x.1 x.2) x :=
  (hP.an x).mul (Finset.analyticAt_fun_prod _ fun i _ => (analyticAt_den ε i x).inv (hx i))

theorem differentiableAt_ratF {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ}
    (hP : S.Numer a P d) {ε : ℝ} {t : ℂ} {w : Fin L → Fin 4 → ℂ}
    (hx : ∀ i, S.den a ε t w i ≠ 0) : DifferentiableAt ℂ (S.ratF a P ε t) w :=
  (analyticAt_ratF hP (x := (t, w)) hx).differentiableAt.comp w (f := fun w => (t, w))
    ((differentiableAt_const t).prodMk differentiableAt_id)

/-- The admissible shifts: every line has a real energy smaller than its mass. -/
def Gap (S : ProjLines L ι) (b : Fin L → ℝ) : Prop := ∀ i, S.off b i ^ 2 < S.M i ^ 2

/-- The bounds of the integrand on the contours, with one constant for all the lines. -/
theorem exists_norm_ratF_le {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d)
    {b : Fin L → ℝ} (hb : S.Gap b) :
    ∃ K δ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (z : ℂ) (ε : ℝ) (t : ℂ) (ℓ : Fin L → Fin 4 → ℝ),
      1 / 4 ≤ z.im → |z.re| + z.im ≤ 2 → 0 ≤ z.re * ε → ‖t‖ ≤ δ →
        (∀ i, S.den a ε t (shiftPt z b ℓ) i ≠ 0) ∧
          ‖S.ratF a P ε t (shiftPt z b ℓ)‖ ≤ K * S.maj d ℓ := by
  choose c' δ' hc' hδ' h using fun i => exists_le_norm_den_one (a := a) (hb i)
  choose K' hK' hq using fun i => exists_norm_qx_le (S := S) (a := a) b i
  obtain ⟨c, hc, hcle⟩ := exists_pos_le hc'
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le hδ'
  obtain ⟨K, hK, hKle⟩ := exists_le_all K'
  obtain ⟨C, hC, hg⟩ := hP.growth
  refine ⟨C * ∏ i, (K ^ d i * c⁻¹), min δ 1, by positivity, by positivity, min_le_right _ _,
    fun z ε t ℓ h1 h2 h3 ht => ?_⟩
  have hn : ∀ i, 0 < 1 + ‖rowv (S.row i) ℓ‖ := fun i => by positivity
  have hz : ‖z‖ ≤ 4 := by
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (show 0 ≤ z.im by linarith)] at this
    linarith
  have ht1 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have hD : ∀ i, c * (1 + ‖rowv (S.row i) ℓ‖) ^ 2 ≤ ‖S.den a ε t (shiftPt z b ℓ) i‖ := fun i =>
    (mul_le_mul_of_nonneg_right (hcle i) (by positivity)).trans
      (h i z ε t ℓ h1 h2 h3 ((ht.trans (min_le_left _ _)).trans (hδle i)))
  exact ⟨fun i => norm_pos_iff.1 ((mul_pos hc (pow_pos (hn i) 2)).trans_le (hD i)),
    norm_ratF_le hC hg hK hc hn ht1 (fun i => (hq i z t ℓ hz ht1).trans
      (mul_le_mul_of_nonneg_right (hKle i) (hn i).le)) hD⟩

private theorem half_mem {z : ℂ} (hz : z ∈ rotRect 2) :
    1 / 4 ≤ ((1 + I) / 2 * z).im ∧ |((1 + I) / 2 * z).re| + ((1 + I) / 2 * z).im ≤ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e1 : ((1 + I) / 2 * z).re = (z.re - z.im) / 2 := by simp; ring
  have e2 : ((1 + I) / 2 * z).im = (z.re + z.im) / 2 := by simp; ring
  rw [e1, e2]
  refine ⟨by linarith, ?_⟩
  rcases abs_cases ((z.re - z.im) / 2) with h | h <;> linarith

theorem maj_nonneg (d : ι → ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L → E) : 0 ≤ S.maj d ℓ := Finset.prod_nonneg fun _ _ => by positivity

theorem shiftBound_ratF {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d)
    (hd : S.PowerCount d) {b : Fin L → ℝ} (hb : S.Gap b) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, |t| ≤ δ → ShiftBound (fun ε => S.ratF a P ε t) b := by
  obtain ⟨K, δ, hK, hδ, hδ1, H⟩ := exists_norm_ratF_le (a := a) hP hb
  refine ⟨δ, hδ, hδ1, fun t ht => ?_⟩
  have ht' : ‖(t : ℂ)‖ ≤ δ := by rwa [norm_real, Real.norm_eq_abs]
  have hI1 : 1 / 4 ≤ I.im ∧ |I.re| + I.im ≤ 2 := by norm_num
  have h1I : 1 / 4 ≤ (1 + I).im ∧ |(1 + I).re| + (1 + I).im ≤ 2 := by norm_num
  have hrect : ∀ ε, 0 < ε → ∀ v, ∃ c, 0 < c ∧ ∀ i, ∀ z ∈ rotRect 2, ∀ τ : Fin L → ℝ,
      c * (1 + |rowv (S.row i) τ|) ^ 2 ≤ ‖S.den a ε t (shiftPt z b (joinMomenta τ v)) i‖ := by
    intro ε hε v
    choose c' hc' h using fun i => exists_le_norm_den_rect (a := a) (hb i) hε t v
    obtain ⟨c, hc, hcle⟩ := exists_pos_le hc'
    exact ⟨c, hc, fun i z hz τ =>
      (mul_le_mul_of_nonneg_right (hcle i) (by positivity)).trans (h i z hz τ)⟩
  have hfix : ∀ v, ∃ K', 0 ≤ K' ∧ ∀ τ : Fin L → ℝ,
      S.maj d (joinMomenta τ v) ≤ K' * S.maj d τ := by
    intro v
    refine ⟨∏ i, (1 + ‖rowv (S.row i) v‖) ^ d i, by positivity, fun τ => ?_⟩
    unfold maj
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (norm_rowv_join_le _ τ v) _)
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)) (by positivity)
        (by positivity)
    have := abs_rowv_le (S.row i) τ v
    rw [Real.norm_eq_abs]
    linarith
  refine ⟨fun ε hε z hz ℓ => ?_, fun z hz ℓ => ?_, fun ε hε v => ?_, fun v => ?_, ?_, fun ℓ => ?_⟩
  · obtain ⟨c, hc, h⟩ := hrect ε hε fun s j => ℓ s j.succ
    refine differentiableAt_ratF hP fun i => norm_pos_iff.1 (lt_of_lt_of_le ?_
      ((h i z hz fun s => ℓ s 0).trans_eq ?_))
    · positivity
    · congr 4
      funext s μ
      exact Fin.cases rfl (fun _ => rfl) μ
  · exact differentiableAt_ratF hP
      (H _ 0 t ℓ (half_mem hz).1 (half_mem hz).2 (by simp) ht').1
  · obtain ⟨c, hc, h⟩ := hrect ε hε v
    choose K' hK' hq using fun i => exists_norm_qx_le (S := S) (a := a) b i
    obtain ⟨K₁, hK₁, hKle⟩ := exists_le_all fun i => K' i * (1 + ‖rowv (S.row i) v‖)
    obtain ⟨C, hC, hg⟩ := hP.growth
    refine ⟨fun τ => C * (∏ i, (K₁ ^ d i * c⁻¹)) * S.maj d τ, hd.1.const_mul _,
      fun z hz τ => ?_⟩
    have hz4 : ‖z‖ ≤ 4 := by
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg h3, abs_of_nonneg (by linarith)] at this
      linarith
    refine norm_ratF_le hC hg hK₁ hc (n := fun i => 1 + |rowv (S.row i) τ|)
      (fun i => by positivity) (ht'.trans hδ1) (fun i => ?_) fun i => h i z hz τ
    refine (hq i z t _ hz4 (ht'.trans hδ1)).trans ?_
    calc _ ≤ K' i * ((1 + ‖rowv (S.row i) v‖) * (1 + |rowv (S.row i) τ|)) :=
          mul_le_mul_of_nonneg_left (norm_rowv_join_le _ τ v) (hK' i).le
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hKle i) (by positivity)
  · obtain ⟨K', hK', h⟩ := hfix v
    refine ⟨fun τ => K * K' * S.maj d τ, hd.1.const_mul _, fun z hz τ => ?_⟩
    refine (H _ 0 t _ (half_mem hz).1 (half_mem hz).2 (by simp) ht').2.trans ?_
    exact (mul_le_mul_of_nonneg_left (h τ) hK).trans_eq (mul_assoc _ _ _).symm
  · exact ⟨fun ℓ => K * S.maj d ℓ, hd.2.const_mul _,
      fun ε hε _ ℓ => (H _ ε t ℓ h1I.1 h1I.2 (by simpa using hε.le) ht').2,
      fun ℓ => (H _ 0 t ℓ hI1.1 hI1.2 (by simp) ht').2⟩
  · have hne := (H (1 + I) 0 t ℓ h1I.1 h1I.2 (by simp) ht').1
    have hc : ContinuousAt (fun ε : ℝ => S.ratF a P ε t (shiftPt (1 + I) b ℓ)) 0 := by
      unfold ratF
      refine continuousAt_const.mul (tendsto_finsetProd Finset.univ fun i _ =>
        ContinuousAt.tendsto (ContinuousAt.inv₀ (f := fun ε : ℝ =>
          S.den a ε t (shiftPt (1 + I) b ℓ) i) ?_ (hne i)))
      unfold den
      fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **The limit of the joint energy-first integral** at the real transfer `t`. -/
theorem tendsto_ratF {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d)
    (hd : S.PowerCount d) {b : Fin L → ℝ} (hb : S.Gap b) :
    ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun ε => jointEnergyFirstIntegral L fun ℓ =>
      S.ratF a P ε t fun s μ => ((ℓ s μ : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (I ^ L * ∫ ℓ, S.ratF a P 0 t (shiftPt I b ℓ))) := by
  obtain ⟨δ, hδ, -, h⟩ := shiftBound_ratF (a := a) hP hd hb
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
  exact (h t (by simpa using ht)).tendsto

variable (S a) in
/-- The transfer derivative of the integrand at `t = 0`, `ε = 0`. -/
noncomputable def dratF (P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ) (w : Fin L → Fin 4 → ℂ) : ℂ :=
  fderiv ℂ (fun x : ℂ × (Fin L → Fin 4 → ℂ) => S.ratF a P 0 x.1 x.2) (0, w) (1, 0)

theorem hasDerivAt_ratF_point {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ}
    (hP : S.Numer a P d) {w : Fin L → Fin 4 → ℂ} (hx : ∀ i, S.den a 0 0 w i ≠ 0) :
    HasDerivAt (fun t : ℂ => S.ratF a P 0 t w) (S.dratF a P w) 0 :=
  (analyticAt_ratF hP (x := (0, w)) hx).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (f := fun t : ℂ => (t, w)) ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const _ w))

/-- **The transfer derivative under the integral over the contour.** -/
theorem hasDerivAt_ratF {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d)
    (hd : S.PowerCount d) {b : Fin L → ℝ} (hb : S.Gap b) :
    (Integrable fun ℓ => S.ratF a P 0 0 (shiftPt I b ℓ)) ∧
      (Integrable fun ℓ => S.dratF a P (shiftPt I b ℓ)) ∧
      HasDerivAt (fun t : ℝ => ∫ ℓ, S.ratF a P 0 t (shiftPt I b ℓ))
        (∫ ℓ, S.dratF a P (shiftPt I b ℓ)) 0 := by
  obtain ⟨K, δ, hK, hδ, hδ1, H⟩ := exists_norm_ratF_le (a := a) hP hb
  have hI1 : 1 / 4 ≤ I.im ∧ |I.re| + I.im ≤ 2 := by norm_num
  have H' : ∀ t : ℂ, ‖t‖ ≤ δ → ∀ ℓ, _ := fun t ht ℓ => H I 0 t ℓ hI1.1 hI1.2 (by simp) ht
  have han : ∀ t : ℂ, ‖t‖ ≤ δ → ∀ ℓ, AnalyticAt ℂ
      (fun x : ℂ × (Fin L → Fin 4 → ℂ) => S.ratF a P 0 x.1 x.2) (t, shiftPt I b ℓ) :=
    fun t ht ℓ => analyticAt_ratF hP (H' t ht ℓ).1
  have hcont : ∀ t : ℂ, ‖t‖ ≤ δ → Continuous fun ℓ => S.ratF a P 0 t (shiftPt I b ℓ) :=
    fun t ht => continuous_iff_continuousAt.2 fun ℓ => (han t ht ℓ).continuousAt.comp
      (f := fun ℓ => (t, shiftPt I b ℓ)) (continuous_const.prodMk
        (continuous_shiftPt I b)).continuousAt
  have h0 : ‖(0 : ℂ)‖ ≤ δ := by simpa using hδ.le
  have hdc : Continuous fun ℓ => S.dratF a P (shiftPt I b ℓ) :=
    continuous_iff_continuousAt.2 fun ℓ => (((han 0 h0 ℓ).fderiv.continuousAt.comp
      (f := fun ℓ => ((0 : ℂ), shiftPt I b ℓ)) (continuous_const.prodMk
        (continuous_shiftPt I b)).continuousAt)).clm_apply continuousAt_const
  have hint : Integrable fun ℓ => S.ratF a P 0 0 (shiftPt I b ℓ) :=
    (hd.2.const_mul K).mono' (hcont 0 h0).aestronglyMeasurable (.of_forall fun ℓ => (H' 0 h0 ℓ).2)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hball : ∀ x ∈ Metric.ball (0 : ℂ) (δ / 2), ‖x‖ ≤ δ := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    linarith
  have hdiff : ∀ ℓ, ∀ x : ℂ, ‖x‖ ≤ δ →
      DifferentiableAt ℂ (fun t => S.ratF a P 0 t (shiftPt I b ℓ)) x := fun ℓ x hx =>
    (han x hx ℓ).differentiableAt.comp x (f := fun t : ℂ => (t, shiftPt I b ℓ))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (s := Metric.ball (0 : ℂ) (δ / 2)) (x₀ := (0 : ℂ))
    (F := fun t ℓ => S.ratF a P 0 t (shiftPt I b ℓ))
    (F' := fun x ℓ => deriv (fun t => S.ratF a P 0 t (shiftPt I b ℓ)) x)
    (bound := fun ℓ => K * S.maj d ℓ / (δ / 2)) (Metric.ball_mem_nhds _ hδ2)
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hδ2) fun x hx =>
      (hcont x (hball x hx)).aestronglyMeasurable) hint ?_ ?_
    ((hd.2.const_mul K).div_const _) ?_
  · have e : ∀ ℓ, deriv (fun t => S.ratF a P 0 t (shiftPt I b ℓ)) 0 =
        S.dratF a P (shiftPt I b ℓ) := fun ℓ =>
      (hasDerivAt_ratF_point hP (H' 0 h0 ℓ).1).deriv
    simp only [e] at key
    exact ⟨hint, key.1, by simpa using key.2.comp_ofReal (z := 0)⟩
  · refine hdc.aestronglyMeasurable.congr (.of_forall fun ℓ => ?_)
    exact (hasDerivAt_ratF_point hP (H' 0 h0 ℓ).1).deriv.symm
  · refine .of_forall fun ℓ x hx => ?_
    have hsub : ∀ y ∈ Metric.closedBall x (δ / 2), ‖y‖ ≤ δ := fun y hy => by
      rw [mem_ball_zero_iff] at hx
      rw [mem_closedBall_iff_norm] at hy
      have := norm_add_le x (y - x)
      rw [add_sub_cancel] at this
      linarith
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ2 (DifferentiableOn.diffContOnCl_ball
      (U := Metric.closedBall x (δ / 2)) (fun y hy =>
        (hdiff ℓ y (hsub y hy)).differentiableWithinAt) subset_rfl) fun y hy => ?_
    exact (H' y (hsub y (Metric.sphere_subset_closedBall hy)) ℓ).2
  · exact .of_forall fun ℓ x hx => (hdiff ℓ x (hball x hx)).hasDerivAt

end ProjLines

end QED.ChainProof.SetECtProj

end
