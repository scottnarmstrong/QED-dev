/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.Statements

/-!
# Removal of the fermion regulators

The electron and its Pauli-Villars copies have the same relative counterterms, fixed on the mass
shell of the electron. So a copy of squared mass `x`, in units of the squared electron mass, is not
subtracted on its own mass shell. Without photon regulators the polarization with a single closed
loop of this copy is not `U₀(s / x)`, with `U₀` the function of the electron: the shift of the mass
adds terms with `log x` and `(log x)²`, each with a function of `s / x`. This is an argument on
paper: `FlavourForm` states it, and this file does not prove it for any polarization.

If the three functions and their logarithmic derivatives are bounded by `t ^ θ` with `0 < θ < 2`,
the copies drop out when their masses tend to infinity, for all weights that satisfy the two
Pauli-Villars conditions (`fermionLimit_of_flavours`). The weights need not be bounded.
-/

@[expose] public section

open Filter Topology Set QED.WickModel QED.OrderNine
open QED.FourLoop.DressedLoop (fermionRemoval)

namespace QED.FourLoop.Nested

noncomputable section

/-- The contribution of a copy of squared mass `x` (in units of the squared electron mass), with the
relative counterterms of the electron. -/
def copy (U : Fin 3 → ℝ → ℝ) (x s : ℝ) : ℝ :=
  U 0 (s / x) + Real.log x * U 1 (s / x) + Real.log x ^ 2 * U 2 (s / x)

/-- **The flavour form**: without photon regulators the polarization is `U 0` for the electron, plus
the two copies with their weights. -/
def FlavourForm (S : Params → ℝ → ℝ) (U : Fin 3 → ℝ → ℝ) : Prop :=
  ∀ X : Params, Regulated X → ∀ s, 0 < s →
    S X s = U 0 s + X.c₁ * copy U (X.M₁ ^ 2 / X.m ^ 2) s + X.c₂ * copy U (X.M₂ ^ 2 / X.m ^ 2) s

/-- **The bound for unit mass**: the functions and their logarithmic derivatives are bounded by
`C t ^ θ` with `0 < θ < 2`, for all `t > 0`. In particular they vanish at `t = 0`. -/
def PowerBound (U : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ (C θ : ℝ) (V : Fin 3 → ℝ → ℝ), 0 < θ ∧ θ < 2 ∧ ∀ i t, 0 < t →
    HasDerivAt (U i) (V i t) t ∧ |U i t| ≤ C * t ^ θ ∧ |t * V i t| ≤ C * t ^ θ

/-! ### The two Pauli-Villars conditions -/

theorem pauliVillars_aux {g : ℝ → ℝ} {G κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ ξ, 1 ≤ ξ → |g ξ| ≤ G * ξ ^ (-κ) ∧ ∃ d, HasDerivAt g d ξ ∧ |ξ * d| ≤ G * ξ ^ (-κ))
    {x y c d : ℝ} (hy : 1 < y) (hyx : y < x) (h₁ : 1 + c + d = 0) (h₂ : 1 + c * x + d * y = 0) :
    |c * g x + d * g y| ≤ 2 * G * y ^ (-κ) := by
  choose! k hk using fun ξ hξ => (h ξ hξ).2
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g k hyx
    (fun ξ hξ => (hk ξ (hy.le.trans hξ.1)).1.continuousAt.continuousWithinAt)
    (fun ξ hξ => (hk ξ (hy.le.trans hξ.1.le)).1)
  have hξ1 : 1 ≤ ξ := hy.le.trans hξ.1.le
  have hd : g x - g y = k ξ * (x - y) := by
    rw [he, div_mul_cancel₀ _ (sub_pos.mpr hyx).ne']
  have e : c * g x + d * g y = (y - 1) * k ξ - g y := by
    linear_combination c * hd + (g y - k ξ * y) * h₁ + k ξ * h₂
  have hG : 0 ≤ G := by
    have := (abs_nonneg _).trans (h 1 le_rfl).1
    simpa using this
  have h3 : |(y - 1) * k ξ| ≤ G * y ^ (-κ) := by
    calc |(y - 1) * k ξ| ≤ |ξ * k ξ| := by
          rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hy),
            abs_of_pos (show 0 < ξ by linarith)]
          exact mul_le_mul_of_nonneg_right (by linarith [hξ.1]) (abs_nonneg _)
      _ ≤ G * ξ ^ (-κ) := (hk ξ hξ1).2
      _ ≤ G * y ^ (-κ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hξ.1.le (by linarith)) hG
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [(h y hy.le).1]

/-- A function of the squared mass that decays like `ξ ^ (-κ)` together with its logarithmic
derivative has a small Pauli-Villars sum, however large the weights are. -/
theorem pauliVillars {g : ℝ → ℝ} {G κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ ξ, 1 ≤ ξ → |g ξ| ≤ G * ξ ^ (-κ) ∧ ∃ d, HasDerivAt g d ξ ∧ |ξ * d| ≤ G * ξ ^ (-κ))
    {x y c d z : ℝ} (hx : 1 < x) (hy : 1 < y) (h₁ : 1 + c + d = 0) (h₂ : 1 + c * x + d * y = 0)
    (hz : 0 < z) (hzx : z ≤ x) (hzy : z ≤ y) :
    |c * g x + d * g y| ≤ 2 * G * z ^ (-κ) := by
  have hG : 0 ≤ G := by
    have := (abs_nonneg _).trans (h 1 le_rfl).1
    simpa using this
  have mono {w : ℝ} (hw : z ≤ w) : 2 * G * w ^ (-κ) ≤ 2 * G * z ^ (-κ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz hw (by linarith)) (by linarith)
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [add_comm]
    exact (pauliVillars_aux hκ h hx hxy (by linarith) (by linarith)).trans (mono hzx)
  · have : x = 1 := by linear_combination x * h₁ - h₂
    exact absurd this hx.ne'
  · exact (pauliVillars_aux hκ h hy hxy h₁ h₂).trans (mono hzy)

/-! ### One copy -/

theorem log_le {θ ξ : ℝ} (hθ : 0 < θ) (hξ : 1 ≤ ξ) :
    (1 + Real.log ξ) ^ 2 ≤ (1 + 4 / θ) ^ 2 * ξ ^ (θ / 2) := by
  have h0 := Real.log_nonneg hξ
  have h1 := Real.log_le_rpow_div (zero_le_one.trans hξ) (show 0 < θ / 4 by positivity)
  have h2 : (1 : ℝ) ≤ ξ ^ (θ / 4) := Real.one_le_rpow hξ (by positivity)
  have h3 : 1 + Real.log ξ ≤ (1 + 4 / θ) * ξ ^ (θ / 4) := by
    calc _ ≤ ξ ^ (θ / 4) + ξ ^ (θ / 4) / (θ / 4) := add_le_add h2 h1
      _ = _ := by field_simp
  calc (1 + Real.log ξ) ^ 2 ≤ ((1 + 4 / θ) * ξ ^ (θ / 4)) ^ 2 := by gcongr
    _ = _ := by
      have e : (ξ ^ (θ / 4)) ^ 2 = ξ ^ (θ / 2) := by
        rw [← Real.rpow_mul_natCast (by linarith)]
        congr 1
        push_cast
        ring
      rw [mul_pow, e]

theorem copy_bound {U V : Fin 3 → ℝ → ℝ} {C θ : ℝ} (hθ : 0 < θ)
    (h : ∀ i t, 0 < t →
      HasDerivAt (U i) (V i t) t ∧ |U i t| ≤ C * t ^ θ ∧ |t * V i t| ≤ C * t ^ θ)
    {s : ℝ} (hs : 0 < s) (ξ : ℝ) (hξ : 1 ≤ ξ) :
    |copy U ξ s| ≤ 2 * C * (1 + 4 / θ) ^ 2 * s ^ θ * ξ ^ (-(θ / 2)) ∧
      ∃ d, HasDerivAt (fun ξ => copy U ξ s) d ξ ∧
        |ξ * d| ≤ 2 * C * (1 + 4 / θ) ^ 2 * s ^ θ * ξ ^ (-(θ / 2)) := by
  have hξ0 : 0 < ξ := by linarith
  have ht : 0 < s / ξ := by positivity
  have hL := Real.log_nonneg hξ
  set L := Real.log ξ
  set b := C * (s / ξ) ^ θ
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0 _ ht).2.1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hb (by positivity)
  have key : 2 * (1 + L) ^ 2 * b ≤ 2 * C * (1 + 4 / θ) ^ 2 * s ^ θ * ξ ^ (-(θ / 2)) := by
    have e : (s / ξ) ^ θ = s ^ θ * (ξ ^ (-(θ / 2)) * ξ ^ (-(θ / 2))) := by
      rw [Real.div_rpow hs.le hξ0.le, ← Real.rpow_add hξ0, div_eq_mul_inv,
        ← Real.rpow_neg hξ0.le]
      ring_nf
    have e' : ξ ^ (θ / 2) * ξ ^ (-(θ / 2)) = 1 := by
      rw [← Real.rpow_add hξ0, add_neg_cancel, Real.rpow_zero]
    calc 2 * (1 + L) ^ 2 * b ≤ 2 * ((1 + 4 / θ) ^ 2 * ξ ^ (θ / 2)) * b := by
          gcongr
          exact log_le hθ hξ
      _ = 2 * C * (1 + 4 / θ) ^ 2 * s ^ θ * ξ ^ (-(θ / 2)) * (ξ ^ (θ / 2) * ξ ^ (-(θ / 2))) := by
          simp only [b, e]
          ring
      _ = _ := by rw [e', mul_one]
  constructor
  · refine le_trans ?_ key
    calc |copy U ξ s| ≤ |U 0 (s / ξ)| + L * |U 1 (s / ξ)| + L ^ 2 * |U 2 (s / ξ)| := by
          unfold copy
          refine (abs_add_three _ _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg (sq_nonneg L)]
      _ ≤ b + L * b + L ^ 2 * b := by
          gcongr
          exacts [(h 0 _ ht).2.1, (h 1 _ ht).2.1, (h 2 _ ht).2.1]
      _ ≤ 2 * (1 + L) ^ 2 * b := by nlinarith [mul_nonneg hL hb, mul_nonneg (sq_nonneg L) hb]
  · have hq : HasDerivAt (fun ξ : ℝ => s / ξ) (-(s / ξ) / ξ) ξ :=
      ((hasDerivAt_const ξ s).div (hasDerivAt_id' ξ) hξ0.ne').congr_deriv (by field_simp; ring)
    have hl : HasDerivAt Real.log ξ⁻¹ ξ := Real.hasDerivAt_log hξ0.ne'
    have hU (i : Fin 3) := (h i _ ht).1.comp ξ hq
    refine ⟨_, ((hU 0).add (hl.mul (hU 1))).add ((hl.pow 2).mul (hU 2)), le_trans ?_ key⟩
    set t := s / ξ
    have e : ξ * (V 0 t * (-t / ξ) + (ξ⁻¹ * U 1 t + L * (V 1 t * (-t / ξ))) +
        ((2 : ℕ) * L ^ (2 - 1) * ξ⁻¹ * U 2 t + L ^ 2 * (V 2 t * (-t / ξ)))) =
        -(t * V 0 t) + U 1 t + -(L * (t * V 1 t)) + 2 * L * U 2 t + -(L ^ 2 * (t * V 2 t)) := by
      push_cast
      field_simp
      ring
    refine (congrArg abs e).trans_le ?_
    calc _ ≤ |t * V 0 t| + |U 1 t| + L * |t * V 1 t| + 2 * L * |U 2 t| + L ^ 2 * |t * V 2 t| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_))
              ?_)) ?_)
          · rw [abs_neg]
          · rw [abs_neg, abs_mul, abs_of_nonneg hL]
          · rw [abs_mul, abs_of_nonneg (by positivity)]
          · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg L)]
      _ ≤ b + b + L * b + 2 * L * b + L ^ 2 * b := by
          gcongr
          exacts [(h 0 _ ht).2.2, (h 1 _ ht).2.1, (h 1 _ ht).2.2, (h 2 _ ht).2.1, (h 2 _ ht).2.2]
      _ ≤ 2 * (1 + L) ^ 2 * b := by nlinarith [mul_nonneg hL hb, mul_nonneg (sq_nonneg L) hb]

/-! ### The limit -/

/-- **The fermion regulators from the flavour form**: with the bounds for unit mass the copies drop
out, and the function of the electron remains. -/
theorem fermionLimit_of_flavours {S : Params → ℝ → ℝ} {U : Fin 3 → ℝ → ℝ} (hS : FlavourForm S U)
    (hU : PowerBound U) : FermionLimit S (U 0) := by
  obtain ⟨C, θ, V, hθ, hθ2, h⟩ := hU
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 1 one_pos).2.1
  set K := 4 * C * (1 + 4 / θ) ^ 2
  let z (X : Params) : ℝ := min (X.M₁ / X.m) (X.M₂ / X.m)
  have hreg : ∀ᶠ X in fermionRemoval, Regulated X := mem_inf_of_right (mem_principal_self _)
  have hz : Tendsto z fermionRemoval atTop := tendsto_comap.mono_left inf_le_left
  have key : ∀ X, Regulated X → ∀ s, 0 < s → |S X s - U 0 s| ≤ K * s ^ θ * z X ^ (-(θ / 2)) := by
    intro X hX s hs
    have hm := hX.hm
    have h1 : 1 < X.M₁ / X.m := (one_lt_div hm).mpr hX.h₁
    have h2 : 1 < X.M₂ / X.m := (one_lt_div hm).mpr hX.h₂
    have sq {w : ℝ} (hw : 1 < w) : 1 < w ^ 2 ∧ w ≤ w ^ 2 := ⟨by nlinarith, by nlinarith⟩
    rw [hS X hX s hs, add_assoc, add_sub_cancel_left, ← div_pow, ← div_pow]
    refine (pauliVillars (by positivity) (copy_bound hθ h hs) (sq h1).1 (sq h2).1 hX.ha ?_
      (lt_min (by linarith) (by linarith)) ((min_le_left _ _).trans (sq h1).2)
      ((min_le_right _ _).trans (sq h2).2)).trans_eq (by ring)
    have := hX.hb
    field_simp
    linear_combination this
  constructor
  · refine ⟨C + K, θ, hθ2, ?_⟩
    filter_upwards [hreg] with X hX s hs
    have h1 : 1 ≤ z X :=
      le_min ((one_le_div hX.hm).mpr hX.h₁.le) ((one_le_div hX.hm).mpr hX.h₂.le)
    have h2 : z X ^ (-(θ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have h3 : s ^ θ ≤ (1 + s) ^ θ := Real.rpow_le_rpow hs.le (by linarith) hθ.le
    have h4 : 0 ≤ s ^ θ := by positivity
    have hK : 0 ≤ K := by positivity
    calc |S X s| = |U 0 s + (S X s - U 0 s)| := by rw [add_sub_cancel]
      _ ≤ C * s ^ θ + K * s ^ θ * 1 := (abs_add_le _ _).trans (add_le_add (h 0 s hs).2.1
          ((key X hX s hs).trans (by gcongr)))
      _ = (C + K) * s ^ θ := by ring
      _ ≤ _ := by gcongr
  · intro s hs
    have h1 : Tendsto (fun X => K * s ^ θ * z X ^ (-(θ / 2))) fermionRemoval (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (show 0 < θ / 2 by positivity)).comp hz).const_mul
        (K * s ^ θ)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    filter_upwards [hreg] with X hX
    rw [Real.dist_eq]
    exact key X hX s hs

end

end QED.FourLoop.Nested

end
