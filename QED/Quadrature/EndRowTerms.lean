/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Prod.Lex.Basic
import QED.Quadrature.MajorantGrowth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The singular end of a linear system: one row for each condition

`Y' = B Y` for `0 < x ≤ 1`, with a singular point at `x = 0`. A combination `∑ i, f x i * Y x i` of
the functions is known to have a finite limit `ζ` for `x → 0`. Rows `ℓ a` that solve the adjoint
equation up to a small error, and that give the combination as a sum of terms
`x ^ k (log x) ^ j`, turn this into linear conditions for the values `Y 1`: the row of a term that
is singular at `0` vanishes on `Y 1`, and the row of the constant term has the value `ζ`.

The solution may have a small inhomogeneity `r`. So the rows can be applied to the difference of a
solution and an approximate solution.

`EndTerms` has the hypotheses. The terms with `k > 0` belong to it too: they vanish at `0` and give
no condition, but without them the rest of the combination would not be small. Their rows may be
cut at a low order, because only `k + s > 0` is needed for the order `s` of the error.
`EndTerms.conditions` is the result.

The proof: `growth` gives a crude bound for the solution (`EndTerms.bound`). With it each row has a
limit at `0`, with an explicit error (`EndTerms.exists_limit`). The terms with `k ≤ 0` have
different sizes for `x → 0`, so that a combination of them with a finite limit is constant
(`coeff_of_tendsto`).
-/

public section

open Filter Set
open scoped Topology

namespace QED.Quadrature

/-- **The hypotheses for the rows at a singular end.** `n` functions `Y` and rows `ℓ` for the
terms `x ^ k a * (log x) ^ j a`.

* `growth`: the crude bound of the system, for the functions `x ^ p i * Y i` with the weights `w`:
  they grow at most like `x ^ (-κ)`.
* `residual`: the row `a` solves the adjoint equation up to an error of the order `s a` beyond the
  crude bound; the numbers `δ a` are small for the rows that are used with high precision.
* `expand`: the combination `f` is the sum of the terms, up to an error of the order `t` beyond the
  crude bound. -/
structure EndTerms {n : ℕ} {ι : Type*} [Fintype ι] (B : ℝ → Fin n → Fin n → ℝ) (f : ℝ → Fin n → ℝ)
    (ℓ ℓ' : ι → ℝ → Fin n → ℝ) (k : ι → ℤ) (j : ι → ℕ) (w : Fin n → ℝ) (p : Fin n → ℕ)
    (κ : ℝ) (s : ι → ℝ) (t : ℝ) (δ : ι → Fin n → ℝ) (C : ℝ) : Prop where
  weight : ∀ i, 0 < w i
  rate : 0 ≤ κ
  order : ∀ a, s a ≠ 0
  rest : 0 < t
  growth : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
    p i * w i + ∑ l, x * |B x i l| * x ^ ((p i : ℤ) - p l) * w l ≤ κ * w i
  deriv : ∀ a, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => ℓ a x i) (ℓ' a x i) x
  residual : ∀ a, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
    |ℓ' a x i + ∑ l, ℓ a x l * B x l i| ≤ δ a i * x ^ (κ + p i + s a - 1)
  expand : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
    |f x i - ∑ a, x ^ k a * Real.log x ^ j a * ℓ a x i| ≤ C * x ^ (κ + p i + t)
  terms : Function.Injective fun a => (k a, j a)
  above : ∀ a, 0 < k a + s a

/-! ### Powers and logarithms -/

theorem tendsto_rpow_mul_log_pow {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Tendsto (fun x : ℝ => x ^ r * Real.log x ^ j) (𝓝[>] 0) (𝓝 0) := by
  have h0 : 0 < r / (j + 1) := by positivity
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero h0
  have h2 : Tendsto (fun x : ℝ => x ^ (r / (j + 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (r / (j + 1)) (Or.inr h0.le)).tendsto
    rw [Real.zero_rpow h0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.pow j).mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  rw [mul_pow, mul_assoc, ← Real.rpow_natCast (x ^ (r / (j + 1))), ← Real.rpow_mul hx.le,
    ← Real.rpow_add hx, mul_comm]
  congr 2
  field_simp

/-- A term that is smaller at `0`: a higher power, or the same power and fewer logarithms. -/
theorem tendsto_term_div {k k' : ℤ} {j j' : ℕ} (h : k < k' ∨ k = k' ∧ j' < j) :
    Tendsto (fun x : ℝ => x ^ k' * Real.log x ^ j' / (x ^ k * Real.log x ^ j)) (𝓝[>] 0)
      (𝓝 0) := by
  have hl : ∀ᶠ x : ℝ in 𝓝[>] 0, Real.log x < -1 :=
    Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1)
  rcases h with h | ⟨rfl, h⟩
  · have hr : (0 : ℝ) < ((k' - k : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 h
    have h1 := (tendsto_rpow_mul_log_pow hr j').norm
    rw [norm_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hl, self_mem_nhdsWithin] with x h2 h3
    have h3 : 0 < x := h3
    have h6 : (1 : ℝ) ≤ |Real.log x| := by rw [abs_of_neg (by linarith)]; linarith
    have h4 : (1 : ℝ) ≤ |Real.log x| ^ j := one_le_pow₀ h6
    have h7 : 0 < ‖x ^ k‖ := norm_pos_iff.2 (zpow_ne_zero _ h3.ne')
    rw [Real.rpow_intCast, zpow_sub₀ h3.ne', norm_div, norm_mul, norm_mul, norm_mul, norm_div,
      norm_pow, norm_pow, Real.norm_eq_abs (Real.log x), div_le_iff₀ (mul_pos h7 (by positivity))]
    have h5 : ‖x ^ k'‖ / ‖x ^ k‖ * |Real.log x| ^ j' * (‖x ^ k‖ * |Real.log x| ^ j) =
        ‖x ^ k'‖ * |Real.log x| ^ j' * |Real.log x| ^ j := by
      field_simp
    rw [h5]
    exact le_mul_of_one_le_right (by positivity) h4
  · have h1 : Tendsto (fun x : ℝ => (Real.log x)⁻¹ ^ (j - j')) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).pow (j - j')
      rwa [zero_pow (by omega)] at this
    refine h1.congr' ?_
    filter_upwards [hl, self_mem_nhdsWithin] with x h2 h3
    have h3 : 0 < x := h3
    have h4 : Real.log x ≠ 0 := by linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j' + m + 1 - j' = m + 1 by omega, add_assoc, pow_add, inv_pow]
    field_simp
    ring

/-- **The terms are independent**: if a combination of terms `x ^ k (log x) ^ j` with different
pairs `(k, j)` tends to `ζ`, the only term with `k ≤ 0` is the constant term, with the coefficient
`ζ`. -/
theorem coeff_of_tendsto {ι : Type*} [Fintype ι] {k : ι → ℤ} {j : ι → ℕ} {c : ι → ℝ} {ζ : ℝ}
    (hi : Function.Injective fun a => (k a, j a))
    (h : Tendsto (fun x : ℝ => ∑ a, c a * (x ^ k a * Real.log x ^ j a)) (𝓝[>] 0) (𝓝 ζ))
    (a : ι) (ha0 : k a ≤ 0) : c a = if k a = 0 ∧ j a = 0 then ζ else 0 := by
  classical
  have key (a : ι) (ha0 : k a ≤ 0) (ha : ¬(k a = 0 ∧ j a = 0)) : c a = 0 := by
    by_contra hc
    obtain ⟨b, hb, hm⟩ := (Finset.univ.filter fun a =>
      (k a ≤ 0 ∧ ¬(k a = 0 ∧ j a = 0)) ∧ c a ≠ 0).exists_max_image (fun a => toLex (-k a, j a))
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ⟨ha0, ha⟩, hc⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hm
    have hdom (a : ι) (hab : a ≠ b) (hca : c a ≠ 0) : k b < k a ∨ k b = k a ∧ j a < j b := by
      by_cases h0 : k a = 0 ∧ j a = 0
      · have := hb.1
        omega
      · by_cases h3 : k a ≤ 0
        swap
        · have := hb.1.1
          omega
        have h1 := hm a ⟨⟨h3, h0⟩, hca⟩
        rw [Prod.Lex.toLex_le_toLex] at h1
        have h2 : k a = k b → j a ≠ j b := fun e e' => hab (hi (Prod.ext e e'))
        simp only at h1
        omega
    have h1 : Tendsto (fun x : ℝ => (∑ a, c a * (x ^ k a * Real.log x ^ j a)) *
        (x ^ (0 : ℤ) * Real.log x ^ 0 / (x ^ k b * Real.log x ^ j b))) (𝓝[>] 0) (𝓝 (ζ * 0)) :=
      h.mul (tendsto_term_div (by have := hb.1; omega))
    have h2 : Tendsto (fun x : ℝ => ∑ a, c a * (x ^ k a * Real.log x ^ j a /
        (x ^ k b * Real.log x ^ j b))) (𝓝[>] 0) (𝓝 (∑ a, if a = b then c b else 0)) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1),
          self_mem_nhdsWithin] with x h3 h4
        have h4 : 0 < x := h4
        have h5 : Real.log x ≠ 0 := by linarith
        rw [div_self (by positivity), mul_one]
      · rw [ite_eq_right hab]
        by_cases hca : c a = 0
        · simp [hca]
        · simpa using (tendsto_term_div (hdom a hab hca)).const_mul (c a)
    rw [Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)] at h2
    refine hb.2 (tendsto_nhds_unique h2 ?_)
    rw [mul_zero] at h1
    refine h1.congr fun x => ?_
    rw [zpow_zero, pow_zero, one_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  split_ifs with ha
  · have h1 : Tendsto (fun x : ℝ => ∑ b, c b * (x ^ k b * Real.log x ^ j b)) (𝓝[>] 0)
        (𝓝 (∑ b, if b = a then c a else 0)) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      by_cases hb : b = a
      · subst hb
        rw [ite_eq_left rfl, ha.1, ha.2]
        simp
      · rw [ite_eq_right hb]
        by_cases hk : k b ≤ 0
        · rw [key b hk fun h' => hb (hi (Prod.ext (h'.1.trans ha.1.symm) (h'.2.trans ha.2.symm)))]
          simp
        · have h2 := (tendsto_term_div (k := 0) (k' := k b) (j := 0) (j' := j b)
            (Or.inl (not_le.1 hk))).const_mul (c b)
          simpa using h2
    rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)] at h1
    exact tendsto_nhds_unique h1 h
  · exact key a ha0 ha

/-! ### A function with a small derivative -/

/-- A function on `(0, 1]` whose derivative is at most `K x ^ (s - 1)` has a limit at `0`. -/
theorem exists_limit_of_deriv {c c' : ℝ → ℝ} {K s : ℝ} (hs : 0 < s)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt c (c' x) x)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, |c' x| ≤ K * x ^ (s - 1)) :
    ∃ L, Tendsto c (𝓝[>] 0) (𝓝 L) ∧ ∀ x ∈ Ioc (0 : ℝ) 1, |c x - L| ≤ K * x ^ s / s := by
  have hp (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      HasDerivAt (fun x => K * x ^ s / s) (K * x ^ (s - 1)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := s) (Or.inl hx.1.ne')).const_mul K).div_const
      s).congr_deriv ?_
    field_simp
  have hD : interior (Ioc (0 : ℝ) 1) ⊆ Ioc 0 1 := interior_subset
  have mono {g g' : ℝ → ℝ} (hg : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt g (g' x) x)
      (h0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g' x) : MonotoneOn g (Ioc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hD hx)).differentiableAt.differentiableWithinAt)
      fun x hx => by rw [(hg x (hD hx)).deriv]; exact h0 x (hD hx)
  have h1 : MonotoneOn (fun x => c x + K * x ^ s / s) (Ioc 0 1) :=
    mono (fun x hx => (hc x hx).add (hp x hx)) fun x hx => by linarith [(abs_le.1 (h x hx)).1]
  have h2 : MonotoneOn (fun x => K * x ^ s / s - c x) (Ioc 0 1) :=
    mono (fun x hx => (hp x hx).sub (hc x hx)) fun x hx => by linarith [(abs_le.1 (h x hx)).2]
  have h01 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h 1 h01)
  have hq (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ K * x ^ s / s := by
    have := hx.1
    positivity
  have h3 := (h1.mono Ioo_subset_Ioc_self).tendsto_nhdsWithin_Ioo_right (by norm_num)
    ⟨c 1 - K / s, by
    rintro _ ⟨x, hx, rfl⟩
    have h4 := h2 (Ioo_subset_Ioc_self hx) h01 hx.2.le
    have h5 := hq x (Ioo_subset_Ioc_self hx)
    simp only [Real.one_rpow, mul_one] at h4 ⊢
    linarith⟩
  have h4 : Tendsto (fun x : ℝ => K * x ^ s / s) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_rpow_mul_log_pow hs 0).const_mul K).div_const s
    simpa using this
  have h5 := h3.sub h4
  simp only [add_sub_cancel_right, sub_zero] at h5
  refine ⟨_, h5, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
  · have h6 : ∀ᶠ y in 𝓝[>] (0 : ℝ), c y + K * y ^ s / s ≤ c x + K * x ^ s / s := by
      filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
      exact h1 ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2
    have h7 := le_of_tendsto h3 h6
    linarith
  · have h6 : ∀ᶠ y in 𝓝[>] (0 : ℝ), c x - K * x ^ s / s ≤ c y - K * y ^ s / s := by
      filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
      have := h2 ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2
      simp only at this
      linarith
    have h7 := ge_of_tendsto (h5.sub h4) h6
    linarith

/-- The same for an exponent `s ≠ 0`. For `s < 0` the number `L` is the value at `1`. -/
theorem exists_const_of_deriv {c c' : ℝ → ℝ} {K s : ℝ} (hs : s ≠ 0)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt c (c' x) x)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, |c' x| ≤ K * x ^ (s - 1)) :
    ∃ L, ∀ x ∈ Ioc (0 : ℝ) 1, |c x - L| ≤ K * x ^ s / |s| := by
  rcases lt_or_gt_of_ne hs with hs | hs
  swap
  · obtain ⟨L, -, hL⟩ := exists_limit_of_deriv hs hc h
    exact ⟨L, by rwa [abs_of_pos hs]⟩
  have h01 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h 1 h01)
  refine ⟨c 1, fun x hx => ?_⟩
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun y hy => ⟨hx.1.trans_le hy.1, hy.2⟩
  have hp (y : ℝ) (hy : y ∈ Icc x 1) :
      HasDerivAt (fun y => K * y ^ s / s) (K * y ^ (s - 1)) y := by
    refine (((Real.hasDerivAt_rpow_const (p := s) (Or.inl (hsub hy).1.ne')).const_mul K).div_const
      s).congr_deriv ?_
    field_simp
  have hi : interior (Icc x 1) ⊆ Icc x 1 := interior_subset
  have mono {g g' : ℝ → ℝ} (hg : ∀ y ∈ Icc x 1, HasDerivAt g (g' y) y)
      (h0 : ∀ y ∈ Icc x 1, 0 ≤ g' y) : g x ≤ g 1 :=
    monotoneOn_of_deriv_nonneg (convex_Icc x 1)
      (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hg y (hi hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hg y (hi hy)).deriv]; exact h0 y (hi hy))
      ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2
  have h1 := mono (fun y hy => (hc y (hsub hy)).add (hp y hy)) fun y hy => by
    linarith [(abs_le.1 (h y (hsub hy))).1]
  have h2 := mono (fun y hy => (hp y hy).sub (hc y (hsub hy))) fun y hy => by
    linarith [(abs_le.1 (h y (hsub hy))).2]
  simp only [Pi.add_apply, Pi.sub_apply, Real.one_rpow, mul_one] at h1 h2
  have h3 : K / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos hK hs.le
  rw [abs_of_neg hs, div_neg, abs_le]
  constructor <;> linarith

/-! ### The bound of the solution and the limits of the rows -/

section

variable {n : ℕ} {ι : Type*} [Fintype ι] {B : ℝ → Fin n → Fin n → ℝ} {f : ℝ → Fin n → ℝ}
    {ℓ ℓ' : ι → ℝ → Fin n → ℝ}
  {k : ι → ℤ} {j : ι → ℕ} {w : Fin n → ℝ} {p : Fin n → ℕ} {κ t : ℝ}
  {s : ι → ℝ} {δ : ι → Fin n → ℝ} {C : ℝ} {Y r : ℝ → Fin n → ℝ}
  {M ρ τ : ℝ} {lam : ι → Fin n → ℝ}

/-- **The crude bound of the solution** with an inhomogeneity `r`. -/
theorem EndTerms.bound (H : EndTerms B f ℓ ℓ' k j w p κ s t δ C) (hτ : 0 < κ + τ)
    (hY : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => Y x i) (∑ l, B x i l * Y x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ w i * (ρ * x ^ (τ - p i - 1)))
    (h1 : ∀ i, |Y 1 i| ≤ w i * M) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (i : Fin n) :
    |Y x i| ≤ w i * (M + ρ / (κ + τ)) * x ^ (-κ - p i) := by
  have hρ : 0 ≤ ρ := by
    have := (abs_nonneg _).trans (hr 1 (by simp) i)
    rw [Real.one_rpow, mul_one] at this
    exact nonneg_of_mul_nonneg_right this (H.weight i)
  have hu (u : ℝ) (hu : 0 ≤ u) : Real.exp (-u) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  set b : ℝ := -Real.log x with hb
  have hb0 : 0 ≤ b := by have := Real.log_nonpos hx.1.le hx.2; linarith
  have hbx : Real.exp (-b) = x := by rw [hb, neg_neg, Real.exp_log hx.1]
  let E : ℝ → ℝ := fun u => Real.exp (-u)
  let y : ℝ → Fin n → ℝ := fun u i => E u ^ p i * Y (E u) i
  let y' : ℝ → Fin n → ℝ := fun u i => -(p i * (E u ^ p i * Y (E u) i) +
    E u ^ p i * (E u * (∑ l, B (E u) i l * Y (E u) l + r (E u) i)))
  have hy : ∀ u ∈ Icc 0 b, ∀ i, HasDerivAt (fun u => y u i) (y' u i) u := by
    intro u hu' i
    have e1 : HasDerivAt E (-E u) u := by
      exact ((hasDerivAt_neg u).exp).congr_deriv (by simp [E])
    have e2 := (hY (E u) (hu u hu'.1) i).comp u e1
    refine ((e1.pow (p i)).mul e2).congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply, y']
    rcases Nat.eq_zero_or_pos (p i) with h0 | h0
    · simp [h0]
      ring
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt h0
      rw [hq]
      simp only [zero_add, Nat.add_sub_cancel]
      push_cast
      ring
  have hW (u : ℝ) : HasDerivAt (fun u => Real.exp (κ * u) * (M + ρ / (κ + τ)) -
      ρ * Real.exp (-τ * u) / (κ + τ)) (κ * (Real.exp (κ * u) * (M + ρ / (κ + τ))) -
      -τ * (ρ * Real.exp (-τ * u) / (κ + τ))) u := by
    have e1 := (((hasDerivAt_id u).const_mul κ).exp).mul_const (M + ρ / (κ + τ))
    have e2 := ((((hasDerivAt_id u).const_mul (-τ)).exp).const_mul ρ).div_const (κ + τ)
    exact (e1.sub e2).congr_deriv (by simp; ring)
  have hg := le_of_majorant (κ := κ) (w := w) (y := y) (y' := y')
    (g := fun u => ρ * Real.exp (-τ * u)) hb0 H.weight hy (fun u hu' M' hM' hj i => by
      have hx' := hu u hu'.1
      have h0 : 0 < E u := hx'.1
      have e0 (l : Fin n) : |Y (E u) l| ≤ E u ^ (-(p l : ℤ)) * (w l * M') := by
        have := hj l
        simp only [y, abs_mul, abs_pow, abs_of_pos h0] at this
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
        exact this
      simp only [y', abs_neg]
      have e1 : |E u ^ p i * Y (E u) i| ≤ w i * M' := hj i
      have e2 : E u ^ p i * (E u * |r (E u) i|) ≤ w i * (ρ * Real.exp (-τ * u)) := by
        have e3 : E u ^ (τ - p i - 1) * (E u ^ p i * E u) = Real.exp (-τ * u) := by
          rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add h0, ← Real.exp_mul]
          congr 1
          push_cast
          ring
        rw [← e3]
        calc _ = |r (E u) i| * (E u ^ p i * E u) := by ring
          _ ≤ w i * (ρ * E u ^ (τ - p i - 1)) * (E u ^ p i * E u) :=
            mul_le_mul_of_nonneg_right (hr _ hx' i) (by positivity)
          _ = _ := by ring
      calc _ ≤ |(p i : ℝ) * (E u ^ p i * Y (E u) i)| +
            |E u ^ p i * (E u * (∑ l, B (E u) i l * Y (E u) l + r (E u) i))| := abs_add_le _ _
        _ ≤ p i * (w i * M') + (∑ l, E u * |B (E u) i l| * E u ^ ((p i : ℤ) - p l) * w l * M' +
            w i * (ρ * Real.exp (-τ * u))) := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)
          · rw [abs_mul, abs_mul, abs_pow, abs_of_pos h0]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl))
              h0.le) (by positivity)).trans ?_
            rw [mul_add, mul_add]
            refine add_le_add ?_ e2
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            calc _ ≤ E u ^ p i * (E u * (|B (E u) i l| * (E u ^ (-(p l : ℤ)) * (w l * M')))) := by
                  gcongr
                  exact e0 l
              _ = _ := by
                  rw [sub_eq_add_neg, zpow_add₀ h0.ne', zpow_natCast]
                  ring
        _ = (p i * w i + ∑ l, E u * |B (E u) i l| * E u ^ ((p i : ℤ) - p l) * w l) * M' +
            w i * (ρ * Real.exp (-τ * u)) := by
          rw [add_mul, Finset.sum_mul]
          ring
        _ ≤ κ * w i * M' + w i * (ρ * Real.exp (-τ * u)) :=
          add_le_add (mul_le_mul_of_nonneg_right (H.growth _ hx' i) hM') le_rfl
        _ = _ := by ring)
    (fun u _ => hW u) (fun u _ => le_of_eq (by field_simp; ring))
    (fun i => by simpa [y, E] using h1 i) i
  have hEb : E b = x := hbx
  have h2 : 0 ≤ ρ * Real.exp (-τ * b) / (κ + τ) := by positivity
  have hg' := hg.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h2) (H.weight i).le)
  simp only [y, hEb, abs_mul, abs_pow, abs_of_pos hx.1] at hg'
  have e3 : Real.exp (κ * b) = x ^ (-κ) := by
    rw [Real.rpow_def_of_pos hx.1, hb]
    ring_nf
  rw [e3] at hg'
  rw [sub_eq_add_neg, Real.rpow_add hx.1, Real.rpow_neg hx.1.le (p i : ℝ), Real.rpow_natCast,
    ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx.1 _), mul_comm]
  exact hg'.trans_eq (by ring)

/-- **The limit of a row** on the solution, with its error; for `s a < 0` a bound of the growth. -/
theorem EndTerms.exists_limit (H : EndTerms B f ℓ ℓ' k j w p κ s t δ C) (hτ : 0 < κ + τ)
    (hℓ : ∀ a, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |ℓ a x i| ≤ lam a i * x ^ (p i + s a - τ))
    (hY : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => Y x i) (∑ l, B x i l * Y x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ w i * (ρ * x ^ (τ - p i - 1)))
    (h1 : ∀ i, |Y 1 i| ≤ w i * M) (a : ι) :
    ∃ L, ∀ x ∈ Ioc (0 : ℝ) 1,
      |∑ i, ℓ a x i * Y x i - L| ≤ ((∑ i, δ a i * w i) * (M + ρ / (κ + τ)) +
        (∑ i, lam a i * w i) * ρ) * x ^ s a / |s a| := by
  refine exists_const_of_deriv
    (c' := fun x => ∑ i, (ℓ' a x i + ∑ l, ℓ a x l * B x l i) * Y x i + ∑ i, ℓ a x i * r x i)
    (H.order a) (fun x hx => ?_) fun x hx => ?_
  · refine (HasDerivAt.fun_sum fun i _ => (H.deriv a x hx i).mul (hY x hx i)).congr_deriv ?_
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [add_assoc]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      refine (mul_le_mul (H.residual a x hx i) (H.bound hτ hY hr h1 hx i) (abs_nonneg _)
        ((abs_nonneg _).trans (H.residual a x hx i))).trans_eq ?_
      have e : x ^ (κ + p i + s a - 1) * x ^ (-κ - p i) = x ^ (s a - 1) := by
        rw [← Real.rpow_add hx.1]
        ring_nf
      rw [← e]
      ring
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      refine (mul_le_mul (hℓ a x hx i) (hr x hx i) (abs_nonneg _)
        ((abs_nonneg _).trans (hℓ a x hx i))).trans_eq ?_
      have e : x ^ (p i + s a - τ) * x ^ (τ - p i - 1) = x ^ (s a - 1) := by
        rw [← Real.rpow_add hx.1]
        ring_nf
      rw [← e]
      ring

/-- **The conditions at a singular end**: if the combination `f` of a solution tends to `ζ`, the
row of each term with `k ≤ 0` has at `x = 1` the value `ζ` for the constant term and `0` for the
other terms, up to an error. The solution has the size `M` at `x = 1` and satisfies the system up
to the inhomogeneity `r`, which has the size `ρ` and the order `τ`; `lam` are bounds for the rows.
-/
theorem EndTerms.conditions {ζ : ℝ} (H : EndTerms B f ℓ ℓ' k j w p κ s t δ C) (hτ : 0 < κ + τ)
    (hℓ : ∀ a, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |ℓ a x i| ≤ lam a i * x ^ (p i + s a - τ))
    (hY : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => Y x i) (∑ l, B x i l * Y x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ w i * (ρ * x ^ (τ - p i - 1)))
    (h1 : ∀ i, |Y 1 i| ≤ w i * M)
    (hf : Tendsto (fun x => ∑ i, f x i * Y x i) (𝓝[>] 0) (𝓝 ζ)) (a : ι) (ha : k a ≤ 0) :
    |∑ i, ℓ a 1 i * Y 1 i - if k a = 0 ∧ j a = 0 then ζ else 0| ≤
      ((∑ i, δ a i * w i) * (M + ρ / (κ + τ)) + (∑ i, lam a i * w i) * ρ) / s a := by
  choose L hL2 using fun a => H.exists_limit hτ hℓ hY hr h1 a
  have hp : Tendsto (fun x : ℝ => x ^ t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_rpow_mul_log_pow H.rest 0
  have h01 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- the terms with the rows
  have h2 : Tendsto (fun x : ℝ => ∑ a, x ^ k a * Real.log x ^ j a * ∑ i, ℓ a x i * Y x i)
      (𝓝[>] 0) (𝓝 ζ) := by
    have e1 : Tendsto (fun x : ℝ => (∑ i, C * (w i * (M + ρ / (κ + τ)))) * x ^ t) (𝓝[>] 0)
        (𝓝 0) := by
      simpa using hp.const_mul (∑ i, C * (w i * (M + ρ / (κ + τ))))
    have e2 : Tendsto (fun x : ℝ => ∑ i, f x i * Y x i -
        ∑ a, x ^ k a * Real.log x ^ j a * ∑ i, ℓ a x i * Y x i) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ e1
      filter_upwards [h01] with x hx
      have e3 : ∑ i, f x i * Y x i - ∑ a, x ^ k a * Real.log x ^ j a * ∑ i, ℓ a x i * Y x i =
          ∑ i, (f x i - ∑ a, x ^ k a * Real.log x ^ j a * ℓ a x i) * Y x i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e3, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul (H.expand x hx i) (H.bound hτ hY hr h1 hx i) (abs_nonneg _)
        ((abs_nonneg _).trans (H.expand x hx i))).trans_eq ?_
      have e4 : x ^ (κ + p i + t) * x ^ (-κ - p i) = x ^ t := by
        rw [← Real.rpow_add hx.1]
        ring_nf
      rw [← e4]
      ring
    simpa using hf.sub e2
  -- the terms with the limits of the rows
  have h3 : Tendsto (fun x : ℝ => ∑ a, L a * (x ^ k a * Real.log x ^ j a)) (𝓝[>] 0) (𝓝 ζ) := by
    have e1 : Tendsto (fun x : ℝ => ∑ a, x ^ k a * Real.log x ^ j a *
        (∑ i, ℓ a x i * Y x i - L a)) (𝓝[>] 0) (𝓝 (∑ _a : ι, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      have e2 := ((tendsto_rpow_mul_log_pow (H.above a) (j a)).norm).const_mul
        (((∑ i, δ a i * w i) * (M + ρ / (κ + τ)) + (∑ i, lam a i * w i) * ρ) / |s a|)
      rw [norm_zero, mul_zero] at e2
      refine squeeze_zero_norm' ?_ e2
      filter_upwards [h01] with x hx
      have e3 : x ^ ((k a : ℝ) + s a) = x ^ k a * x ^ s a := by
        rw [Real.rpow_add hx.1, Real.rpow_intCast]
      have e4 : (0 : ℝ) ≤ x ^ s a := Real.rpow_nonneg hx.1.le (s a)
      rw [e3, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg e4,
        Real.norm_eq_abs (_ - L a)]
      refine (mul_le_mul_of_nonneg_left (hL2 a x hx) (by positivity)).trans_eq ?_
      ring
    have e2 := h2.sub e1
    rw [Finset.sum_const_zero, sub_zero] at e2
    refine e2.congr fun x => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h4 := hL2 a 1 (by simp)
  have h5 : 0 < s a := by
    have h6 := H.above a
    have h7 : (k a : ℝ) ≤ 0 := by exact_mod_cast ha
    linarith
  rw [coeff_of_tendsto H.terms h3 a ha, Real.one_rpow, mul_one, abs_of_pos h5] at h4
  exact h4

/-! ### The row of a power that is not an integer -/

/-- A function that is meromorphic at `0`, divided by a power of `x` that is not an integer, has no
limit from the right except `0`. -/
theorem limit_eq_zero_of_meromorphicAt {g : ℝ → ℝ} (hg : MeromorphicAt g 0) {α L : ℝ}
    (hα : ∀ n : ℤ, α ≠ n) (h : Tendsto (fun x => x ^ (-α) * g x) (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  have hs : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  by_cases h0 : meromorphicOrderAt g 0 = ⊤
  · refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [(meromorphicOrderAt_eq_top_iff.1 h0).filter_mono hs] with x hx
    rw [hx, mul_zero]
  obtain ⟨u, hu, hu0, hgu⟩ := (meromorphicOrderAt_ne_top_iff hg).1 h0
  set n : ℤ := (meromorphicOrderAt g 0).untop₀
  have h1 : Tendsto (fun x => x ^ ((n : ℝ) - α) * u x) (𝓝[>] 0) (𝓝 L) := by
    refine h.congr' ?_
    filter_upwards [hgu.filter_mono hs, self_mem_nhdsWithin] with x hx hx0
    have hx0 : 0 < x := hx0
    rw [hx, sub_zero, smul_eq_mul, ← mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add hx0]
    ring_nf
  have h2 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x : ℝ => x ^ ((n : ℝ) - α)) (𝓝[>] 0) (𝓝 (L / u 0)) := by
    refine (h1.div h2 hu0).congr' ?_
    filter_upwards [h2.eventually_ne hu0] with x hx
    simp [hx]
  rcases lt_or_gt_of_ne (hα n) with h4 | h4
  · have h5 := tendsto_rpow_mul_log_pow (sub_pos.2 h4) 0
    simp only [pow_zero, mul_one] at h5
    exact (div_eq_zero_iff.1 (tendsto_nhds_unique h3 h5)).resolve_right hu0
  · -- the power is unbounded
    exfalso
    have h5 := tendsto_rpow_mul_log_pow (sub_pos.2 h4) 0
    simp only [pow_zero, mul_one] at h5
    have h6 := h3.mul h5
    rw [mul_zero] at h6
    refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h6)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← Real.rpow_add hx]
    simp

/-- **The row of a power that is not an integer** vanishes on a solution that is meromorphic at
the singular point, up to an error. The row is `x ^ (-α) * q x`, with `q` meromorphic at `0`. -/
theorem row_of_meromorphicAt {n : ℕ} {B : ℝ → Fin n → Fin n → ℝ} {q ℓ' : ℝ → Fin n → ℝ}
    {w : Fin n → ℝ} {p : Fin n → ℕ} {κ s M ρ τ α : ℝ} {δ lam : Fin n → ℝ}
    {Y r Ya : ℝ → Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hκ : 0 ≤ κ) (hs : 0 < s) (hα : ∀ m : ℤ, α ≠ m)
    (growth : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
      p i * w i + ∑ l, x * |B x i l| * x ^ ((p i : ℤ) - p l) * w l ≤ κ * w i)
    (deriv : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => x ^ (-α) * q x i) (ℓ' x i) x)
    (residual : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
      |ℓ' x i + ∑ l, x ^ (-α) * q x l * B x l i| ≤ δ i * x ^ (κ + p i + s - 1))
    (hτ : 0 < κ + τ)
    (hℓ : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |x ^ (-α) * q x i| ≤ lam i * x ^ (p i + s - τ))
    (hY : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => Y x i) (∑ l, B x i l * Y x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ w i * (ρ * x ^ (τ - p i - 1)))
    (h1 : ∀ i, |Y 1 i| ≤ w i * M)
    (hq : ∀ i, MeromorphicAt (fun x => q x i) 0) (ha : ∀ i, MeromorphicAt (fun x => Ya x i) 0)
    (hYa : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, Y x i = Ya x i) :
    |∑ i, q 1 i * Y 1 i| ≤
      ((∑ i, δ i * w i) * (M + ρ / (κ + τ)) + (∑ i, lam i * w i) * ρ) / s := by
  have H : EndTerms B (fun x i => x ^ (-α) * q x i) (fun (_ : Unit) x i => x ^ (-α) * q x i)
      (fun _ => ℓ') (fun _ => 0) (fun _ => 0) w p κ (fun _ => s) 1 (fun _ => δ) 0 :=
    ⟨hw, hκ, fun _ => hs.ne', one_pos, growth, fun _ => deriv, fun _ => residual,
      fun x _ i => by simp, fun _ _ _ => rfl, fun _ => by simpa using hs⟩
  obtain ⟨L, hL⟩ := H.exists_limit (lam := fun _ => lam) hτ (fun _ => hℓ) hY hr h1 ()
  rw [abs_of_pos hs] at hL
  have h2 : Tendsto (fun x => ∑ i, x ^ (-α) * q x i * Y x i) (𝓝[>] 0) (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := ((tendsto_rpow_mul_log_pow hs 0).const_mul ((∑ i, δ i * w i) *
      (M + ρ / (κ + τ)) + (∑ i, lam i * w i) * ρ)).div_const s
    simp only [pow_zero, mul_one, mul_zero, zero_div] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx using hL x hx
  have h4 : L = 0 := by
    refine limit_eq_zero_of_meromorphicAt (g := fun x => ∑ i, q x i * Ya x i)
      (MeromorphicAt.fun_sum fun i _ => (hq i).mul (ha i)) hα (h2.congr' ?_)
    filter_upwards [hYa] with x hx
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i, mul_assoc]
  have h5 := hL 1 (by simp)
  simpa [h4] using h5

end

end QED.Quadrature
end
