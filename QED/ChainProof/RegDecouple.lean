/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QED.ChainProof.RegLink

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Pauli–Villars decoupling

The two regulator terms vanish uniformly over distinct sufficiently large loop masses.
This supplies the regulator-removal link in `QED/ChainProof/RegLink.lean` from
the per-flavour photon limits, the value at the electron mass, and heavy-flavour decay.
-/

@[expose] public section

open Filter Topology
open QED.ChainProof.RegLink (RegLimitPV)

namespace QED.ChainProof.RegDecouple

/-- The first Pauli–Villars coefficient forced by `1 + c₁ + c₂ = 0`, `m² + c₁M₁² + c₂M₂² = 0`. -/
noncomputable def pvC₁ (m M₁ M₂ : ℝ) : ℝ := (M₂ ^ 2 - m ^ 2) / (M₁ ^ 2 - M₂ ^ 2)

/-- The second Pauli–Villars coefficient. -/
noncomputable def pvC₂ (m M₁ M₂ : ℝ) : ℝ := (m ^ 2 - M₁ ^ 2) / (M₁ ^ 2 - M₂ ^ 2)

theorem pvC_conditions (m M₁ M₂ : ℝ) (h : M₁ ^ 2 ≠ M₂ ^ 2) :
    1 + pvC₁ m M₁ M₂ + pvC₂ m M₁ M₂ = 0 ∧
      m ^ 2 + pvC₁ m M₁ M₂ * M₁ ^ 2 + pvC₂ m M₁ M₂ * M₂ ^ 2 = 0 := by
  have h' : M₁ ^ 2 - M₂ ^ 2 ≠ 0 := sub_ne_zero.mpr h
  unfold pvC₁ pvC₂
  constructor <;> field_simp <;> ring

theorem eq_pvC_of_pv {m M₁ M₂ c₁ c₂ : ℝ} (h : M₁ ^ 2 ≠ M₂ ^ 2) (hPV₁ : 1 + c₁ + c₂ = 0)
    (hPV₂ : m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) :
    c₁ = pvC₁ m M₁ M₂ ∧ c₂ = pvC₂ m M₁ M₂ := by
  have h' : M₁ ^ 2 - M₂ ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have hc₂ : c₂ = -1 - c₁ := by linarith
  subst hc₂
  have hc₁ : c₁ = pvC₁ m M₁ M₂ := by
    unfold pvC₁
    field_simp
    linear_combination hPV₂
  refine ⟨hc₁, ?_⟩
  rw [hc₁]
  unfold pvC₁ pvC₂
  field_simp
  ring

private theorem pvC₁_swap (m M₁ M₂ : ℝ) : pvC₁ m M₂ M₁ = pvC₂ m M₁ M₂ := by
  unfold pvC₁ pvC₂
  calc
    _ = -(M₁ ^ 2 - m ^ 2) / -(M₂ ^ 2 - M₁ ^ 2) := (neg_div_neg_eq _ _).symm
    _ = _ := by rw [neg_sub, neg_sub]

private theorem pv_combination_bound {m M₁ M₂ C : ℝ} {B : ℝ → ℝ}
    (hm : |m| < M₁) (h12 : M₁ < M₂) (hC : 0 ≤ C)
    (hB : |B M₂ - B M₁| ≤ C * Real.log (M₂ / M₁)) :
    |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| ≤ |B M₁| + C / 2 := by
  have h₁ : 0 < M₁ := (abs_nonneg m).trans_lt hm
  have h₂ : 0 < M₂ := h₁.trans h12
  have hsq : 0 < M₂ ^ 2 - M₁ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ h12 h₁.le (by decide : 2 ≠ 0))
  let k := (M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2)
  have hk : 0 ≤ k := by
    apply div_nonneg _ hsq.le
    rw [← sq_abs m]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg m) hm.le 2)
  have hlog : Real.log (M₂ / M₁) ≤ (M₂ - M₁) / M₁ := by
    rw [sub_div, div_self h₁.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  -- The logarithm cancels the small mass gap in the denominator.
  have hhalf : k * Real.log (M₂ / M₁) ≤ 1 / 2 := by
    calc
      k * Real.log (M₂ / M₁) ≤ k * ((M₂ - M₁) / M₁) :=
        mul_le_mul_of_nonneg_left hlog hk
      _ = (M₁ ^ 2 - m ^ 2) / (M₁ * (M₂ + M₁)) := by
        dsimp [k]
        rw [show M₂ ^ 2 - M₁ ^ 2 = (M₂ - M₁) * (M₂ + M₁) by ring]
        field_simp [h₁.ne', (sub_pos.mpr h12).ne', (add_pos h₂ h₁).ne']
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ (mul_pos h₁ (add_pos h₂ h₁))).2
        nlinarith [sq_nonneg m, mul_nonneg h₁.le (sub_nonneg.mpr h12.le)]
  have hrearrange :
      pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂ = k * (B M₂ - B M₁) - B M₁ := by
    unfold pvC₁ pvC₂ k
    rw [← neg_sub (M₂ ^ 2) (M₁ ^ 2)]
    simp only [div_neg]
    field_simp [hsq.ne']
    ring
  calc
    _ = |k * (B M₂ - B M₁) + -B M₁| := by rw [hrearrange, sub_eq_add_neg]
    _ ≤ k * |B M₂ - B M₁| + |B M₁| := by
      simpa only [abs_mul, abs_of_nonneg hk, abs_neg] using
        abs_add_le (k * (B M₂ - B M₁)) (-B M₁)
    _ ≤ k * (C * Real.log (M₂ / M₁)) + |B M₁| :=
      add_le_add_left (mul_le_mul_of_nonneg_left hB hk) _
    _ = |B M₁| + C * (k * Real.log (M₂ / M₁)) := by ring
    _ ≤ _ := by
      rw [show C / 2 = C * (1 / 2) by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hhalf hC) _

/- Both decay hypotheses give a log-Lipschitz bound with any positive constant on a tail. -/
private theorem pv_combination_small_of_tail {m : ℝ} {B : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0))
    (hL : ∀ ε > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → M₁ < M₂ →
      |B M₂ - B M₁| ≤ ε * Real.log (M₂ / M₁)) :
    ∀ η > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| < η := by
  intro η hη
  have hη₂ : 0 < η / 2 := half_pos hη
  obtain ⟨RB, hRB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hB (η / 2) hη₂)
  obtain ⟨RL, hRL⟩ := hL η hη
  let R := max (max RB RL) |m|
  have hordered (M₁ M₂ : ℝ) (hR₁ : R < M₁) (h12 : M₁ < M₂) :
      |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| < η := by
    have hm : |m| < M₁ := (le_max_right _ _).trans_lt hR₁
    have hRB₁ : RB ≤ M₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₁.le
    have hRL₁ : RL < M₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hR₁
    have hb : |B M₁| < η / 2 := by simpa [Real.dist_eq] using hRB M₁ hRB₁
    exact (pv_combination_bound hm h12 hη.le (hRL M₁ M₂ hRL₁ h12)).trans_lt (by linarith)
  refine ⟨R, fun M₁ M₂ hR₁ hR₂ hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hordered M₁ M₂ hR₁ h12
  · simpa only [pvC₁_swap m M₂ M₁, ← pvC₁_swap m M₁ M₂, add_comm] using
      hordered M₂ M₁ hR₂ h21

/-- Abstract decoupling of the Pauli–Villars loops from vanishing values and scaled derivatives. -/
theorem pv_combination_small {m : ℝ} {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hd : ∀ᶠ M in atTop, DifferentiableAt ℝ B M)
    (hB' : Tendsto (fun M => M * deriv B M) atTop (𝓝 0)) :
    ∀ η > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| < η := by
  apply pv_combination_small_of_tail hB
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hd.and (Metric.tendsto_nhds.1 hB' ε hε))
  refine ⟨max R 0, fun M₁ M₂ hR₁ h12 => ?_⟩
  have h₁ : 0 < M₁ := (le_max_right _ _).trans_lt hR₁
  have h₂ : 0 < M₂ := h₁.trans h12
  have hlog : Real.log M₁ ≤ Real.log M₂ := (Real.log_lt_log h₁ h12).le
  have htail {x : ℝ} (hx : Real.log M₁ ≤ x) :
      DifferentiableAt ℝ B (Real.exp x) ∧ dist (Real.exp x * deriv B (Real.exp x)) 0 < ε :=
    hR _ ((le_max_left _ _).trans (hR₁.le.trans (by
      rw [← Real.exp_log h₁]
      exact Real.exp_le_exp.mpr hx)))
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc (Real.log M₁) (Real.log M₂)) :
      HasDerivWithinAt (fun y => B (Real.exp y)) (Real.exp x * deriv B (Real.exp x))
        (Set.Icc (Real.log M₁) (Real.log M₂)) x := by
    simpa only [Function.comp_def, mul_comm] using
      (((htail hx.1).1.hasDerivAt).comp x (Real.hasDerivAt_exp x)).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Set.Ico (Real.log M₁) (Real.log M₂)) :
      ‖Real.exp x * deriv B (Real.exp x)‖ ≤ ε := by
    simpa only [dist_zero_right] using (htail hx.1).2.le
  simpa only [Real.norm_eq_abs, Real.exp_log h₁, Real.exp_log h₂, Real.log_div h₂.ne' h₁.ne'] using
    norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (Real.log M₂) ⟨hlog, le_rfl⟩

/-- Decoupling from a log-Lipschitz bound whose constant vanishes as the smaller mass grows. -/
theorem pv_combination_small_of_logLipschitz {m : ℝ} {B ω : ℝ → ℝ} {M₀ : ℝ}
    (hB : Tendsto B atTop (𝓝 0)) (hω : Tendsto ω atTop (𝓝 0))
    (hL : ∀ M₁ M₂ : ℝ, M₀ < M₁ → M₁ ≤ M₂ → |B M₂ - B M₁| ≤ ω M₁ * Real.log (M₂ / M₁)) :
    ∀ η > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| < η := by
  apply pv_combination_small_of_tail hB
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hω ε hε)
  refine ⟨max (max R M₀) 0, fun M₁ M₂ hR₁ h12 => ?_⟩
  have h₁ : 0 < M₁ := (le_max_right _ _).trans_lt hR₁
  have hM₀ : M₀ < M₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hR₁
  have hRM₁ : R ≤ M₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₁.le
  have hω₁ : |ω M₁| < ε := by simpa [Real.dist_eq] using hR M₁ hRM₁
  have hlog : 0 ≤ Real.log (M₂ / M₁) :=
    Real.log_nonneg ((le_div_iff₀ h₁).2 (by simpa using h12.le))
  exact (hL M₁ M₂ hM₀ h12.le).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hω₁.le) hlog)

/-- The Pauli–Villars weighted fixed-regulator value built from a per-flavour value
`Ã mγ Λ M` (loop mass `M`, photon regulators `mγ`, `Λ`). -/
noncomputable def pvValue (m : ℝ) (Ã : ℝ → ℝ → ℝ → ℝ) (mγ Λ M₁ M₂ : ℝ) : ℝ :=
  Ã mγ Λ m + pvC₁ m M₁ M₂ * Ã mγ Λ M₁ + pvC₂ m M₁ M₂ * Ã mγ Λ M₂

private theorem regLimitPV_pvValue_of_combination_small
    {m A : ℝ} {Ã : ℝ → ℝ → ℝ → ℝ} {Ainf : ℝ → ℝ}
    (hlim : ∀ M, m ≤ M →
      Tendsto (fun r : ℝ × ℝ => Ã r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop) (𝓝 (Ainf M)))
    (hm : Ainf m = A)
    (hsmall : ∀ η > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvC₁ m M₁ M₂ * Ainf M₁ + pvC₂ m M₁ M₂ * Ainf M₂| < η) :
    RegLimitPV A (pvValue m Ã) := by
  intro η hη
  have hη₂ := half_pos hη
  obtain ⟨R, hR⟩ := hsmall (η / 2) hη₂
  refine ⟨max R m, fun M₁ M₂ hRM₁ hRM₂ hne => ?_⟩
  have hM₁ : m ≤ M₁ := (le_max_right _ _).trans hRM₁.le
  have hM₂ : m ≤ M₂ := (le_max_right _ _).trans hRM₂.le
  let L := Ainf m + pvC₁ m M₁ M₂ * Ainf M₁ + pvC₂ m M₁ M₂ * Ainf M₂
  have hL : |L - A| < η / 2 := by
    have h := hR M₁ M₂ ((le_max_left _ _).trans_lt hRM₁) ((le_max_left _ _).trans_lt hRM₂) hne
    have he : L - A = pvC₁ m M₁ M₂ * Ainf M₁ + pvC₂ m M₁ M₂ * Ainf M₂ := by
      dsimp [L]
      rw [hm]
      ring
    rwa [he]
  have hlimPV :
      Tendsto (fun r : ℝ × ℝ => pvValue m Ã r.1 r.2 M₁ M₂) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) :=
    ((hlim m le_rfl).add ((hlim M₁ hM₁).const_mul _)).add ((hlim M₂ hM₂).const_mul _)
  obtain ⟨⟨δ, Λ₀⟩, ⟨hδ, _⟩, hrect⟩ := ((nhdsGT_basis (0 : ℝ)).prod atTop_basis_Ioi).eventually_iff.1
    (Metric.tendsto_nhds.1 hlimPV (η / 2) hη₂)
  refine ⟨δ, hδ, Λ₀, fun mγ Λ hmγ hmγδ hΛ => ?_⟩
  have hphoton : |pvValue m Ã mγ Λ M₁ M₂ - L| < η / 2 := by
    have hmem : (mγ, Λ) ∈ Set.Ioo 0 δ ×ˢ Set.Ioi Λ₀ := ⟨⟨hmγ, hmγδ⟩, hΛ⟩
    simpa only [Real.dist_eq] using hrect hmem
  calc
    _ ≤ |pvValue m Ã mγ Λ M₁ M₂ - L| + |L - A| := abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add hphoton hL
    _ = η := add_halves η

/-- The regulator limit from per-flavour photon limits and decay of the scaled derivative. -/
theorem regLimitPV_pvValue {m A : ℝ} {Ã : ℝ → ℝ → ℝ → ℝ} {Ainf : ℝ → ℝ}
    (hlim : ∀ M, m ≤ M →
      Tendsto (fun r : ℝ × ℝ => Ã r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop) (𝓝 (Ainf M)))
    (hm : Ainf m = A) (hB : Tendsto Ainf atTop (𝓝 0))
    (hd : ∀ᶠ M in atTop, DifferentiableAt ℝ Ainf M)
    (hB' : Tendsto (fun M => M * deriv Ainf M) atTop (𝓝 0)) :
    RegLimitPV A (pvValue m Ã) :=
  regLimitPV_pvValue_of_combination_small hlim hm (pv_combination_small hB hd hB')

/-- The regulator limit from per-flavour photon limits and a vanishing log-Lipschitz constant. -/
theorem regLimitPV_pvValue_of_logLipschitz {m A M₀ : ℝ} {Ã : ℝ → ℝ → ℝ → ℝ} {Ainf ω : ℝ → ℝ}
    (hlim : ∀ M, m ≤ M →
      Tendsto (fun r : ℝ × ℝ => Ã r.1 r.2 M) (𝓝[>] 0 ×ˢ atTop) (𝓝 (Ainf M)))
    (hm : Ainf m = A) (hB : Tendsto Ainf atTop (𝓝 0)) (hω : Tendsto ω atTop (𝓝 0))
    (hL : ∀ M₁ M₂ : ℝ, M₀ < M₁ → M₁ ≤ M₂ →
      |Ainf M₂ - Ainf M₁| ≤ ω M₁ * Real.log (M₂ / M₁)) :
    RegLimitPV A (pvValue m Ã) :=
  regLimitPV_pvValue_of_combination_small hlim hm (pv_combination_small_of_logLipschitz hB hω hL)

/-- Decoupling from inverse-mass decay of the value and inverse-square decay of its derivative. -/
theorem pv_combination_small_of_bound {m : ℝ} {B : ℝ → ℝ} {C M₀ : ℝ}
    (hd : ∀ M, M₀ < M → DifferentiableAt ℝ B M)
    (hb : ∀ M, M₀ < M → |B M| ≤ C / M) (hb' : ∀ M, M₀ < M → |deriv B M| ≤ C / M ^ 2) :
    ∀ η > 0, ∃ R : ℝ, ∀ M₁ M₂ : ℝ, R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| < η := by
  have hlim : Tendsto (fun M : ℝ => C / M) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun M : ℝ => M⁻¹) atTop (𝓝 0)).const_mul C
  apply pv_combination_small
  · apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop M₀] with M hM
    simpa only [Real.norm_eq_abs] using hb M hM
  · filter_upwards [eventually_gt_atTop M₀] with M hM
    exact hd M hM
  · apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (max M₀ 0)] with M hM
    have hpos : 0 < M := (le_max_right _ _).trans_lt hM
    have hM₀ : M₀ < M := (le_max_left _ _).trans_lt hM
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    calc
      M * |deriv B M| ≤ M * (C / M ^ 2) := mul_le_mul_of_nonneg_left (hb' M hM₀) hpos.le
      _ = C / M := by field_simp [hpos.ne']

/-- The two Pauli–Villars conditions identify the flavour-weighted value. -/
theorem flavourSum_eq_pvValue {m M₁ M₂ c₁ c₂ : ℝ} (hm : 0 < m) (hM₁ : m < M₁) (hM₂ : m < M₂)
    (hPV₁ : 1 + c₁ + c₂ = 0) (hPV₂ : m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0)
    (Ã : ℝ → ℝ → ℝ → ℝ) (mγ Λ : ℝ) :
    Ã mγ Λ m + c₁ * Ã mγ Λ M₁ + c₂ * Ã mγ Λ M₂ = pvValue m Ã mγ Λ M₁ M₂ := by
  have hne := RegLink.ne_of_pv hm hM₁ hPV₁ hPV₂
  have hsquares : M₁ ^ 2 ≠ M₂ ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_left₀ hlt (hm.trans hM₁).le (by decide : 2 ≠ 0)).ne
    · exact (pow_lt_pow_left₀ hlt (hm.trans hM₂).le (by decide : 2 ≠ 0)).ne'
  obtain ⟨rfl, rfl⟩ := eq_pvC_of_pv hsquares hPV₁ hPV₂
  rfl

end QED.ChainProof.RegDecouple

end
