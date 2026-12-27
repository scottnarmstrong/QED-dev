/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Results.GroupLimitB
public import QED.FourLoop.SetTwoB.TwinCostWidth
public import QED.FourLoop.SetTwoB.TwinSpaceProved
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Group II(b): the coefficient as an integral over two photon squares

The spectral density `rho` is symmetric, so one eighth of its integral over the quadrant is one
quarter of the integral over `0 < s < t`. This is the integral `half`. With the photon factor
`dressed τ` it differs from the coefficient of the group by an explicit bound (`group_cut`); with
the photon factor `dressing` it is the coefficient (`group_exact`), under the hypothesis that the
integral converges absolutely. That hypothesis is proved in
`QED.FourLoop.SetTwoB.TwinSpaceDecay` (`Decay.spectral_integrable`), and `Decay.coefficient_exact`
there is the formula without it. `decimals`, `decimals_dyadic`, `group_decimals` and
`decimals_full` turn an enclosure of the integral into an enclosure of the coefficient;
`Decay.group_decimals_exact` does this without cutoff and without hypotheses on the derivation.

No decimal value is proved here.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QFT.Corner (J)
namespace QED.ChainPilot.Twin.Space
noncomputable section
open Line (width width_nn)
variable {s t τ : ℝ} {R : ℝ → ℝ}

/-! ### Symmetry of the spectral density -/

theorem tilted_comm (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : tilted t s = tilted s t := by
  have h₁ := averages.left t s ht hs h.symm
  have h₂ := averages.right s t hs ht h
  rw [averages.swap (-1) 0 1 s t hs ht, h₂, max_comm t s] at h₁
  have h₃ : (t - s) / max s t = -((s - t) / max s t) := by ring
  rw [h₃] at h₁
  linarith

theorem local_comm (s t : ℝ) : local₂ t s = local₂ s t := by
  unfold local₂
  ring

theorem open_comm (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : openDensity t s = openDensity s t := by
  have a₁ := averages.swap 0 0 1 s t hs ht
  have a₂ := averages.swap 0 0 2 s t hs ht
  have a₃ := averages.swap 1 0 1 s t hs ht
  have a₄ := averages.swap 0 1 1 s t hs ht
  have a₅ := averages.swap 1 1 1 s t hs ht
  simp only [openDensity, readings, totalCoefs, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil, a₁, a₂, a₃, a₄, a₅, tilted_comm hs ht h, max_comm t s,
    Ratio.eval, List.map_cons, List.map_nil, Fin.isValue, Matrix.cons_val]
  push_cast
  ring

/-- **The spectral density is symmetric** in the two photon squares. -/
theorem rho_comm (hs : 0 < s) (ht : 0 < t) : rho t s = rho s t := by
  rcases eq_or_ne s t with rfl | h
  · rfl
  rw [rho, rho, open_comm hs ht h, local_comm, mul_comm t s]

/-! ### Reduction to `s < t` -/

/-- One quarter of the integral over `0 < s < t` of the density with the photon factor `R`. -/
def half (R : ℝ → ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), R s * ∫ t in Ioi s, R t * rho s t) / 4

/-- An absolutely convergent integral over the quadrant of a symmetric function. -/
theorem triangle {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f quadrant)
    (hs : ∀ z ∈ quadrant, f z.swap = f z) :
    IntegrableOn (fun s => ∫ t in Ioi s, f (s, t)) (Ioi 0) ∧
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun t => f (s, t)) (Ioi s)) ∧
      ∫ z in quadrant, f z = 2 * ∫ s in Ioi (0 : ℝ), ∫ t in Ioi s, f (s, t) := by
  let U : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hq : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have hi : IntegrableOn (U.indicator f) quadrant := Integrable.indicator hf hU
  have hw := quadrant_swap_int hi
  have hd : ∀ᵐ z : ℝ × ℝ ∂volume.restrict quadrant, z.1 ≠ z.2 := by
    refine ae_restrict_of_ae ?_
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
      measurable_snd).compl).mpr (.of_forall fun s => ?_)
    filter_upwards [Measure.ae_ne volume s] with t ht using fun h => ht h.symm
  have he : ∫ z in quadrant, f z = 2 * ∫ z in quadrant, U.indicator f z := by
    have h₁ : ∫ z in quadrant, f z =
        ∫ z in quadrant, (U.indicator f z + U.indicator f z.swap) := by
      refine integral_congr_ae ?_
      filter_upwards [hd, ae_restrict_mem hq] with z hz hm
      rcases lt_or_gt_of_ne hz with h | h
      · rw [indicator_of_mem (show z ∈ U from h),
          indicator_of_notMem (show z.swap ∉ U from h.not_gt), add_zero]
      · rw [indicator_of_notMem (show z ∉ U from h.not_gt),
          indicator_of_mem (show z.swap ∈ U from h), zero_add, hs z hm]
    rw [h₁, integral_add hi hw, ← quadrant_swap]
    ring
  have hg {s : ℝ} (h : s ∈ Ioi (0 : ℝ)) : Ioi (0 : ℝ) ∩ Ioi s = Ioi s :=
    inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt h))
  have hj (s : ℝ) : (fun t => U.indicator f (s, t)) = (Ioi s).indicator fun t => f (s, t) := rfl
  have hv {s : ℝ} (h : s ∈ Ioi (0 : ℝ)) :
      ∫ t in Ioi (0 : ℝ), U.indicator f (s, t) = ∫ t in Ioi s, f (s, t) := by
    rw [hj, setIntegral_indicator measurableSet_Ioi, hg h]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  refine ⟨hi.integral_prod_left.congr ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h using hv h
  · filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with s h h₀
    rw [hj, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, hg h₀] at h
    exact h
  · rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]
    exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi fun s h => hv h)

/-- One eighth of the integral over the quadrant is the integral `half`, which converges
absolutely in both variables. -/
theorem half_eq (hi : IntegrableOn (fun z : ℝ × ℝ => rho z.1 z.2 * (R z.1 * R z.2)) quadrant) :
    IntegrableOn (fun s => R s * ∫ t in Ioi s, R t * rho s t) (Ioi 0) ∧
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        IntegrableOn (fun t => R s * (R t * rho s t)) (Ioi s)) ∧
      (∫ z in quadrant, rho z.1 z.2 * (R z.1 * R z.2)) / 8 = half R := by
  obtain ⟨h₁, h₂, h₃⟩ := triangle hi fun z hz => by
    rw [Prod.fst_swap, Prod.snd_swap, rho_comm hz.1 hz.2, mul_comm (R z.2)]
  have he (s t : ℝ) : rho s t * (R s * R t) = R s * (R t * rho s t) := by ring
  simp only [he, integral_const_mul] at h₁ h₂ h₃
  simp only [he] at *
  exact ⟨h₁, h₂, by rw [h₃, half]; ring⟩

/-! ### The coefficient of the group -/

/-- The bound for the effect of the cutoff `τ`, as an explicit function. -/
def slack (τ L : ℝ) : ℝ := 8 * 3782004778 / 9 * τ ^ 2 * (1 + L + L ^ 2)

/-- The value and the cut integral over the quadrant and over `s < t`. -/
theorem result_cut (h : Steps) (hτ : τ ∈ J) :
    (∫ z in quadrant, rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) / 8 = half (dressed τ) ∧
      |Twin.result - half (dressed τ)| ≤ slack τ (log (1 / τ)) := by
  obtain ⟨hi, hb⟩ := spectral_cut h hτ
  have he := (half_eq hi).2.2
  rw [he] at hb
  refine ⟨he, hb.trans ?_⟩
  have hl : 0 ≤ log (1 / τ) := log_nonneg ((one_le_div hτ.1).mpr hτ.2.le)
  have hw := Price.bound
  unfold slack
  gcongr

/-- The value without cutoff, under absolute integrability. -/
theorem result_exact (h : Steps) (hi : IntegrableOn
    (fun z : ℝ × ℝ => rho z.1 z.2 * (dressing z.1 * dressing z.2)) quadrant) :
    Twin.result = half dressing :=
  (spectral h hi).trans (half_eq hi).2.2

/-- The statement that `A` is the coefficient of `(α/π)⁴` of group II(b). -/
def Coefficient (A : ℝ) : Prop :=
  FourLoop.IsOrderNineShareLimitAt 1
    (fun C g => FourLoop.IsSetIIb C g ∨ FourLoop.IsLevelOneVPInsertion C g)
    (fun P D s => ThreeLoop.IsVPShareOnShell P (FourLoop.electronFlavors P) D s) A

/-- **Group II(b) with a cutoff.** The group has the coefficient `Twin.result` and no other, and
for every `0 < τ < 1` it differs from one eighth of the cut spectral integral by at most
`slack τ (log (1/τ))`. -/
theorem group_cut : Coefficient Twin.result ∧ ∀ A, Coefficient A → A = Twin.result ∧
      ∀ τ, 0 < τ → τ < 1 →
        IntegrableOn (fun z => rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) quadrant ∧
        |A - (∫ z in quadrant, rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) / 8| ≤
          slack τ (log (1 / τ)) ∧
        |A - half (dressed τ)| ≤ slack τ (log (1 / τ)) := by
  refine ⟨FourLoop.isOrderNineShareLimit_IIb, fun A hA => ?_⟩
  obtain rfl := FourLoop.coefficient_IIb_iff.mp hA
  refine ⟨rfl, fun τ h₀ h₁ => ?_⟩
  have h := steps
  obtain ⟨e, hb⟩ := result_cut h ⟨h₀, h₁⟩
  exact ⟨(spectral_cut h ⟨h₀, h₁⟩).1, e.symm ▸ hb, hb⟩

/-- **Group II(b) without a cutoff.** If the spectral integral with the complete photon factors
converges absolutely, one eighth of it is the coefficient of the group. The integral does converge:
`Decay.coefficient_exact`. -/
theorem group_exact (hi : IntegrableOn
      (fun z : ℝ × ℝ => rho z.1 z.2 * (dressing z.1 * dressing z.2)) quadrant) :
    Coefficient ((∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8) ∧
      (∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8 = half dressing := by
  refine ⟨?_, (half_eq hi).2.2⟩
  rw [← spectral (steps) hi]
  exact FourLoop.isOrderNineShareLimit_IIb

/-! ### From an enclosure of the integral to an enclosure of the coefficient -/

/-- An enclosure of the cut integral and a bound for the logarithm of the cutoff. -/
theorem decimals (h : Steps) {c q ε δ L : ℝ} (h₀ : 0 < τ) (h₁ : τ < 1) (hL : log (1 / τ) ≤ L)
    (hc : |half (dressed τ) - c| ≤ ε) (hb : ε + |c - q| + slack τ L < δ) :
    |Twin.result - q| < δ := by
  have h₂ := (result_cut h ⟨h₀, h₁⟩).2
  have hl : 0 ≤ log (1 / τ) := log_nonneg ((one_le_div h₀).mpr h₁.le)
  have h₃ : slack τ (log (1 / τ)) ≤ slack τ L := by
    unfold slack
    gcongr
  have h₄ := abs_sub_le Twin.result (half (dressed τ)) q
  have h₅ := abs_sub_le (half (dressed τ)) c q
  linarith

/-- The cutoff `τ = 2⁻ⁿ`: the remaining condition is an inequality between rational numbers. -/
theorem decimals_dyadic (h : Steps) {n : ℕ} (hn : 0 < n) {c q ε δ : ℚ}
    (hc : |half (dressed ((1 / 2) ^ n)) - c| ≤ ε)
    (hb : ε + |c - q| + 8 * 3782004778 / 9 * ((1 / 2) ^ n) ^ 2 *
      (1 + 7 / 10 * n + (7 / 10 * n) ^ 2) < δ) : |Twin.result - q| < δ := by
  refine decimals h (L := 7 / 10 * n) (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne') ?_ hc ?_
  · rw [one_div, ← inv_pow, one_div, inv_inv, log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9]) n.cast_nonneg
  · unfold slack
    have hb' := (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast [Rat.cast_abs] at hb'
    exact hb'

/-- **Decimals of the coefficient of group II(b)** from an enclosure of the integral over `s < t`
with the cutoff `τ = 2⁻ⁿ`. -/
theorem group_decimals {n : ℕ} (hn : 0 < n) {c q ε δ : ℚ}
    (hi : |half (dressed ((1 / 2) ^ n)) - c| ≤ ε)
    (hb : ε + |c - q| + 8 * 3782004778 / 9 * ((1 / 2) ^ n) ^ 2 *
      (1 + 7 / 10 * n + (7 / 10 * n) ^ 2) < δ) {A : ℝ} (hA : Coefficient A) : |A - q| < δ := by
  rw [FourLoop.coefficient_IIb_iff.mp hA]
  exact decimals_dyadic (steps) hn hi hb

/-- An enclosure of the integral without cutoff. -/
theorem decimals_full (h : Steps) (hi : IntegrableOn
    (fun z : ℝ × ℝ => rho z.1 z.2 * (dressing z.1 * dressing z.2)) quadrant) {c q ε δ : ℝ}
    (hc : |half dressing - c| ≤ ε) (hb : ε + |c - q| < δ) : |Twin.result - q| < δ := by
  rw [result_exact h hi]
  have := abs_sub_le (half dressing) c q
  linarith
end
end QED.ChainPilot.Twin.Space
end
