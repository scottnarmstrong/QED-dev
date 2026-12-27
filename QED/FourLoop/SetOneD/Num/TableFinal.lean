/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableValue
import QED.FourLoop.SetOneD.Num.TableNone
import QED.FourLoop.SetOneD.Num.TableShift
import QED.FourLoop.SetOneD.CopyIntegral
import QED.FourLoop.SetOneD.GroupTheoremFinal

/-!
# The limit `d → 4` of the renormalized function

* `renormalizedAt_four`: at `d = 4` the function `renormalizedAt oneTableD` is the renormalized
  function.
* `tablesLimit`: for `d → 4` it converges to the renormalized function, locally uniformly for
  `s > 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Interval QED.FourLoop.QuenchedLoop.Copies
open QED.FourLoop.Nested (quadrant)
open QED.FourLoop.QuenchedLoop.Electron (massRatio)

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

theorem loopGamma_four : loopGamma 4 = 1 := by
  rw [loopGamma, show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one]

theorem shiftRat_four : shiftRat 4 = 3 / 8 := by
  norm_num [shiftRat]

theorem loopGamma_tendsto : Tendsto loopGamma (𝓝 4) (𝓝 1) := by
  have h1 : ContinuousAt Real.Gamma (3 - 4 / 2) := by
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h
    linarith
  have h2 : ContinuousAt loopGamma 4 :=
    ContinuousAt.comp (f := fun d : ℝ => 3 - d / 2) h1 (by fun_prop)
  exact loopGamma_four ▸ h2.tendsto

theorem shiftRat_tendsto : Tendsto shiftRat (𝓝 4) (𝓝 (3 / 8)) := by
  have h : ContinuousAt shiftRat 4 := by
    unfold shiftRat
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  exact shiftRat_four ▸ h.tendsto

/-- **The renormalized function at `d = 4`.** -/
theorem renormalizedAt_four {s : ℝ} (hs : 0 < s) :
    renormalizedAt oneTableD 4 s = renormalized s := by
  obtain ⟨_, _, h⟩ := remainders_exist
  obtain ⟨h1, h2⟩ := insertionsAtFour s hs
  have e2 : photonTwo id 4 s = ∫ t in quadrant, restTwo massRatio t s := by
    rw [← twoSum_four hs, photonTwo, loopGamma_four, one_pow, div_one]
    rfl
  have e1 : photonOne oneTableD id 4 s = ∫ a in Ioi (0 : ℝ), restOne a s := by
    rw [← oneSum_four hs, photonOne, loopGamma_four, one_pow, div_one]
    rfl
  have e0 : ∫ a in Ioi (0 : ℝ), restShift a = 3 / 8 := shiftValue
  rw [renormalizedAt, renormalized, (copy_value h one_pos hs).2, e1, e2, h1, h2, shiftRat_four,
    Real.log_one, e0, shiftTwoInt]
  ring

theorem insertTwo_tendsto {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun p : ℝ × ℝ => insertTwo p.1 p.2) (4, s) := by
  have hX {x : ℝ} (hx : x ∈ Ι (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
    rw [uIoc_of_le zero_le_one] at hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 (4, s), 3 < p.1 ∧ p.1 < 5 ∧ 0 < p.2 :=
    (continuous_fst.continuousAt.tendsto.eventually_const_lt (by norm_num : (3 : ℝ) < 4)).and
      ((continuous_fst.continuousAt.tendsto.eventually_lt_const (by norm_num : (4 : ℝ) < 5)).and
        (continuous_snd.continuousAt.tendsto.eventually_const_lt hs))
  refine ContinuousAt.mul (by fun_prop) ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 4) ?_ ?_
    (by simp) ?_
  · filter_upwards [hU] with p hp
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [hU] with p hp
    refine ae_of_all _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := hX hx
    obtain ⟨p1, p2, p3⟩ := hp
    have h3 : 1 ≤ 1 + x * (1 - x) * p.2 := by nlinarith [mul_nonneg h1 p3.le]
    have k (e : ℝ) (he : e ≤ 0) : 0 ≤ (1 + x * (1 - x) * p.2) ^ e ∧
        (1 + x * (1 - x) * p.2) ^ e ≤ 1 :=
      ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h3 he⟩
    obtain ⟨a1, a2⟩ := k (p.1 / 2 - 4) (by linarith)
    obtain ⟨b1, b2⟩ := k (p.1 / 2 - 3) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    refine (mul_le_mul h2 (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
    all_goals nlinarith
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨h1, -⟩ := hX hx
    have h3 : (1 + x * (1 - x) * s) ≠ 0 := by positivity
    have r (c : ℝ) : ContinuousAt (fun p : ℝ × ℝ => (1 + x * (1 - x) * p.2) ^ (p.1 / 2 - c))
        (4, s) := ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl h3)
    have r4 := r 4
    have r3 := r 3
    fun_prop

private theorem insert_limit {I : ℝ → ℝ → ℝ} {A : Set ℝ} (hA : IsCompact A) (hA0 : A ⊆ Ioi 0)
    (h : ∀ s, 0 < s → ContinuousAt (fun p : ℝ × ℝ => I p.1 p.2) (4, s)) :
    TendstoUniformlyOn I (I 4) (𝓝 4) A ∧ ∃ B, ∀ s ∈ A, |I 4 s| ≤ B := by
  have hc : ContinuousOn (I 4) A := fun s hs =>
    (ContinuousAt.comp (f := fun s : ℝ => ((4 : ℝ), s)) (h s (hA0 hs))
      (by fun_prop)).continuousWithinAt
  refine ⟨?_, hA.exists_bound_of_continuousOn hc⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro s hs
  have h0 := h s (hA0 hs)
  have h1 : Tendsto (fun p : ℝ × ℝ => ((4 : ℝ), p.2)) (𝓝 4 ×ˢ 𝓝[A] s) (𝓝 (4, s)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (fun p : ℝ × ℝ => (p.1, p.2)) (𝓝 4 ×ˢ 𝓝[A] s) (𝓝 (4, s)) :=
    tendsto_fst.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  exact ((h0.tendsto.comp h1).prodMk_nhds (h0.tendsto.comp h2)).mono_right (nhds_le_uniformity _)

/-- **The limit `d → 4` of the tables.** -/
theorem tablesLimit : TablesLimit oneTableD := by
  rw [TablesLimit, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
  intro A hA0 hA
  obtain ⟨b, hb⟩ := hA.bddAbove
  have hAb : A ⊆ Ioc 0 b := fun s hs => ⟨hA0 hs, hb hs⟩
  obtain ⟨B2, hB2⟩ := twoSum_bound b
  obtain ⟨B1, hB1⟩ := oneSum_bound b
  obtain ⟨i1, C1, hC1⟩ := insert_limit hA hA0 fun s hs => insertOne_tendsto hs
  obtain ⟨i2, C2, hC2⟩ := insert_limit hA hA0 fun s hs => insertTwo_tendsto hs
  have g (n : ℕ) : Tendsto (fun d => (loopGamma d ^ n)⁻¹) (𝓝 4) (𝓝 1) := by
    simpa using (loopGamma_tendsto.pow n).inv₀ (by simp)
  have t2 := factor_limit ((twoSum_limit b).mono hAb) (g 3) fun s hs => hB2 s (hAb hs)
  have t1 := factor_limit ((oneSum_limit b).mono hAb) (shiftRat_tendsto.mul (g 2))
    fun s hs => hB1 s (hAb hs)
  have t3 := factor_limit i2 (shiftRat_tendsto.pow 2) hC2
  have t4 := const_mul_limit i1 shiftTwoInt
  have h := ((t2.sub t1).add t3).add t4
  refine (TendstoUniformlyOn.congr (fun u hu => (h u hu).filter_mono nhdsWithin_le_nhds)
    (.of_forall fun d s _ => ?_)).congr_right fun s hs => ?_
  · simp only [renormalizedAt, photonTwo, photonOne, twoSum, oneSum, Pi.add_apply, Pi.sub_apply,
      id]
    ring
  · rw [← renormalizedAt_four (hA0 hs)]
    simp only [renormalizedAt, photonTwo, photonOne, twoSum, oneSum, Pi.add_apply, Pi.sub_apply,
      id, shiftRat_four, loopGamma_four]
    ring

end

end QED.FourLoop.QuenchedLoop.Num
end
