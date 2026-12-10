/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryLogs
public import QED.ThreeLoopE.SetEMastersI1PoleReciprocal
import QED.Polylog.ExtraIntegrals

/-!
# Leading terms of photon moments at adjacent-fraction boundaries

The simple moments reduce to products of logarithmic leading terms and
finite values of the real dilogarithm. Reciprocity treats the side on
which the raw ratio diverges.
-/

public section

open Real Filter Set Topology
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI dilogI_eq_Li₂)

namespace QED.ThreeLoopE

/-- Limit value of the dilogarithm of one minus a nonnegative ratio. -/
@[expose] noncomputable def i1DilogRatioValue (u : ℝ) : ℝ :=
  if u = 0 then π^2/6 else dilogI (1-u)

/-- The complementary-ratio dilogarithm extends continuously to zero from above. -/
theorem tendsto_i1DilogRatioValue {v : ℝ → ℝ} {a : ℝ}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 a)) (ha : 0 ≤ a)
    (hpos : ∀ᶠ t in 𝓝[>] 0, 0 < v t) :
    Tendsto (fun t => dilogI (1-v t)) (𝓝[>] 0) (𝓝 (i1DilogRatioValue a)) := by
  by_cases h : a = 0
  · subst a
    have H : Tendsto (fun t => 1-v t) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using hv.const_sub 1
    have hp : ∀ᶠ t in 𝓝[>] 0, 0 < 1-v t := by
      filter_upwards [hv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
        with t ht
      exact sub_pos.mpr ht
    have hlt : ∀ᶠ t in 𝓝[>] 0, 1-v t < 1 :=
      hpos.mono fun _ h => sub_lt_self _ h
    have hH : Tendsto (fun t => 1-v t) (𝓝[>] 0) (𝓝[<] (1 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨H,hlt⟩
    have hLi := QED.Polylog.tendsto_Li₂_one_left.comp hH
    simp only [i1DilogRatioValue, eq_self, ite_true]
    refine hLi.congr' ?_
    filter_upwards [hp,hlt] with t he hf
    exact (dilogI_eq_Li₂ ⟨by linarith,hf⟩).symm
  · have H := (hasDerivAt_dilogI (show 1-a < 1 from
      sub_lt_self _ (lt_of_le_of_ne ha (Ne.symm h)))).continuousAt.tendsto.comp
      (hv.const_sub 1)
    change Tendsto (fun t => dilogI (1-v t)) (𝓝[>] 0) (𝓝 (dilogI (1-a))) at H
    simpa only [i1DilogRatioValue,h,ite_false] using H

/-- The nonzero-slope moment before using reciprocity. -/
theorem i1LastPoleMoment_direct_simple {B S R : ℝ} (hB : B ≠ 0) (hR : R ≠ 0) :
    i1LastPoleMoment B S (-R) 1 0 =
      -(log B * log R + log R^2/2 + dilogI (1-S/(B*R))) := by
  have E : -((S+B*(-R))/(B*R)) = 1-S/(B*R) := by
    field_simp [hB,hR]
    ring
  simp only [i1LastPoleMoment, hB, ite_false, zero_mul, one_mul, add_zero, zero_sub, neg_neg,
    i1ThirdReciprocalPrim, E]

/-- At zero slope only the product of the intercept and pole logarithms remains. -/
theorem i1LastPoleMoment_constant_simple (s R : ℝ) :
    i1LastPoleMoment 0 s (-R) 1 0 = -log s*log R := by
  simp [i1LastPoleMoment]

/-- Leading terms for the simple outside moment in the direct form. -/
theorem tendsto_i1BoundaryOutsideDirect {B S R M N : ℝ → ℝ} {a : ℝ}
    (hpos : ∀ᶠ t in 𝓝[>] 0, 0 < B t ∧ 0 < S t ∧ 0 < R t)
    (hBR : Tendsto (fun t => log (B t)*log (R t)-M t*N t) (𝓝[>] 0) (𝓝 0))
    (hRR : Tendsto (fun t => log (R t)^2-(N t)^2) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => S t/(B t*R t)) (𝓝[>] 0) (𝓝 a)) (ha : 0 ≤ a) :
    Tendsto (fun t => i1LastPoleMoment (B t) (S t) (-R t) 1 0 + M t*N t+(N t)^2/2)
      (𝓝[>] 0) (𝓝 (-i1DilogRatioValue a)) := by
  have hD := tendsto_i1DilogRatioValue hv ha <| hpos.mono fun _ h =>
    div_pos h.2.1 (mul_pos h.1 h.2.2)
  have H := ((hBR.add (hRR.div_const 2)).add hD).neg
  simp only [zero_div, zero_add] at H
  refine H.congr' ?_
  filter_upwards [hpos] with t ht
  rw [i1LastPoleMoment_direct_simple ht.1.ne' ht.2.2.ne']
  ring

/-- Leading terms for the simple outside moment after applying dilogarithm reciprocity. -/
theorem tendsto_i1BoundaryOutsideReciprocal {B S R M N K : ℝ → ℝ} {a : ℝ}
    (hpos : ∀ᶠ t in 𝓝[>] 0, 0 < B t ∧ 0 < S t ∧ 0 < R t)
    (hSR : Tendsto (fun t => log (S t)*log (R t)-M t*N t) (𝓝[>] 0) (𝓝 0))
    (hK : Tendsto (fun t => log (S t/B t)^2-(K t)^2) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => B t*R t/S t) (𝓝[>] 0) (𝓝 a)) (ha : 0 ≤ a) :
    Tendsto (fun t => i1LastPoleMoment (B t) (S t) (-R t) 1 0 + M t*N t-(K t)^2/2)
      (𝓝[>] 0) (𝓝 (i1DilogRatioValue a)) := by
  have hD := tendsto_i1DilogRatioValue hv ha <| hpos.mono fun _ h =>
    div_pos (mul_pos h.1 h.2.2) h.2.1
  have H := (hSR.neg.add (hK.div_const 2)).add hD
  simp only [neg_zero, zero_div, zero_add] at H
  refine H.congr' ?_
  filter_upwards [hpos] with t ht
  rw [i1LastPoleMoment_simple_reciprocal ht.1 ht.2.1 ht.2.2]
  ring

/-- The centered moment has one logarithmic square and a finite dilogarithm. -/
theorem tendsto_i1BoundaryCentered {B S R K : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (hK : Tendsto (fun t => log (B t/(S t+B t*R t))^2-(K t)^2) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => R t*(B t/(S t+B t*R t))) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => i1LastCenteredMoment (B t) (S t) (R t) 1 0-(K t)^2/2)
      (𝓝[>] 0) (𝓝 (π^2/6+dilogI a)) := by
  have hD := (hasDerivAt_dilogI ha).continuousAt.tendsto.comp hv
  have H := ((hK.div_const 2).const_add (π^2/6)).add hD
  simp only [zero_div, add_zero] at H
  apply H.congr
  intro t
  simp only [i1LastCenteredMoment, i1ThirdCenteredOne, add_zero, one_mul, zero_mul,
    sub_neg_eq_add, mul_neg, neg_neg, Function.comp_apply,
    mul_comm (R t) (B t/(S t+B t*R t))]
  ring

/-- If the intercept and slope have the same order, a finite pole has a simple model. -/
theorem tendsto_i1BoundaryOutsideUnit {b s r : ℝ → ℝ} (m : ℤ)
    (hb : DifferentiableAt ℝ b 0) (hs : ContinuousAt s 0) (hr : DifferentiableAt ℝ r 0)
    (hb₀ : 0 < b 0) (hr₀ : 0 < r 0) (h0 : s 0 = b 0*r 0) :
    Tendsto (fun t => i1LastPoleMoment (t^m*b t) (t^m*s t) (-(r t)) 1 0 +
      i1BoundaryLogModel m (b 0) t*log (r 0)+log (r 0)^2/2) (𝓝[>] 0) (𝓝 0) := by
  have hs₀ : 0 < s 0 := h0 ▸ mul_pos hb₀ hr₀
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t^m*b t ∧ 0 < t^m*s t ∧ 0 < r t := by
    have hb' := hb.continuousAt.eventually (lt_mem_nhds hb₀)
    have hs' := hs.eventually (lt_mem_nhds hs₀)
    have hr' := hr.continuousAt.eventually (lt_mem_nhds hr₀)
    filter_upwards [self_mem_nhdsWithin,
      hb'.filter_mono nhdsWithin_le_nhds, hs'.filter_mono nhdsWithin_le_nhds,
      hr'.filter_mono nhdsWithin_le_nhds] with t ht hbt hst hrt
    have ht' : 0 < t := ht
    exact ⟨mul_pos (zpow_pos ht' _) hbt,mul_pos (zpow_pos ht' _) hst,hrt⟩
  have hB := tendsto_i1BoundaryLogModel (F := fun t => t^m*b t) (n := m) hb hb₀
    (Eventually.of_forall fun _ => rfl)
  have hR := tendsto_i1BoundaryLogModel (F := r) (n := 0) hr hr₀
    (Eventually.of_forall fun t => by simp)
  have hBR := tendsto_i1BoundaryLogProduct hB.1 hR.1 hB.2 hR.2
  have hRR := tendsto_i1BoundaryLogProduct hR.1 hR.1 hR.2 hR.2
  have hV : Tendsto (fun t => (t^m*s t)/((t^m*b t)*r t)) (𝓝[>] 0) (𝓝 1) := by
    have H := (hs.div (hb.continuousAt.mul hr.continuousAt)
      (mul_pos hb₀ hr₀).ne').continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
    change Tendsto (fun t => s t/(b t*r t)) (𝓝[>] 0) (𝓝 (s 0/(b 0*r 0))) at H
    rw [h0,div_self (mul_pos hb₀ hr₀).ne'] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    have ht' : 0 < t := ht
    rw [mul_assoc,mul_div_mul_left _ _ (zpow_ne_zero _ ht'.ne')]
  simp only [i1BoundaryLogModel, Int.cast_zero, zero_mul, zero_add] at hBR hRR
  have H := tendsto_i1BoundaryOutsideDirect hpos hBR
    (by simpa only [pow_two] using hRR) hV zero_le_one
  have E : i1DilogRatioValue 1 = 0 := by
    norm_num [i1DilogRatioValue, dilogI]
  simpa only [E,neg_zero,i1BoundaryLogModel] using H

end QED.ThreeLoopE
