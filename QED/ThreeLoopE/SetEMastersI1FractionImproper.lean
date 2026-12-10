/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionCutoff
public import QED.ThreeLoopE.SetEMastersI1FractionLower
public import QED.ThreeLoopE.SetEMastersI1FractionUpperFirst
public import QED.ThreeLoopE.SetEMastersI1FractionUpperSecond

/-!
# Adjacent-fraction cutoff limits on the physical intervals

The anchored product vanishes at zero radial scale and at either
infinite-scale boundary. Compact exhaustion gives the full fiber
integral of the original density as a limit of adjusted integrals.
-/

public section

open Set Filter Topology MeasureTheory

namespace QED.ThreeLoopE

/-- Left endpoint of the physical interval when the ratio denominator is nonzero. -/
@[expose] noncomputable def i1FractionLowerEndpoint (p q z : ℝ) : ℝ :=
  if 0 < i1RatioDenominator p q z then i1AdjacentRatioThreshold p q z else 0

/-- Right endpoint of the physical interval when the ratio denominator is nonzero. -/
@[expose] noncomputable def i1FractionUpperEndpoint (p q z : ℝ) : ℝ :=
  if 0 < i1RatioDenominator p q z then 1 else i1AdjacentRatioThreshold p q z

/-- The nondegenerate interval is the interval between the two explicit endpoints. -/
theorem i1FractionInterval_eq_Ioo {p q z : ℝ} (hp : p < 1)
    (hQ : i1RatioDenominator p q z ≠ 0) :
    i1AdjacentFractionInterval p q z =
      Ioo (i1FractionLowerEndpoint p q z) (i1FractionUpperEndpoint p q z) := by
  have E : i1AdjacentRatioInfinity p q < z ↔ 0 < i1RatioDenominator p q z := by
    rw [i1AdjacentRatioInfinity, div_lt_iff₀ (sub_pos.mpr hp), i1RatioDenominator,
      sub_pos]
  have F : z < i1AdjacentRatioInfinity p q ↔ i1RatioDenominator p q z < 0 := by
    rw [i1AdjacentRatioInfinity, lt_div_iff₀ (sub_pos.mpr hp), i1RatioDenominator,
      sub_neg]
  rcases lt_or_gt_of_ne hQ with h | h
  · have hn := not_lt_of_ge h.le
    simp [i1AdjacentFractionInterval,i1FractionLowerEndpoint,i1FractionUpperEndpoint,E,F,h,hn]
  · simp [i1AdjacentFractionInterval,i1FractionLowerEndpoint,i1FractionUpperEndpoint,E,h]

/-- At fixed fractions both anchored boundary products vanish. -/
theorem tendsto_i1FractionBoundaryProduct_limits {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    let I := Ioo a b
    Tendsto (i1FractionBoundaryProduct v z) (𝓝[I] a) (𝓝 0) ∧
      Tendsto (i1FractionBoundaryProduct v z) (𝓝[I] b) (𝓝 0) := by
  let a := i1FractionLowerEndpoint (v 0) (v 1) z
  let b := i1FractionUpperEndpoint (v 0) (v 1) z
  have E := i1FractionInterval_eq_Ioo (z := z) (q := v 1) (hv 0).2 hQ
  change Tendsto _ (𝓝[Ioo a b] a) (𝓝 0) ∧ Tendsto _ (𝓝[Ioo a b] b) (𝓝 0)
  rw [← E]
  have h := tendsto_i1FourFractionAnchoredProduct_threshold hv hz hz₁ hQ
  rcases lt_or_gt_of_ne hQ with hq | hq
  · have ha : a = 0 := by simp [a,i1FractionLowerEndpoint,not_lt_of_ge hq.le]
    have hb : b = i1AdjacentRatioThreshold (v 0) (v 1) z := by
      simp [b,i1FractionUpperEndpoint,not_lt_of_ge hq.le]
    rw [ha,hb]
    exact ⟨tendsto_i1FourFractionAnchoredProduct_zeroEnd hv hz hq,h⟩
  · have ha : a = i1AdjacentRatioThreshold (v 0) (v 1) z := by
      simp [a,i1FractionLowerEndpoint,hq]
    have hb : b = 1 := by simp [b,i1FractionUpperEndpoint,hq]
    rw [ha,hb]
    exact ⟨h,tendsto_i1FourFractionAnchoredProduct_one hv hz hq⟩

/-- The two-sided compact cutoff converges to the physical fiber integral. -/
theorem tendsto_i1AdjustedFraction_physical {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z)
      (i1AdjacentFractionInterval (v 0) (v 1) z)) :
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    Tendsto (fun t => ∫ A in (a+t)..(b-t), i1AdjustedFractionDensity v z A) (𝓝[>] 0)
      (𝓝 (∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
        i1FourRatioDensity (Fin.cons A v) z)) := by
  let a := i1FractionLowerEndpoint (v 0) (v 1) z
  let b := i1FractionUpperEndpoint (v 0) (v 1) z
  have E : i1AdjacentFractionInterval (v 0) (v 1) z = Ioo a b :=
    i1FractionInterval_eq_Ioo (hv 0).2 hQ
  have hp := (hv 0).1
  have hq := (hv 1).1
  have hden := add_pos hp (mul_pos hz hq)
  have hT : i1AdjacentRatioThreshold (v 0) (v 1) z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hz hq) hden, (div_lt_one hden).2 (by linarith)⟩
  have hab : a < b := by
    rcases lt_or_gt_of_ne hQ with h | h
    · simpa [a,b,i1FractionLowerEndpoint,i1FractionUpperEndpoint,not_lt_of_ge h.le] using hT.1
    · simpa [a,b,i1FractionLowerEndpoint,i1FractionUpperEndpoint,h] using hT.2
  have hδ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (b-a)/2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos (sub_pos.mpr hab)))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => a+t) (𝓝[>] 0) (𝓝[Ioo a b] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using ht.const_add a,?_⟩
    filter_upwards [hδ,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t h't ht
    have H : 0 < t := ht
    exact ⟨by linarith,by linarith⟩
  have hr : Tendsto (fun t => b-t) (𝓝[>] 0) (𝓝[Ioo a b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_zero] using ht.const_sub b,?_⟩
    filter_upwards [hδ,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t h't ht
    have H : 0 < t := ht
    exact ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := tendsto_i1FractionBoundaryProduct_limits hv hz hz₁ hQ
  change Tendsto _ _ (𝓝 (∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
    i1FourRatioDensity (Fin.cons A v) z))
  rw [E] at hf ⊢
  exact tendsto_i1AdjustedFraction_cutoff hv hz hz₁ E hf h₁ h₂ hl hr
    (hδ.mono fun _ h => by linarith)

end QED.ThreeLoopE
