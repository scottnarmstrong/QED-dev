/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentChart
public import QED.ThreeLoopE.SetEMastersI1MobiusIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The physical period in the scale ratio chart

First separate the scale and the three adjacent-pair fractions.
The two affine scale factors are proportional on a null set of
shapes. Elsewhere the radial change is a Möbius map.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

/-- The box of the three adjacent-pair fractions A, p and q. -/
@[expose] def i1AdjacentShapeBox : Set (Fin 3 → ℝ) :=
  {w | ∀ i, w i ∈ Ioo (0 : ℝ) 1}

/-- Measurability of the shape box. -/
theorem measurableSet_i1AdjacentShapeBox : MeasurableSet i1AdjacentShapeBox := by
  rw [show i1AdjacentShapeBox = Set.pi univ (fun _ : Fin 3 => Ioo (0 : ℝ) 1) by
    ext w
    simp [i1AdjacentShapeBox, Set.mem_pi]]
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)

/-- The four electron amplitudes at unit scale. -/
@[expose] noncomputable def i1AdjacentAmplitudes (w : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![w 0*w 1,w 0*(1-w 1),(1-w 0)*(1-w 2),(1-w 0)*w 2]

/-- The signed difference of the two shape weights in the inverse scale map. -/
@[expose] noncomputable def i1AdjacentGap (w : Fin 3 → ℝ) : ℝ :=
  w 0*w 1*(1-w 1)-(1-w 0)*w 2*(1-w 2)

private def i1AdjacentSplit (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private theorem i1AdjacentSplit_apply {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    i1AdjacentSplit n z = Fin.cons z.2 z.1 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem i1AdjacentSplit_measurePreserving (n : ℕ) : MeasurePreserving (i1AdjacentSplit n) :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

private theorem preimage_i1AdjacentPairBox :
    i1AdjacentSplit 3 ⁻¹' i1AdjacentPairBox = i1AdjacentShapeBox ×ˢ Ioi (0 : ℝ) := by
  ext z
  rw [mem_preimage, i1AdjacentSplit_apply]
  change (0 < z.2 ∧ z.1 0 ∈ Ioo (0:ℝ) 1 ∧ z.1 1 ∈ Ioo (0:ℝ) 1 ∧
    z.1 2 ∈ Ioo (0:ℝ) 1) ↔ (∀ i, z.1 i ∈ Ioo (0:ℝ) 1) ∧ 0 < z.2
  constructor
  · intro h
    refine ⟨fun i => ?_,h.1⟩
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨h.2,h.1 0,h.1 1,h.1 2⟩

/-- Density of the adjacent-pair period, including its Jacobian. -/
@[expose] noncomputable def i1AdjacentPairDensity (z : Fin 4 → ℝ) : ℝ :=
  i1AdjacentPairJacobian z*i1LastPhotonGrouped (i1UnitElectronSection (i1AdjacentPairMap z))

private theorem i1AdjacentPairDensity_fubini :
    (∀ᵐ w ∂volume.restrict i1AdjacentShapeBox,
      IntegrableOn (fun s => i1AdjacentPairDensity (Fin.cons s w)) (Ioi (0 : ℝ))) ∧
    (∫ x in i1AdjacentPairBox, i1AdjacentPairDensity x) =
      ∫ w in i1AdjacentShapeBox, ∫ s in Ioi (0 : ℝ), i1AdjacentPairDensity (Fin.cons s w) := by
  have hp := i1AdjacentSplit_measurePreserving 3
  have hI : IntegrableOn i1AdjacentPairDensity i1AdjacentPairBox :=
    (i1AdjacentPair_change _ integrableOn_i1UnitElectronPeriod).1
  have hprod := (hp.integrableOn_comp_preimage (i1AdjacentSplit 3).measurableEmbedding).mpr hI
  have hchange := hp.setIntegral_preimage_emb (i1AdjacentSplit 3).measurableEmbedding
    i1AdjacentPairDensity i1AdjacentPairBox
  rw [preimage_i1AdjacentPairBox, Measure.volume_eq_prod] at hprod hchange
  have H := hprod
  rw [IntegrableOn, ← Measure.prod_restrict] at H
  refine ⟨?_, hchange.symm.trans ((setIntegral_prod _ hprod).trans ?_)⟩
  · simpa only [i1AdjacentSplit_apply, Function.comp_apply, IntegrableOn] using H.prod_right_ae
  · simp only [i1AdjacentSplit_apply, Function.comp_apply]

/-- The proportional-scale-factor locus is null in the shape box. -/
theorem ae_i1AdjacentGap_ne :
    ∀ᵐ w ∂volume.restrict i1AdjacentShapeBox, i1AdjacentGap w ≠ 0 := by
  have hm : Measurable i1AdjacentGap := by
    unfold i1AdjacentGap
    fun_prop
  have hP : MeasurableSet {w | w ∈ i1AdjacentShapeBox → i1AdjacentGap w ≠ 0} := by
    simp only [imp_iff_not_or]
    exact measurableSet_i1AdjacentShapeBox.compl.union
      (hm (measurableSet_singleton (0 : ℝ)).compl)
  rw [ae_restrict_iff' measurableSet_i1AdjacentShapeBox,
    ← (i1AdjacentSplit_measurePreserving 2).map_eq,
    (i1AdjacentSplit 2).measurableEmbedding.ae_map_iff, Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ((i1AdjacentSplit 2).measurable hP)).2
  filter_upwards with pq
  let f := pq 0*(1-pq 0)
  let g := pq 1*(1-pq 1)
  filter_upwards [Measure.ae_ne (μ := (volume : Measure ℝ)) (g/(f+g))] with A hA
  rw [i1AdjacentSplit_apply]
  intro hw hh
  have hp := hw 1
  have hq := hw 2
  change pq 0 ∈ Ioo (0 : ℝ) 1 at hp
  change pq 1 ∈ Ioo (0 : ℝ) 1 at hq
  have hv : 0 < f+g := add_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_pos hq.1 (sub_pos.mpr hq.2))
  apply hA
  apply (eq_div_iff hv.ne').mpr
  change A*pq 0*(1-pq 0) - (1-A)*pq 1*(1-pq 1) = 0 at hh
  dsimp only [f,g]
  linarith

/-- The interval in the scale ratio at fixed fractions. -/
@[expose] noncomputable def i1AdjacentRatioInterval (w : Fin 3 → ℝ) : Set ℝ :=
  let v := i1AdjacentAmplitudes w
  let a := v 0
  let d := v 3
  let α := v 2*(v 0+v 1)
  let β := v 1*(v 2+v 3)
  Ioo (min (a/d) (α/β)) (max (a/d) (α/β))

/-- The grouped photon endpoint multiplied by the full Jacobian in the scale ratio. -/
@[expose] noncomputable def i1AdjacentRatioDensity (w : Fin 3 → ℝ) (z : ℝ) : ℝ :=
  let v := i1AdjacentAmplitudes w
  let a := v 0
  let d := v 3
  let α := v 2*(v 0+v 1)
  let β := v 1*(v 2+v 3)
  |a*β-d*α|/(z*β-α)^2 *
    i1AdjacentPairDensity (Fin.cons (i1ScaleMobiusInv a d α β z) w)

/-- The physical period with its radial variable given by the scale ratio. -/
theorem i1PInt_zero_eq_adjacentRatioPeriod :
    i1PInt 0 =
      -((∫ w in i1AdjacentShapeBox, ∫ z in i1AdjacentRatioInterval w,
        i1AdjacentRatioDensity w z : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_adjacentPairPeriod]
  change -((∫ w in i1AdjacentPairBox, i1AdjacentPairDensity w : ℝ) : ℂ) = _
  rw [i1AdjacentPairDensity_fubini.2]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_i1AdjacentGap_ne, ae_restrict_mem measurableSet_i1AdjacentShapeBox]
    with w hg hw
  let v := i1AdjacentAmplitudes w
  let a := v 0
  let d := v 3
  let α := v 2*(v 0+v 1)
  let β := v 1*(v 2+v 3)
  have wA := hw 0
  have wp := hw 1
  have wq := hw 2
  have hA₀ : 0 < w 0 := wA.1
  have hp₀ : 0 < w 1 := wp.1
  have hq₀ : 0 < w 2 := wq.1
  have hA := sub_pos.mpr wA.2
  have hp := sub_pos.mpr wp.2
  have hq := sub_pos.mpr wq.2
  have hd : 0 < d := by simp [d,v,i1AdjacentAmplitudes]; positivity
  have hβ : 0 < β := by simp [β,v,i1AdjacentAmplitudes]; positivity
  have he : a*β-d*α = w 0*(1-w 0)*i1AdjacentGap w := by
    simp [a,d,α,β,v,i1AdjacentAmplitudes,i1AdjacentGap]
    ring
  have hΔ : a*β-d*α ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mul_pos wA.1 hA).ne' hg
  exact (i1ScaleMobius_integral hd hβ hΔ
    (fun s => i1AdjacentPairDensity (Fin.cons s w))).2

end QED.ThreeLoopE
