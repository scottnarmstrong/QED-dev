/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighTransport
public import QED.ThreeLoopD.SetDMastersI2P2UlHighSignedChange

/-!
# Integrate the simplex coordinate before rationalization

Group the photon and electron coordinates as a pair, then integrate
the simplex coordinate. The absolute bound on the three-variable
kernel justifies this order.
-/

public section

open Set Real MeasureTheory Function

namespace QED.ThreeLoopD

/-- The averaged high-branch kernel for the logarithmic photon measure. -/
@[expose] noncomputable def i2P2Ul_highUAvg (p : ℝ × ℝ) : ℝ :=
  p.1*(∫ u in Ioo (0:ℝ) 1, i2P2Ul_highTrip p.1 u p.2)

private theorem i2P2Ul_measurable_unitIntegral {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : Measurable f) : Measurable (fun p : ℝ × ℝ => ∫ u in Ioo (0:ℝ) 1, f (p,u)) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) 1))).measurable

private def i2P2Ul_highUMap (p : (ℝ × ℝ) × ℝ) : ℝ × (ℝ × ℝ) :=
  (p.1.1,p.2,p.1.2)

private theorem measurable_i2P2Ul_highUMap : Measurable i2P2Ul_highUMap := by
  unfold i2P2Ul_highUMap
  exact (measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

private theorem measurable_i2P2Ul_highUAvg_integral :
    Measurable (fun p : ℝ × ℝ => ∫ u in Ioo (0:ℝ) 1, i2P2Ul_highTrip p.1 u p.2) := by
  let f := (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highTrip p.1 p.2.1 p.2.2) ∘ i2P2Ul_highUMap
  have hm : Measurable f := measurable_i2P2Ul_highTrip.comp measurable_i2P2Ul_highUMap
  have h := i2P2Ul_measurable_unitIntegral hm
  exact h
private theorem measurable_i2P2Ul_highUAvg : Measurable i2P2Ul_highUAvg := by
  unfold i2P2Ul_highUAvg
  exact measurable_fst.mul measurable_i2P2Ul_highUAvg_integral

private theorem i2P2Ul_highUAvg_transport :
    let mρ := (volume : Measure ℝ).restrict (Ioi 1)
    let m := (volume : Measure ℝ).restrict (Ioo 0 1)
    let F (p : ℝ × ℝ) := i2P2Ul_highUAvg p/p.1
    Integrable F (mρ.prod m) ∧ (∫ q in Ioi 0, i2P2Ul_highMarginal q) =
      ∫ p, F p ∂(mρ.prod m) := by
  dsimp only
  let mρ := (volume : Measure ℝ).restrict (Ioi 1)
  let m := (volume : Measure ℝ).restrict (Ioo 0 1)
  let f (p : ℝ × (ℝ × ℝ)) := i2P2Ul_highTrip p.1 p.2.1 p.2.2
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ))
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (m.prod m) (m.prod m) := Measure.measurePreserving_swap
  have hp : MeasurePreserving e ((mρ.prod m).prod m) (mρ.prod (m.prod m)) :=
    ((MeasurePreserving.id mρ).prod hs).comp (measurePreserving_prodAssoc mρ m m)
  have hi : Integrable f (mρ.prod (m.prod m)) := integrable_i2P2Ul_highTrip
  have hj := (hp.integrable_comp_emb e.measurableEmbedding (g := f)).2 hi
  let g (p : ℝ × ℝ) := ∫ u, i2P2Ul_highTrip p.1 u p.2 ∂m
  have hg : Integrable g (mρ.prod m) := hj.integral_prod_left
  have he : g =ᵐ[mρ.prod m] (fun p => i2P2Ul_highUAvg p/p.1) := by
    change ∀ᵐ p ∂((volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1))), _
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp'
    have hρ := one_pos.trans hp'.1
    unfold i2P2Ul_highUAvg
    exact (mul_div_cancel_left₀ _ hρ.ne').symm
  refine ⟨hg.congr he,?_⟩
  rw [integral_i2P2Ul_highMarginal_eq_trip]
  have h₁ : (∫ ρ, (∫ p, f (ρ,p) ∂(m.prod m)) ∂mρ) =
      ∫ p, f p ∂(mρ.prod (m.prod m)) := (integral_prod f hi).symm
  change (∫ ρ, (∫ p, f (ρ,p) ∂(m.prod m)) ∂mρ) = _
  rw [h₁, ← hp.integral_comp e.measurableEmbedding]
  change (∫ p, (f ∘ e) p ∂((mρ.prod m).prod m)) = _
  rw [integral_prod _ hj]
  exact integral_congr_ae he

theorem integrable_i2P2Ul_transformed_highUAvg :
    Integrable (i2P2Ul_transformed i2P2Ul_highUAvg)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) :=
  (i2P2Ul_high_signed_change measurable_i2P2Ul_highUAvg i2P2Ul_highUAvg_transport.1).1

theorem integral_i2P2Ul_highMarginal_eq_transformed :
    (∫ q in Ioi 0, i2P2Ul_highMarginal q) =
      ∫ p, i2P2Ul_transformed i2P2Ul_highUAvg p ∂
        ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) :=
  i2P2Ul_highUAvg_transport.2.trans
    (i2P2Ul_high_signed_change measurable_i2P2Ul_highUAvg i2P2Ul_highUAvg_transport.1).2

end QED.ThreeLoopD
