/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighMarginal
public import QED.ThreeLoopD.SetDMastersI2P2UlHighScale
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transport of the signed high branch

At fixed simplex and electron coordinates, scale the shifted momentum
by the simplex quadratic. Transport the absolute integral on the same
slices to justify both orders of the signed product integral.
-/

public section

open Set Real MeasureTheory Filter

namespace QED.ThreeLoopD

@[expose] noncomputable def i2P2Ul_highUZ : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))

private noncomputable instance : SFinite i2P2Ul_highUZ := by
  unfold i2P2Ul_highUZ
  infer_instance

private theorem i2P2Ul_highUZ_ae :
    ∀ᵐ p ∂i2P2Ul_highUZ, p ∈ (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1) := by
  unfold i2P2Ul_highUZ
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem i2P2Ul_scale_density {u z ρ : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hρ : ρ ∈ Ioi (1:ℝ)) :
    i2P2Ul_k u*i2P2Ul_highDensity (i2P2Ul_k u*ρ) u z = i2P2Ul_highTrip ρ u z := by
  have hk := (i2P2Ul_k_mem hu).1
  have h : i2P2Ul_k u < i2P2Ul_k u*ρ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hρ.out hk
  unfold i2P2Ul_highDensity i2P2Ul_highTrip
  dsimp only
  rw [ite_eq_left h, mul_div_cancel_left₀ _ hk.ne']
  have hq := mul_pos hk (one_pos.trans hρ.out)
  field_simp [hk.ne', hq.ne']

private theorem i2P2Ul_extend_density {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun q => i2P2Ul_highDensity q u z) (Ioi 0) ↔
      IntegrableOn (fun ρ => i2P2Ul_highTrip ρ u z) (Ioi 1) := by
  let k := i2P2Ul_k u
  let f (q : ℝ) := i2P2Ul_highDensity q u z
  have hk := (i2P2Ul_k_mem hu).1
  have he : f = (Ioi k).indicator f := by
    funext q
    by_cases h : k < q
    · exact (indicator_of_mem (show q ∈ Ioi k from h) f).symm
    · rw [indicator_of_notMem (show q ∉ Ioi k from h)]
      exact ite_eq_right h
  have hi : Ioi k ∩ Ioi (0:ℝ) = Ioi k :=
    inter_eq_left.mpr (Ioi_subset_Ioi hk.le)
  calc
    IntegrableOn f (Ioi 0) ↔ IntegrableOn f (Ioi k) := by
      conv_lhs => rw [he, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,hi]
    _ ↔ IntegrableOn (fun ρ => k*f (k*ρ)) (Ioi 1) :=
      integrableOn_i2P2Ul_high_scale hk f
    _ ↔ _ := integrableOn_congr_fun (fun _ hρ => i2P2Ul_scale_density hu hρ) measurableSet_Ioi

private theorem i2P2Ul_density_slice {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (f : ℝ → ℝ)
    (hf : ∀ q, i2P2Ul_highDensity q u z = 0 → f q = 0) :
    (∫ q in Ioi (0:ℝ), f q) = ∫ ρ in Ioi 1, i2P2Ul_k u*f (i2P2Ul_k u*ρ) := by
  let k := i2P2Ul_k u
  have hk := (i2P2Ul_k_mem hu).1
  have hi : Ioi k ∩ Ioi (0:ℝ) = Ioi k :=
    inter_eq_left.mpr (Ioi_subset_Ioi hk.le)
  have he : f = (Ioi k).indicator f := by
    funext q
    by_cases h : k < q
    · exact (indicator_of_mem (show q ∈ Ioi k from h) f).symm
    · rw [indicator_of_notMem (show q ∉ Ioi k from h)]
      exact hf q (ite_eq_right h)
  conv_lhs => rw [he, setIntegral_indicator measurableSet_Ioi,
    inter_comm (Ioi (0:ℝ)) (Ioi k), hi]
  exact integral_i2P2Ul_high_scale hk f

private theorem i2P2Ul_density_slice_signed {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ q in Ioi (0:ℝ), i2P2Ul_highDensity q u z) =
      ∫ ρ in Ioi 1, i2P2Ul_highTrip ρ u z := by
  rw [i2P2Ul_density_slice (z := z) hu (fun q => i2P2Ul_highDensity q u z) (fun _ h => h)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hρ => i2P2Ul_scale_density hu hρ

private theorem i2P2Ul_density_slice_norm {u z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ q in Ioi (0:ℝ), ‖i2P2Ul_highDensity q u z‖) =
      ∫ ρ in Ioi 1, ‖i2P2Ul_highTrip ρ u z‖ := by
  rw [i2P2Ul_density_slice (z := z) hu (fun q => ‖i2P2Ul_highDensity q u z‖)
    (fun _ h => by rw [h,norm_zero])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  dsimp only
  rw [← i2P2Ul_scale_density hu hρ, norm_mul, Real.norm_eq_abs (i2P2Ul_k u),
    abs_of_pos (i2P2Ul_k_mem hu).1]

theorem integrable_i2P2Ul_highDensity :
    Integrable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highDensity p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi 0)).prod i2P2Ul_highUZ) := by
  have hh : Integrable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highTrip p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi 1)).prod i2P2Ul_highUZ) := integrable_i2P2Ul_highTrip
  obtain ⟨h0,h1⟩ := (integrable_prod_iff' hh.aestronglyMeasurable).1 hh
  refine (integrable_prod_iff' measurable_i2P2Ul_highDensity.aestronglyMeasurable).2 ⟨?_,?_⟩
  · filter_upwards [h0,i2P2Ul_highUZ_ae] with p hp hdom
    exact (i2P2Ul_extend_density (z := p.2) hdom.1).2 hp
  · refine h1.congr ?_
    filter_upwards [i2P2Ul_highUZ_ae] with p hp
    exact (i2P2Ul_density_slice_norm (z := p.2) hp.1).symm

theorem integrableOn_i2P2Ul_highMarginal : IntegrableOn i2P2Ul_highMarginal (Ioi 0) := by
  have h := integrable_i2P2Ul_highDensity
  refine h.integral_prod_left.congr ?_
  filter_upwards [h.prod_right_ae, ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with q hq h0
  rw [i2P2Ul_highMarginal_eq h0]
  exact integral_prod _ hq

theorem integral_i2P2Ul_highMarginal_eq_trip :
    (∫ q in Ioi (0:ℝ), i2P2Ul_highMarginal q) =
      ∫ ρ in Ioi (1:ℝ), ∫ p : ℝ × ℝ, i2P2Ul_highTrip ρ p.1 p.2 ∂i2P2Ul_highUZ := by
  have h := integrable_i2P2Ul_highDensity
  have hh : Integrable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highTrip p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi 1)).prod i2P2Ul_highUZ) := integrable_i2P2Ul_highTrip
  calc
    _ = ∫ q in Ioi (0:ℝ), ∫ p : ℝ × ℝ, i2P2Ul_highDensity q p.1 p.2 ∂i2P2Ul_highUZ := by
      apply integral_congr_ae
      filter_upwards [h.prod_right_ae, ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi (a := (0:ℝ)))] with q hq h0
      rw [i2P2Ul_highMarginal_eq h0]
      exact (integral_prod _ hq).symm
    _ = ∫ p : ℝ × ℝ, (∫ q in Ioi (0:ℝ), i2P2Ul_highDensity q p.1 p.2) ∂i2P2Ul_highUZ :=
      (integral_prod _ h).symm.trans (integral_prod_symm _ h)
    _ = ∫ p : ℝ × ℝ, (∫ ρ in Ioi (1:ℝ), i2P2Ul_highTrip ρ p.1 p.2) ∂i2P2Ul_highUZ := by
      apply integral_congr_ae
      filter_upwards [i2P2Ul_highUZ_ae] with p hp
      exact i2P2Ul_density_slice_signed (z := p.2) hp.1
    _ = _ := (integral_prod_symm _ hh).symm.trans (integral_prod _ hh)

end QED.ThreeLoopD
