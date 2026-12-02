/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Unsplit
import QED.DimReg.ThreeLoopVal8HalfReflection
import QED.DimReg.VacuumTwoMass
import QED.DimReg.CubeSplit
import QED.ThreeLoopD.SetDMastersI12RestAnalytic

/-!
# The two sector substitutions for the homogeneous I₁₂ remainder

Reflect the equal-mass bubble fraction, rescale it by one half, and
divide the square of the two bubble parameters into its two sectors.
Homogeneity isolates the powers of the radial and fraction coordinates.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

/-- The density of the sector in which the first bubble parameter is larger. -/
noncomputable def i12SectorADensity (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε z.1 z.2.1 * i12GA ε z.1 z.2.1 z.2.2

/-- The density of the sector in which the second bubble parameter is larger. -/
noncomputable def i12SectorBDensity (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε z.1 z.2.1 * i12GB ε z.1 z.2.1 z.2.2

private theorem i12Phi0_scale (ε : ℂ) {ρ X Y : ℝ} (hρ : 0 < ρ) (hX : 0 < X) (hY : 0 < Y) :
    i12Phi0 ε (ρ * X) (ρ * Y) = (ρ : ℂ) ^ (-3 * ε) * i12Phi0 ε X Y := by
  have hr : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have e : (ρ : ℂ) ^ (-3 * ε) * (ρ : ℂ) ^ (2 : ℕ) = (ρ : ℂ) ^ (2 - 3 * ε) := by
    rw [← cpow_natCast, ← cpow_add _ _ hr]
    congr 1
    push_cast
    ring
  unfold i12Phi0
  rw [← mul_add, cpow_ofReal_mul hρ.le (by positivity), cpow_ofReal_mul hρ.le hX.le,
    cpow_ofReal_mul hρ.le hY.le, ← e]
  push_cast
  field_simp [hr, ofReal_ne_zero.mpr hX.ne', ofReal_ne_zero.mpr hY.ne']

private noncomputable def i12HalfDensity (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12UnsplitDensity i12Phi0 ε (z.1 / 2,z.2)

private theorem i12HalfDensity_eq (ε : ℂ) (z : ℝ × ℝ × ℝ) :
    i12HalfDensity ε z = i12Wt ε (z.1 * i12H z.1) z.2.1 z.2.2 *
      i12Phi0 ε (z.2.2 * z.2.1) ((1 - z.2.2) * (z.1 * i12H z.1)) := by
  have h : i12CompareFrac (z.1 / 2) = z.1 * i12H z.1 := by
    unfold i12CompareFrac i12H
    ring
  unfold i12HalfDensity i12UnsplitDensity i12CompareX i12CompareY
  dsimp only
  rw [h]

private theorem i12_sector_factor (ε : ℂ) {ρ θ c t u X Y h : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 < h) (hX : 0 < X) (hY : 0 < Y)
    (hct : c * t = ρ * (ρ * (θ * h))) :
    (ρ : ℂ) * (i12Wt ε c t u * i12Phi0 ε (ρ * X) (ρ * Y)) =
      i12SecWt ε ρ θ *
        ((h : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε) *
          ((u * (1 - u) : ℝ) : ℂ) ^ ε * i12Phi0 ε X Y) := by
  have hr : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have e : (ρ : ℂ) * (ρ : ℂ) ^ (2 * ε - 1) * (ρ : ℂ) ^ (2 * ε - 1) * (ρ : ℂ) ^ (-3 * ε) =
      (ρ : ℂ) ^ (ε - 1) := by
    nth_rw 1 [← cpow_one (ρ : ℂ)]
    rw [← cpow_add _ _ hr, ← cpow_add _ _ hr, ← cpow_add _ _ hr]
    congr 1
    ring
  unfold i12Wt i12SecWt
  rw [hct, i12Phi0_scale ε hρ hX hY, cpow_ofReal_mul hρ.le (by positivity),
    cpow_ofReal_mul hρ.le (by positivity), cpow_ofReal_mul hθ.le hh.le, ← e]
  ring

private theorem i12_sectorA_pull (ε : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    (z.1 : ℂ) * i12HalfDensity ε (z.1,z.1 * z.2.1,z.2.2) = i12SectorADensity ε z := by
  obtain ⟨hρ,hθ,hu⟩ := hz
  have hh := i12H_pos (hρ.2.trans (by norm_num))
  rw [i12HalfDensity_eq]
  change (z.1 : ℂ) * (i12Wt ε (z.1 * i12H z.1) (z.1 * z.2.1) z.2.2 *
    i12Phi0 ε (z.2.2 * (z.1 * z.2.1)) ((1 - z.2.2) * (z.1 * i12H z.1))) = _
  rw [show z.2.2 * (z.1 * z.2.1) = z.1 * (z.2.2 * z.2.1) by ring,
    show (1 - z.2.2) * (z.1 * i12H z.1) = z.1 * ((1 - z.2.2) * i12H z.1) by ring]
  exact i12_sector_factor ε hρ.1 hθ.1 hh (mul_pos hu.1 hθ.1)
    (mul_pos (sub_pos.mpr hu.2) hh) (by ring)

private theorem i12_sectorB_pull (ε : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    (z.1 : ℂ) * i12HalfDensity ε (z.1 * z.2.1,z.1,z.2.2) = i12SectorBDensity ε z := by
  obtain ⟨hρ,hθ,hu⟩ := hz
  have hS : z.1 * z.2.1 < 2 := by nlinarith [hρ.1,hρ.2,hθ.1,hθ.2]
  have hh := i12H_pos hS
  rw [i12HalfDensity_eq]
  change (z.1 : ℂ) * (i12Wt ε ((z.1 * z.2.1) * i12H (z.1 * z.2.1)) z.1 z.2.2 *
    i12Phi0 ε (z.2.2 * z.1) ((1 - z.2.2) * ((z.1 * z.2.1) * i12H (z.1 * z.2.1)))) = _
  rw [mul_comm z.2.2 z.1,
    show (1 - z.2.2) * ((z.1 * z.2.1) * i12H (z.1 * z.2.1)) =
      z.1 * ((1 - z.2.2) * z.2.1 * i12H (z.1 * z.2.1)) by ring]
  exact i12_sector_factor ε hρ.1 hθ.1 hh hu.1
    (mul_pos (mul_pos (sub_pos.mpr hu.2) hθ.1) hh) (by ring)

private theorem i12CubePi_mp :
    MeasurePreserving vacuumTwoMassEquiv (volume.restrict (unitCube 3))
      (volume.restrict i12CompareCube) := by
  let V := Ioc (0 : ℝ) 1
  have hpre : vacuumTwoMassEquiv ⁻¹' (V ×ˢ (V ×ˢ V)) = unitCube 3 := by
    ext x
    simp only [mem_preimage, vacuumTwoMassEquiv_apply, mem_prod, V, mem_unitCube, mem_Ioc]
    constructor
    · rintro ⟨h2,h0,h1⟩ j
      fin_cases j
      exacts [h0,h1,h2]
    · exact fun H => ⟨H 2,H 0,H 1⟩
  have hmV : MeasurableSet V := measurableSet_Ioc
  have h := measurePreserving_vacuumTwoMassEquiv.restrict_preimage (hmV.prod (hmV.prod hmV))
  rw [hpre] at h
  have hM : volume.restrict (V ×ˢ (V ×ˢ V)) =
      (volume : Measure (ℝ × ℝ × ℝ)).restrict i12CompareCube := by
    change ((volume : Measure ℝ).prod (volume.prod volume)).restrict (V ×ˢ (V ×ˢ V)) =
      ((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube
    rw [i12CompareCube, ← Measure.prod_restrict, ← Measure.prod_restrict,
      ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  exact hM ▸ h

private noncomputable def i12CubePiSwap : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 0 2)

private theorem i12CubePiSwap_mp :
    MeasurePreserving i12CubePiSwap (volume.restrict (unitCube 3))
      (volume.restrict (unitCube 3)) := by
  have h : volume.restrict (unitCube 3) =
      Measure.pi (fun _ : Fin 3 => volume.restrict (Ioc (0 : ℝ) 1)) := by
    change (Measure.pi (fun _ : Fin 3 => volume)).restrict _ = _
    exact Measure.restrict_pi_pi _ _
  rw [h]
  exact measurePreserving_piCongrLeft (fun _ : Fin 3 => volume.restrict (Ioc (0 : ℝ) 1)) _

private theorem i12HalfDensity_integral {ε : ℂ} (hε : ε ∈ i12CompareStrip) :
    IntegrableOn (i12HalfDensity ε) i12CompareCube ∧
      i12R0 ε = ∫ z in i12CompareCube, i12HalfDensity ε z := by
  let f := i12UnsplitDensity i12Phi0 ε
  have hm : Measurable f := by
    unfold f i12UnsplitDensity i12Phi0 i12Wt i12CompareX i12CompareY i12CompareFrac
    fun_prop
  have hI := (integrable_i12Unsplit hε).1
  have hm' : (volume : Measure (ℝ × ℝ × ℝ)).restrict i12CompareCube =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod
        (((volume : Measure ℝ).prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)) := by
    change ((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube = _
    exact (Measure.prod_restrict _ _).symm
  rw [IntegrableOn, hm'] at hI
  have hs (x : ℝ) (a : ℝ × ℝ) : f (1 - x,a) = f (x,a) := by
    have H : i12CompareFrac (1 - x) = i12CompareFrac x := by unfold i12CompareFrac; ring
    simp only [f, i12UnsplitDensity, i12CompareX, i12CompareY, H]
  obtain ⟨hI',he⟩ := integral_prod_i12HalfReflection hm hI hs
  unfold i12R0
  rw [IntegrableOn, hm']
  exact ⟨hI', he⟩

/-- The original homogeneous subtraction equals its two sector integrals. -/
theorem i12R0_eq_sector_integrals {ε : ℂ} (hε : ε ∈ i12CompareStrip) :
    i12R0 ε = (∫ z in i12CompareCube, i12SectorADensity ε z) +
      ∫ z in i12CompareCube, i12SectorBDensity ε z := by
  obtain ⟨hI,hE⟩ := i12HalfDensity_integral hε
  let e := vacuumTwoMassEquiv
  let e' := i12CubePiSwap.trans e
  have hmp : MeasurePreserving e' (volume.restrict (unitCube 3))
      (volume.restrict i12CompareCube) := i12CubePi_mp.comp i12CubePiSwap_mp
  let f := i12HalfDensity ε ∘ e
  have hf : IntegrableOn f (unitCube 3) :=
    (i12CubePi_mp.integrable_comp_emb e.measurableEmbedding).mpr hI
  obtain ⟨_,_,hS⟩ := integral_unitCube_split (i := (0 : Fin 3)) (j := 2) (by decide) hf
  have hR := i12CubePi_mp.integral_comp' (i12HalfDensity ε)
  rw [hE, ← hR]
  change (∫ x in unitCube 3, f x) = _
  rw [hS]
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  congr 1
  · rw [← i12CubePi_mp.symm.integral_comp' (fun x => x 2 • f (splitMap 0 2 x))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with z hz
    change (z.1 : ℂ) * i12HalfDensity ε (z.1,z.1 * z.2.1,z.2.2) =
      i12SectorADensity ε z
    exact i12_sectorA_pull ε hz
  · rw [← hmp.symm.integral_comp' (fun x => x 0 • f (splitMap 2 0 x))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with z hz
    change (z.1 : ℂ) * i12HalfDensity ε (z.1 * z.2.1,z.1,z.2.2) =
      i12SectorBDensity ε z
    exact i12_sectorB_pull ε hz

end QED.ThreeLoopD
