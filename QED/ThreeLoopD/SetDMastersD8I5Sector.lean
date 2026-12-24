/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I5Poly
public import QED.ThreeLoopD.SetDMastersI5Def


/-!
# The physical sector for I₅

The checked sector agrees with the physical val8 label and with the
Schwinger representation on the convergent strip.
-/

public section

open MeasureTheory Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont

namespace QED.ThreeLoopD

open SetDCertFull

private theorem i5Bounds {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hp : ps ∈ (d8I5Sector.tree T).paths) (k : Fin 6) :
    let f := d8UnitForm d8I5Sector T ps k
    let A := d8UnitBase (N := 6) f
    let B := f.2.2
    1 ≤ slopeZ d8I5Weight 2 f ∧ -1 ≤ A ∧ |B| ≤ 6 ∧
      (B = 0 → 1 ≤ A) ∧ 0 ≤ A ∧ (A = 0 → B < 0) := by
  have H := (d8I5BoxCheck T).2 ps (by simpa only [d8I5Sector] using hp) k
  simpa only [d8UnitForm, d8UnitBase, d8I5Base, LPSectorData.leafMin, d8I5Sector] using H

theorem d8_i5_reGt {ε : ℂ} (hε : |ε.re| < 1 / 2) :
    d8I5Sector.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε :=
  d8Unit_reGt d8I5Sector (fun _ _ hp k => ⟨(i5Bounds hp k).2.1, (i5Bounds hp k).2.2.1⟩) hε

private theorem i5_reGt_abs {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 40) :
    d8I5Sector.ReGt (fun _ _ => 1) d8UnitDim 0 ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm d8I5Sector T ps k
  have hA := (i5Bounds hp k).2.2.2.2.1
  have hB := (i5Bounds hp k).2.2.1
  change 0 ≤ d8UnitBase (N := 6) f at hA
  change |f.2.2| ≤ 6 at hB
  change 0 < (d8UnitBase (N := 6) f : ℝ) - (f.2.2 : ℝ) * ε.re
  by_cases h : d8UnitBase (N := 6) f = 0
  · have hB' : (f.2.2 : ℝ) < 0 := by exact_mod_cast (i5Bounds hp k).2.2.2.2.2 h
    rw [h, Int.cast_zero, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hB' ha)
  · have hA' : (1 : ℝ) ≤ (d8UnitBase (N := 6) f : ℝ) := by
      exact_mod_cast (show 1 ≤ d8UnitBase (N := 6) f by omega)
    have hB' : (f.2.2 : ℝ) ≤ 6 := by exact_mod_cast (abs_le.mp hB).2
    nlinarith [mul_le_mul_of_nonneg_right hB' ha.le]

theorem d8_i5_eq_val8_of_irr {ε : ℂ} (hε : |ε.re| < 1 / 2) (hd : TwoLoopSESector.Irr (4 - 2 * ε)) :
    d8UnitVal d8I5Sector ε = val8 (toVec 9 sdM5.1) (4 - 2 * ε) := by
  let n := toVec 9 sdM5.1
  have hn : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hlin : face8HasLinearTerms sdM5.1 = true := by decide +kernel
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 6 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 6 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I5Emb d8I5Emb_ne_last
  exact d8UnitVal_eq_val8_of_irr d8I5Sector d8I5Weight 2 (by decide)
    d8I5Emb σ hg n hn h8 d8I5Emb_label d8I5Label_active hsum hmax
    (fun x => (d8I5Poly_eval x).symm) d8I5Poly_pos (face8_linear_witness _ hlin _ d8I5Emb_label)
    (fun _ _ hp k => (i5Bounds hp k).1) hd (d8_i5_reGt hε)
    (d8Unit_regular_of_irr d8I5Sector (fun _ _ hp k => (i5Bounds hp k).2.2.2.1) hd)

theorem d8_i5_eq_val8 {ε : ℂ} (hε : |ε.re| < 1 / 2) (him : ε.im ≠ 0) :
    d8UnitVal d8I5Sector ε = val8 (toVec 9 sdM5.1) (4 - 2 * ε) :=
  d8_i5_eq_val8_of_irr hε (irr_dim him)

/-- The absolutely convergent I₅ sector on the positive part of the small disk. -/
theorem d8_i5_eq_schwinger {ε : ℂ} (ha : 0 < ε.re) (hb : ε.re < 1 / 40) :
    IntegrableOn (d8I5Family.schwIntegrand (fun _ => 1) (d8UnitDim ε)) (posOrthant 6) ∧
    d8UnitVal d8I5Sector ε = ∫ x in posOrthant 6,
      d8I5Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) x := by
  have hA : d8I5Family.projA (fun _ => 1) (d8UnitDim ε) = 3 * ε := by
    simp [FeynmanFamily.projA, d8I5Family, d8UnitDim]
    ring
  have hB : d8I5Family.projB (fun _ => 1) (d8UnitDim ε) = 2 - 4 * ε := by
    simp [FeynmanFamily.projB, d8I5Family, d8UnitDim]
    ring
  have hA' : 0 < (d8I5Family.projA (fun _ => 1) (d8UnitDim ε)).re := by
    rw [hA]
    norm_num [mul_re, ha]
  have hB' : 0 < (d8I5Family.projB (fun _ => 1) (d8UnitDim ε)).re := by
    rw [hB]
    norm_num [sub_re, mul_re]
    linarith
  exact d8UnitVal_eq_schwinger d8I5Sector d8I5Family d8I5Family_lpPoly_eq
    d8I5Family_homogeneous d8I5Family_U_pos d8I5Family_F_pos rfl hA' hB' (i5_reGt_abs ha hb)

end QED.ThreeLoopD
