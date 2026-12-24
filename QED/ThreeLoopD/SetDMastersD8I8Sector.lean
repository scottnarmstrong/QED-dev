/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I8Poly
public import QED.ThreeLoopD.SetDMastersI8Def


/-!
# The physical sector for I₈

The checked sector agrees with the physical val8 label and with the
Schwinger representation on the convergent strip.
-/

public section

open MeasureTheory Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont

namespace QED.ThreeLoopD

open SetDCertFull

private theorem i8Bounds {T : Finset (Fin 5)} {ps : List (Fin 5 × Fin 5)}
    (hp : ps ∈ (d8I8Sector.tree T).paths) (k : Fin 5) :
    let f := d8UnitForm d8I8Sector T ps k
    let A := d8UnitBase (N := 5) f
    let B := f.2.2
    1 ≤ slopeZ d8I8Weight 2 f ∧ -1 ≤ A ∧ |B| ≤ 6 ∧
      (B = 0 → 1 ≤ A) ∧ 0 < 25 * A - 9 * B ∧ 0 < 25 * A - 11 * B := by
  have H := (d8I8BoxCheck T).2 ps (by simpa only [d8I8Sector] using hp) k
  simpa only [d8UnitForm, d8UnitBase, d8I8Base, LPSectorData.leafMin, d8I8Sector] using H

theorem d8_i8_reGt {ε : ℂ} (hε : |ε.re| < 1 / 2) :
    d8I8Sector.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε :=
  d8Unit_reGt d8I8Sector (fun _ _ hp k => ⟨(i8Bounds hp k).2.1, (i8Bounds hp k).2.2.1⟩) hε

private theorem i8_reGt_abs {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    d8I8Sector.ReGt (fun _ _ => 1) d8UnitDim 0 ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm d8I8Sector T ps k
  have h₀ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 9 * (f.2.2 : ℝ) := by
    exact_mod_cast (i8Bounds hp k).2.2.2.2.1
  have h₁ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 11 * (f.2.2 : ℝ) := by
    exact_mod_cast (i8Bounds hp k).2.2.2.2.2
  change 0 < (d8UnitBase (N := 5) f : ℝ) - (f.2.2 : ℝ) * ε.re
  by_cases hb : 0 ≤ (f.2.2 : ℝ)
  · nlinarith [mul_le_mul_of_nonneg_left hε.2.le hb]
  · nlinarith [mul_le_mul_of_nonpos_left hε.1.le (le_of_not_ge hb)]

theorem d8_i8_eq_val8_of_irr {ε : ℂ} (hε : |ε.re| < 1 / 2) (hd : TwoLoopSESector.Irr (4 - 2 * ε)) :
    d8UnitVal d8I8Sector ε = val8 (toVec 9 sdM8.1) (4 - 2 * ε) := by
  let n := toVec 9 sdM8.1
  have hn : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hlin : face8HasLinearTerms sdM8.1 = true := by decide +kernel
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 5 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 5 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I8Emb d8I8Emb_ne_last
  exact d8UnitVal_eq_val8_of_irr d8I8Sector d8I8Weight 2 (by decide)
    d8I8Emb σ hg n hn h8 d8I8Emb_label d8I8Label_active hsum hmax
    (fun x => (d8I8Poly_eval x).symm) d8I8Poly_pos (face8_linear_witness _ hlin _ d8I8Emb_label)
    (fun _ _ hp k => (i8Bounds hp k).1) hd (d8_i8_reGt hε)
    (d8Unit_regular_of_irr d8I8Sector (fun _ _ hp k => (i8Bounds hp k).2.2.2.1) hd)

theorem d8_i8_eq_val8 {ε : ℂ} (hε : |ε.re| < 1 / 2) (him : ε.im ≠ 0) :
    d8UnitVal d8I8Sector ε = val8 (toVec 9 sdM8.1) (4 - 2 * ε) :=
  d8_i8_eq_val8_of_irr hε (irr_dim him)

/-- The absolutely convergent I₈ value is its unsubtracted Schwinger integral. -/
theorem d8_i8_eq_schwinger {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    MeasureTheory.IntegrableOn ((d8BubbleFamily true).schwIntegrand (fun _ => 1) (d8UnitDim ε))
      (posOrthant 5) ∧
    d8UnitVal d8I8Sector ε = ∫ x in posOrthant 5,
      (d8BubbleFamily true).schwIntegrand (fun _ => 1) (d8UnitDim ε) x := by
  have ha : 0 < ((d8BubbleFamily true).projA (fun _ => 1) (d8UnitDim ε)).re := by
    rw [d8BubbleFamily_projA]
    norm_num [sub_re, mul_re]
    linarith [hε.1]
  have hb : 0 < ((d8BubbleFamily true).projB (fun _ => 1) (d8UnitDim ε)).re := by
    rw [d8BubbleFamily_projB]
    norm_num [sub_re, mul_re]
    linarith [hε.2]
  exact d8UnitVal_eq_schwinger d8I8Sector (d8BubbleFamily true) d8I8Family_lpPoly_eq
    (d8BubbleFamily_homogeneous true) (d8BubbleFamily_U_pos true)
    (d8BubbleFamily_F_pos true) rfl ha hb (i8_reGt_abs hε)

end QED.ThreeLoopD
