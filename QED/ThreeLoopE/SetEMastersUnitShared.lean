/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalShared
public import QED.DimReg.LineFaceBasis
public import QED.ThreeLoopD.SetDCertFullTarget1
public import QED.ThreeLoopD.SetDCertI3Target0
import QED.ThreeLoopD.SetDMastersD8I2
import QED.ThreeLoopD.SetDMastersD8I5
import QED.ThreeLoopD.SetDMastersD8I8
import QED.ThreeLoopD.SetDMastersD8I9
import QED.ThreeLoopD.SetDMastersD8I15
import QED.ThreeLoopD.SetDMastersI3IdentifyI3
import QED.ThreeLoopD.SetDMastersI3IdentifyI13

/-!
# The masters `I₂, I₃, I₅, I₈, I₉, I₁₃, I₁₅` as unit values

Each of these masters is known as the value of the set (d) family at a label with unit powers.
Hence it is every unit value (`F3cIsUnitValue`) whose polynomial is that of the face `setEIkEmb` of
the set (d) family, at irrational dimensions near four.
-/

@[expose] public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ThreeLoopD.SetDCertFull (face8HasLinearTerms)

namespace QED.ThreeLoopE

/-- The polynomial of a face of the set (d) family. -/
noncomputable def setDFacePoly {M : ℕ} (g : Fin M ↪ Fin 9) (x : Fin M → ℝ) : ℝ :=
  lpPolyLit.eval (mellinZeroExtend g x)

private theorem unit_eq_val8 {M : ℕ} {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ}
    (m : List ℤ) (g : Fin M ↪ Fin 9) (hv : F3cIsUnitValue (setDFacePoly g) I n ε)
    (hd : Irr (4 - 2 * ε)) (hg : ∀ i, g i ≠ 8)
    (ha : ∀ j : Fin 9, (j : ℕ) ∈ lineFaceActive 9 m ↔ j ∈ Set.range g)
    (h1 : (∀ i, toVec 9 m (g i) = 1) ∧ (∀ i, 0 ≤ toVec 9 m i) ∧ ∀ i, max 1 (toVec 9 m i) = 1)
    (hsum : ∑ i, toVec 9 m i = M) (hlin : face8HasLinearTerms m = true) (B : List (ℕ × List ℤ))
    (hB : lineFaceBasisOk 9 lpPolyLit (lineFaceActive 9 m) B = true) :
    setDVal8Normalized m ε = f3cNormalized I n ε := by
  refine (hv.eq_val8Normalized_of_irr hd m g hg (fun j => ?_) h1.1 h1.2.1 h1.2.2 hsum hlin
    (fun x => by rw [lpPoly_eq_lit]; rfl) (lineFaceBasis_eval_pos hB g ha)).symm
  rw [← ha]
  simp only [lineFaceActive, List.mem_filter, List.mem_range, j.isLt, true_and, decide_eq_true_eq]
  rfl

private theorem near_zero : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), |ε.re| < 1 / 40 := by
  filter_upwards [nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40))] with ε hε
  exact (abs_re_le_norm ε).trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hε)

variable {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ}

/-- The lines of `I₂` in the set (d) family. -/
def setEI2Emb : Fin 6 ↪ Fin 9 := ⟨![1, 2, 3, 5, 6, 7], by decide⟩

/-- **I₂** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI2_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI2Emb) I n ε → setDMasterI2 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI2_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertFull.sdM2.1 setEI2Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(3, [0, -1, -1, -1, 0, -1, -1, -1, 0]), (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (5, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (6, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (28, [0, 0, 0, 1, 0, 0, 0, 0, 0]), (59, [0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (85, [0, 1, 0, 0, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₃` in the set (d) family. -/
def setEI3Emb : Fin 6 ↪ Fin 9 := ⟨![0, 2, 3, 4, 6, 7], by decide⟩

/-- **I₃** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI3_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI3Emb) I n ε → setDMasterI3 ε = f3cNormalized I n ε := by
  filter_upwards [near_zero] with ε he hd hv
  exact setDMasterI3_eq_val8Normalized_of_irr he hd
    |>.trans (unit_eq_val8 SetDCertI3.sdM3.1 setEI3Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(8, [-1, 0, 0, -1, 0, 0, -1, -1, 0]), (10, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (12, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (22, [0, 0, -1, 0, -1, 0, 0, 0, 0]),
     (36, [0, 0, 0, 1, 1, 0, 0, 0, 0]), (67, [0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (149, [1, 0, 0, 0, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₅` in the set (d) family. -/
def setEI5Emb : Fin 6 ↪ Fin 9 := ⟨![1, 2, 3, 4, 5, 6], by decide⟩

/-- **I₅** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI5_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI5Emb) I n ε → setDMasterI5 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI5_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertFull.sdM5.1 setEI5Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13, [0, -1, 0, -1, 0, -1, -1, 0, 0]), (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (16, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (40, [0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (84, [0, 0, -1, 0, -1, 0, 0, 0, 0]), (99, [0, 1, 0, 0, 1, 0, 0, 0, 0]),
     (133, [0, 0, 1, 0, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₈` in the set (d) family. -/
def setEI8Emb : Fin 5 ↪ Fin 9 := ⟨![3, 4, 5, 6, 7], by decide⟩

/-- **I₈** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI8_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI8Emb) I n ε → setDMasterI8 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI8_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertFull.sdM8.1 setEI8Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(3, [0, 0, 0, -1, -1, -1, -1, -1, 0]), (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (5, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (6, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (14, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (28, [0, 0, 0, 1, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₉` in the set (d) family. -/
def setEI9Emb : Fin 5 ↪ Fin 9 := ⟨![1, 2, 3, 5, 6], by decide⟩

/-- **I₉** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI9_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI9Emb) I n ε → setDMasterI9 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI9_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertFull.sdM9.1 setEI9Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(58, [0, -1, 0, -1, 0, -1, -1, 0, 0]), (60, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (61, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (71, [0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (84, [0, 0, -1, 0, 0, 0, 0, 0, 0]), (133, [0, 1, 1, 0, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₁₃` in the set (d) family. -/
def setEI13Emb : Fin 4 ↪ Fin 9 := ⟨![3, 4, 6, 7], by decide⟩

/-- **I₁₃** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI13_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI13Emb) I n ε → setDMasterI13 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI13_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertI3.sdM13.1 setEI13Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(8, [0, 0, 0, -1, -1, 0, -1, -1, 0]), (10, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (12, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (18, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (36, [0, 0, 0, 1, 0, 0, 0, 0, 0])] (by decide +kernel))

/-- The lines of `I₁₅` in the set (d) family. -/
def setEI15Emb : Fin 4 ↪ Fin 9 := ⟨![3, 4, 5, 6], by decide⟩

/-- **I₁₅** is every unit value with its polynomial, at irrational dimensions near four. -/
theorem setDMasterI15_eq_f3cNormalized_of_irr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    F3cIsUnitValue (setDFacePoly setEI15Emb) I n ε → setDMasterI15 ε = f3cNormalized I n ε := by
  filter_upwards [setDMasterI15_eq_val8Normalized_of_irr] with ε he hd hv
  exact he hd
    |>.trans (unit_eq_val8 SetDCertFull.sdM15.1 setEI15Emb hv hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13, [0, 0, 0, -1, -1, -1, -1, 0, 0]), (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (16, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (19, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (40, [0, 0, 0, 1, 0, 0, 0, 0, 0])] (by decide +kernel))

end QED.ThreeLoopE
