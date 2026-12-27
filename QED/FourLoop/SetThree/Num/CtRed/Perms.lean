/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Basic

/-!
# Equal labels of the two-loop factors
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

theorem pt1_00330 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC
  68719909222 68720093542) = 0 := eqC_zero (goodTwo h) ⟨1, 1, [(2, 2), (3, 4)], [[1, 0, 0], [1, 1,
  0], [0, 0, 1]], [[1, 0], [-1, 1]], (1, 1), ([[1, 0], [-1, 1]], [[1, 0], [0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

theorem pt1_00033 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC
  68720105062 68720093542) = 0 := eqC_zero (goodTwo h) ⟨1, 1, [(3, 2), (4, 4)], [[1, 1, 0], [0, 1,
  0], [0, 0, 1]], [[1, -1], [0, 1]], (1, 1), ([[1, -1], [0, 1]], [[1, 0], [0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

theorem pt1_30030 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC
  68719908457 68720092777) = 0 := eqC_zero (goodTwo h) ⟨1, 1, [(0, 0), (3, 4)], [[1, 0, 0], [1, 1,
  0], [0, 0, 1]], [[1, 0], [-1, 1]], (1, 1), ([[1, 0], [-1, 1]], [[1, 0], [0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

theorem pt1_10230 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC
  68719908967 68720093287) = 0 := eqC_zero (goodTwo h) ⟨1, 1, [(0, 0), (2, 2), (3, 4)], [[1, 0,
  0], [1, 1, 0], [0, 0, 1]], [[1, 0], [-1, 1]], (1, 1), ([[1, 0, 0], [-1, 0, 1]], [[1, 0, 0], [0,
  0, 1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

theorem pt0_00330 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC 432486
  616806) = 0 := eqC_zero (goodTwo h) ⟨0, 0, [(2, 2), (3, 4)], [[1, 0, 0], [1, 1, 0], [0, 0, 1]],
  [[1, 0], [-1, 1]], (1, 1), ([[1, 0], [-1, 1]], [[1, 0], [0, 1]])⟩ (by decide +kernel)
  (by decide) (by decide +kernel)

theorem pt6_0033 {d t : ℝ} (h : Gen d t) : cmbs (probTwo.value d t) (d : ℂ) (t : ℂ) (eqC
  412316899686 616806) = 0 := eqC_zero (goodTwo h) ⟨6, 0, [(2, 2), (3, 4)], [[1, 0, 0], [0, 1, 0],
  [0, 0, 1]], [[1, 0], [0, 1]], (1, 1), ([[1, 0], [0, 1]], [[1, 0], [0, 1]])⟩ (by decide +kernel)
  (by decide) (by decide +kernel)

/-- The product of two reduced massless one-loop factors, as a label of two loops. -/
def tads (l l' : LabList) : LabList :=
  l.flatMap fun u => l'.map fun v => (mulL u.1 v.1, [0, 0, 3, 0, 3])

/-- **The product of two massless one-loop factors.** -/
theorem tads_eq {d t : ℝ} (h : Gen d t) {q q' : List PolyXY} {p p' : PolyXY} {Y Z : ℂ}
    (hy : facs (d : ℂ) (t : ℂ) q * Y = LabList.val probOne d t 0 [(p, [0, 3])])
    (hz : facs (d : ℂ) (t : ℂ) q' * Z = LabList.val probOne d t 0 [(p', [0, 3])]) :
    facs (d : ℂ) (t : ℂ) (q ++ q') * (Y * Z) =
      LabList.val probTwo d t 0 (tads [(p, [0, 3])] [(p', [0, 3])]) := by
  have h1 := pt6_0033 h
  simp only [eqC, cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_nil, evL_fc] at h1
  have h2 := value_packLab_le (P := probTwo) (d := d) (t := t) (k := 6) (K := 4) rfl (by norm_num)
    (n := [0, 0, 3, 3]) rfl (by decide)
  have h3 := value_packLab_le (P := probTwo) (d := d) (t := t) (k := 0) (K := 5) rfl (by norm_num)
    (n := [0, 0, 3, 0, 3]) rfl (by decide)
  have h4 : packLab 6 [0, 0, 3, 3] = 412316899686 := by decide +kernel
  have h5 : packLab 0 [0, 0, 3, 0, 3] = 616806 := by decide +kernel
  rw [h4] at h2
  rw [h5] at h3
  have h6 := val_mul11 (l₁ := [(p, [0, 3])]) (l₂ := [(p', [0, 3])]) h.irr h.posT
  have h7 : prodLabs pat11 [(p, [0, 3])] [(p', [0, 3])] = [(mulL p p', [0, 0, 3, 3])] := rfl
  have h8 : tads [(p, [0, 3])] [(p', [0, 3])] = [(mulL p p', [0, 0, 3, 0, 3])] := rfl
  have h9 : LabList.val probTwo d t 6 [(mulL p p', [0, 0, 3, 3])] =
      evL (mulL p p') (d : ℂ) (t : ℂ) * probTwo.value d t 412316899686 := by
    rw [LabList.val_cons, LabList.val_nil, add_zero, h2]
  have h10 : LabList.val probTwo d t 0 [(mulL p p', [0, 0, 3, 0, 3])] =
      evL (mulL p p') (d : ℂ) (t : ℂ) * probTwo.value d t 616806 := by
    rw [LabList.val_cons, LabList.val_nil, add_zero, h3]
  rw [h7, h9] at h6
  rw [h8, h10, facs_append]
  push_cast at h1
  linear_combination (facs (d : ℂ) (t : ℂ) q' * Z) * hy +
    (LabList.val probOne d t 0 [(p, [0, 3])]) * hz + h6 +
      (evL (mulL p p') (d : ℂ) (t : ℂ)) * h1

end QED.FourLoop.SetThree.Num.CtRed
