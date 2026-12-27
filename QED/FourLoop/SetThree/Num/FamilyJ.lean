/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3jBareVal
import all QED.ThreeLoopE.SetEF3jBareVal

/-!
# The family `f3j` with a massive photon

`hasVal_bareJ`: the bare density of `f3j`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3j`, in the sector `21 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3j Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

/-- The coefficients of the loop momenta in the lines of `f3j`. -/
@[expose] def jLineZ : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The coefficients of the external momentum in the lines of `f3j`. -/
@[expose] def jExtZ : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

theorem fits_j : ∀ p : Fin 3,
    Fits (prob.sec (21 + p)).vars jLineZ jExtZ (f3jSplit9.g (Fin.castAdd 3 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3j` in the sector `21 + p`. -/
@[expose] def topJ (p : Fin 3) : ℕ := (21 + p) * 16 ^ 9 + 0x666899777

theorem topJ_sec : ∀ p : Fin 3, topJ p / 16 ^ 9 = 21 + p := by decide +kernel

/-- The sector of the label `topJ p` is the form of `f3j` with the massive photon `p`. -/
theorem sector_j {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (21 + p)) :
    (massForm jLineZ jExtZ (f3jSplit9.g (Fin.castAdd 3 p)) T).Valued f3jSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topJ p) =
        (massForm jLineZ jExtZ (f3jSplit9.g (Fin.castAdd 3 p)) T).polyVal f3jSplit9.g d (-1)
          (toVec 9 [1, 1, 1, 3, 3, 2, 0, 0, 0]) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_j p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topJ p)
    (k := 21 + p) (topJ_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topJ 0) = toVec 9 [1, 1, 1, 3, 3, 2, 0, 0, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topJ 1) = toVec 9 [1, 1, 1, 3, 3, 2, 0, 0, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topJ 2) = toVec 9 [1, 1, 1, 3, 3, 2, 0, 0, 0] := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3j` with the massive photon `p`. -/
@[expose] noncomputable def tgtJ (p : Fin 3) : List Tgt :=
  massTgt (f3jSplit9.g (Fin.castAdd 3 p)) [1, 1, 1, 3, 3, 2, 0, 0, 0] jLiftSign SetECert.f3jTarget

/-- **The bare density of `f3j` with one massive photon.** -/
theorem hasVal_bareJ {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (21 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 9 a)
      ((tgtJ p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topJ p)).sum := by
  obtain ⟨hv, hS⟩ := sector_j p hF
  have h1 := hasVal_massLabels (P := prob) (q := 3) f3jSplit9 f3j_gU
    f3j_gF (c := 2) (by decide) (by decide +kernel) (ν := jNu) (by decide)
    (νL := [1, 1, 1, 3, 3, 2, 0, 0, 0]) (pow_castLE f3jSplit9 rfl (by decide))
    (labels := SetECert.f3jTarget) (by decide +kernel) jLiftSign (f := jBare d)
    (fun α hα => by
      have hp : mellinZeroExtend f3jSplit9.g α = jExtend α := by
        rw [extend_castLE f3jSplit9 rfl]; funext b; fin_cases b <;> rfl
      have hk (t : List ℤ) : gPow [1, 1, 1, 3, 3, 2, 0, 0, 0] t = jLiftPow t := by
        funext i; fin_cases i <;> rfl
      have hu : jExtend α ∈ jDom := (jU_pos hα).trans_eq (jU9_extend α).symm
      rw [hp, gGauss_eq_jGauss, jBare, ← jLiftNum_eq_jMean _ hα, jLiftNum]
      simp only [hk, jInsPow_eq _ _ hu]
      rw [mul_assoc (∏ i, _), show jGauss d (jExtend α) = (jU α : ℂ) ^ (-(d : ℂ) / 2) *
        (Real.exp (-(jF α / jU α)) : ℂ) by rw [jGauss, jU9_extend, jF9_extend]]) h0 p hv hS
  have h2 : ∏ i, Complex.Gamma (jNu i) = 4 := by
    simp [Fin.prod_univ_succ, jNu, Nat.factorial]; norm_num
  have h3 := h1.const_mul (1 / 4)
  rw [h2, ← mul_assoc, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_mul] at h3
  refine h3.congr fun a _ => ?_
  change _ = _ * (1 / 4 * ∫ y in orth (Fin 3), jBare d (Fin.append a y))
  ring

end QED.FourLoop.SetThree.Num

end
