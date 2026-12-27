/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3dBareVal
import all QED.ThreeLoopE.SetEF3dBareVal

/-!
# The family `f3d` with a massive photon

`hasVal_bareD`: the bare density of `f3d`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3d`, in the sector `9 + p`.
The bare density number 5 of `bareRho` is the same function.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3d Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_d : ∀ p : Fin 3,
    Fits (prob.sec (9 + p)).vars dLine dExt (f3dSplit9.g (Fin.castAdd 5 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3d` in the sector `9 + p`. -/
@[expose] def topD (p : Fin 3) : ℕ := (9 + p) * 16 ^ 9 + 0x688888777

theorem topD_sec : ∀ p : Fin 3, topD p / 16 ^ 9 = 9 + p := by decide +kernel

/-- The sector of the label `topD p` is the form of `f3d` with the massive photon `p`. -/
theorem sector_d {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (9 + p)) :
    (massForm dLine dExt (f3dSplit9.g (Fin.castAdd 5 p)) T).Valued f3dSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topD p) =
        (massForm dLine dExt (f3dSplit9.g (Fin.castAdd 5 p)) T).polyVal f3dSplit9.g d (-1)
          (toVec 9 dNuL) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_d p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topD p)
    (k := 9 + p) (topD_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topD 0) = toVec 9 dNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topD 1) = toVec 9 dNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topD 2) = toVec 9 dNuL := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3d` with the massive photon `p`. -/
@[expose] noncomputable def tgtD (p : Fin 3) : List Tgt :=
  massTgt (f3dSplit9.g (Fin.castAdd 5 p)) dNuL dLiftSign dLabels

/-- **The bare density of `f3d` with one massive photon.** -/
theorem hasVal_bareD {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (9 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 3 a)
      ((tgtD p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topD p)).sum := by
  obtain ⟨hv, hS⟩ := sector_d p hF
  have h1 := hasVal_massLabels (P := prob) (q := 5) f3dSplit9 f3d_gU
    f3d_gF (c := 4) (by decide) (by decide +kernel) (ν := dNu) (by decide)
    (νL := dNuL) (pow_castLE f3dSplit9 rfl (by decide))
    (labels := dLabels) (by decide +kernel) dLiftSign (f := dTerm .one d)
    (fun α hα => by
      have hp : mellinZeroExtend f3dSplit9.g α = dPad α := by
        rw [extend_castLE f3dSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact dTerm_one d hα) h0 p hv hS
  rw [show ∏ i, Complex.Gamma (dNu i) = 1 by simp [Fin.prod_univ_succ, dNu], one_mul] at h1
  exact h1

end QED.FourLoop.SetThree.Num

end
