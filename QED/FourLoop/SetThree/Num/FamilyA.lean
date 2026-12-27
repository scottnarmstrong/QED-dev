/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3aBareVal
import all QED.ThreeLoopE.SetEF3aBareVal

/-!
# The family `f3a` with a massive photon

`hasVal_bareA`: the bare density of `f3a`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3a`, in the sector `0 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3a Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_a : ∀ p : Fin 3,
    Fits (prob.sec (0 + p)).vars aLine aExt (f3aSplit9.g (Fin.castAdd 5 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3a` in the sector `0 + p`. -/
@[expose] def topA (p : Fin 3) : ℕ := (0 + p) * 16 ^ 9 + 0x688888777

theorem topA_sec : ∀ p : Fin 3, topA p / 16 ^ 9 = 0 + p := by decide +kernel

/-- The sector of the label `topA p` is the form of `f3a` with the massive photon `p`. -/
theorem sector_a {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (0 + p)) :
    (massForm aLine aExt (f3aSplit9.g (Fin.castAdd 5 p)) T).Valued f3aSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topA p) =
        (massForm aLine aExt (f3aSplit9.g (Fin.castAdd 5 p)) T).polyVal f3aSplit9.g d (-1)
          (toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0]) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_a p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topA p)
    (k := 0 + p) (topA_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topA 0) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topA 1) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topA 2) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3a` with the massive photon `p`. -/
@[expose] noncomputable def tgtA (p : Fin 3) : List Tgt :=
  massTgt (f3aSplit9.g (Fin.castAdd 5 p)) [1, 1, 1, 2, 2, 2, 2, 2, 0] aLiftSign aLabels

/-- **The bare density of `f3a` with one massive photon.** -/
theorem hasVal_bareA {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (0 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 0 a)
      ((tgtA p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topA p)).sum := by
  obtain ⟨hv, hS⟩ := sector_a p hF
  have h1 := hasVal_massLabels (P := prob) (q := 5) f3aSplit9 f3a_gU
    f3a_gF (c := 4) (by decide) (by decide +kernel) (ν := aNu) (by decide)
    (νL := [1, 1, 1, 2, 2, 2, 2, 2, 0]) (pow_castLE f3aSplit9 rfl (by decide))
    (labels := aLabels) (by decide +kernel) aLiftSign (f := aTerm .one d)
    (fun α hα => by
      have hp : mellinZeroExtend f3aSplit9.g α = aPad α := by
        rw [extend_castLE f3aSplit9 rfl]; funext b; fin_cases b <;> rfl
      have hk (t : List ℤ) : gPow [1, 1, 1, 2, 2, 2, 2, 2, 0] t = aLiftPow t := by
        funext i; fin_cases i <;> rfl
      simp only [hp, hk]; exact aTerm_one d hα) h0 p hv hS
  rw [show ∏ i, Complex.Gamma (aNu i) = 1 by simp [Fin.prod_univ_succ, aNu], one_mul] at h1
  exact h1

end QED.FourLoop.SetThree.Num

end
