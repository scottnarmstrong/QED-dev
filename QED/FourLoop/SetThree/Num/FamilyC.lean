/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3cBareVal
import all QED.ThreeLoopE.SetEF3cBareVal

/-!
# The family `f3c` with a massive photon

`hasVal_bareC`: the bare density of `f3c`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3c`, in the sector `6 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3c Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_c : ∀ p : Fin 3,
    Fits (prob.sec (6 + p)).vars cLine cExt (f3cSplit9.g (Fin.castAdd 5 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3c` in the sector `6 + p`. -/
@[expose] def topC (p : Fin 3) : ℕ := (6 + p) * 16 ^ 9 + 0x688888777

theorem topC_sec : ∀ p : Fin 3, topC p / 16 ^ 9 = 6 + p := by decide +kernel

/-- The sector of the label `topC p` is the form of `f3c` with the massive photon `p`. -/
theorem sector_c {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (6 + p)) :
    (massForm cLine cExt (f3cSplit9.g (Fin.castAdd 5 p)) T).Valued f3cSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topC p) =
        (massForm cLine cExt (f3cSplit9.g (Fin.castAdd 5 p)) T).polyVal f3cSplit9.g d (-1)
          (toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0]) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_c p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topC p)
    (k := 6 + p) (topC_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topC 0) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topC 1) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topC 2) = toVec 9 [1, 1, 1, 2, 2, 2, 2, 2, 0] := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3c` with the massive photon `p`. -/
@[expose] noncomputable def tgtC (p : Fin 3) : List Tgt :=
  massTgt (f3cSplit9.g (Fin.castAdd 5 p)) [1, 1, 1, 2, 2, 2, 2, 2, 0] cLiftSign cLabels

/-- **The bare density of `f3c` with one massive photon.** -/
theorem hasVal_bareC {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (6 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 2 a)
      ((tgtC p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topC p)).sum := by
  obtain ⟨hv, hS⟩ := sector_c p hF
  have h1 := hasVal_massLabels (P := prob) (q := 5) f3cSplit9 f3c_gU
    f3c_gF (by decide) fix_ok (ν := cNu) (by decide) pow_ok labels_ok cLiftSign (f := cBare d)
    (fun α hα => (extend_eq α).symm ▸ cBare_eq d hα) h0 p hv hS
  rw [show ∏ i, Complex.Gamma (cNu i) = 1 by simp [Fin.prod_univ_succ, cNu], one_mul] at h1
  exact h1

end QED.FourLoop.SetThree.Num

end
