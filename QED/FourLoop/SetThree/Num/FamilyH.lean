/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3hBareVal

/-!
# The family `f3h` with a massive photon

`hasVal_bareH`: the bare density of `f3h`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3h`, in the sector `15 + p`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.SetEF3h Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

theorem fits_h : ∀ p : Fin 3,
    Fits (prob.sec (15 + p)).vars fhLine fhExt (f3hSplit9.g (Fin.castAdd 3 p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers `fhNuL` in the sector `15 + p`. -/
@[expose] def topH (p : Fin 3) : ℕ := (15 + p) * 16 ^ 9 + 0x66688A777

theorem topH_sec : ∀ p : Fin 3, topH p / 16 ^ 9 = 15 + p := by decide +kernel

/-- The sector of the label `topH p` is the form of `f3h` with the massive photon `p`. -/
theorem sector_h {d T : ℝ} (p : Fin 3) (hF : prob.Fine d T (15 + p)) :
    (massForm fhLine fhExt (f3hSplit9.g (Fin.castAdd 3 p)) T).Valued f3hSplit9.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (topH p) =
        (massForm fhLine fhExt (f3hSplit9.g (Fin.castAdd 3 p)) T).polyVal f3hSplit9.g d (-1)
          (toVec 9 fhNuL) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_h p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := topH p)
    (k := 15 + p) (topH_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topH 0) = toVec 9 fhNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topH 1) = toVec 9 fhNuL := by decide +kernel
    rw [← h4]
    rfl
  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (topH 2) = toVec 9 fhNuL := by decide +kernel
    rw [← h4]
    rfl

/-- The labels of `f3h` with the massive photon `p`. -/
@[expose] noncomputable def tgtH (p : Fin 3) : List Tgt :=
  massTgt (f3hSplit9.g (Fin.castAdd 3 p)) fhNuL fhLiftSign fhLabels

/-- **The bare density of `f3h` with one massive photon.** -/
theorem hasVal_bareH {d T : ℝ} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T (15 + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d 7 a)
      ((tgtH p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topH p)).sum := by
  obtain ⟨hv, hS⟩ := sector_h p hF
  have h1 := (hasVal_massLabels (P := prob) (q := 3) f3hSplit9 f3h_gU f3h_gF two_pos f3h_fixOk
    (ν := fhNu) (by decide) (νL := fhNuL) (pow_castLE f3hSplit9 rfl (by decide))
    (labels := fhLabels) (by decide +kernel) fhLiftSign (f := fhBare d) (fun α hα => by
      have hp : mellinZeroExtend f3hSplit9.g α = fhPad α := by
        rw [extend_castLE f3hSplit9 rfl]; funext b; fin_cases b <;> rfl
      simp only [hp]; exact fhBare_eq d hα) h0 p hv hS).const_mul (1 / 6)
  have h2 : ∏ i, Complex.Gamma (fhNu i) = 6 := by
    simp [Fin.prod_univ_succ, fhNu, Nat.factorial]
  rw [h2, ← mul_assoc, show (1 / 6 : ℂ) * 6 = 1 by norm_num, one_mul] at h1
  refine h1.congr fun a _ => ?_
  change _ = _ * (1 / 6 * ∫ y in orth (Fin 3), fhBare d (Fin.append a y))
  ring

end QED.FourLoop.SetThree.Num

end
