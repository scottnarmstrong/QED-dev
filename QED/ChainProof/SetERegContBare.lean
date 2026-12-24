/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
import QED.ChainProof.SetERegCont
import QED.ThreeLoopE.SetEInsPerm
import QED.ThreeLoopE.SetEF3jLift
import QED.ThreeLoopE.SetEF3jLiftSmooth
import Mathlib.Tactic.FinCases

/-!
# The bare part of `B_d` is continuous at `d = 4`

* `tendsto_bareRho`: at fixed positive photon parameters each of the ten bare densities `bareRho`,
  integrated over the electron parameters, is continuous at `d = 4`.
* `tendsto_bareRho_irrNearNeg`: the same for `d = 4 - 2 ε` along `irrNearNeg`.
* `tendsto_crossB`: the field `cont` of `CrossDominated`, if the counterterm density `ct` satisfies
  the same pointwise limit. **Conditional** on that limit.
-/

public section

open Complex Filter Topology
open QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetEThree
open scoped ContDiff

namespace QED.ChainProof.SetECrossDom

/-! ### The numerator of f3j -/

private theorem rc_contDiffOn_jGauss (d : ℂ) : ContDiffOn ℝ ∞ (jGauss d) jDom := by
  have hU := contDiff_jU9.contDiffOn (s := jDom)
  have h0 : ∀ β ∈ jDom, jU9 β ≠ 0 := fun β hβ => ne_of_gt hβ
  have hF : ContDiffOn ℝ ∞ jF9 jDom := by
    have hN (i j k : Fin 6) := (((contDiff_jAdj i).mul (contDiff_jb 0)).add
      ((contDiff_jAdj j).mul (contDiff_jb 1))).add ((contDiff_jAdj k).mul (contDiff_jb 2))
    rw [show jF9 = _ from funext jF9_eq]
    refine (ContDiff.sum fun a _ => (contDiff_jb a).mul ?_).contDiffOn
    fin_cases a
    exacts [hN 0 1 2, hN 1 3 4, hN 2 4 5]
  have hof : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := ofRealCLM.contDiff
  refine (((hof.comp_contDiffOn (hU.log h0)).mul (contDiffOn_const (c := -d / 2))).cexp.mul
    (hof.comp_contDiffOn (hF.div hU h0).neg.exp)).congr fun β hβ => ?_
  rw [jGauss, cpow_def_of_ne_zero (ofReal_ne_zero.2 (h0 β hβ)), ← ofReal_log (le_of_lt hβ)]
  rfl

private theorem rc_jGauss (d : ℂ) : gGauss jLineZ jExtZ d = jGauss d := by
  rw [← gGauss_f3j, gGauss_of_lines 9 (L := jLineZ) (e := jExtZ) (by decide) (by decide)]

/-- The unsubtracted density of f3j as a polynomial in the means and covariances. -/
private theorem rc_jBare (d : ℂ) {α : Fin 6 → ℝ} (hα : ∀ i, 0 < α i) : jBare d α =
    (∏ i, (α i : ℂ) ^ (jNu i - 1)) * gGauss jLineZ jExtZ d (jExtend α) *
      MvPolynomial.aeval (gPt jLineZ jExtZ d (jExtend α))
        (SetECert.f3jTarget.map fun t => MvPolynomial.C (jLiftSign t.1) * gDim t.2 *
          gOpPow jLineZ jExtZ (jLiftPow t.1)).sum := by
  have hu : jExtend α ∈ jDom := (jU_pos hα).trans_eq (jU9_extend α).symm
  have hU : gU jLineZ = jU9 := by
    have hL : ∀ i a, (jLineZ i a : ℝ) = jLine i a := fun i a => by
      fin_cases i <;> fin_cases a <;> simp [jLineZ, jLine]
    have hM : gMat jLineZ = jMat := by funext β; simp only [gMat, jMat, hL]
    funext β
    rw [gU, hM, jU9]
  have hk (k : Fin 9 → ℕ) : jInsPow k (jGauss d) (jExtend α) = gInsPow k (jGauss d) (jExtend α) :=
    foldr_gIns_perm isOpen_jDom (rc_contDiffOn_jGauss d) k (l := [5, 4, 3, 2, 1, 0, 8, 7, 6])
      (l' := List.finRange 9) (by decide) hu
  rw [← gLift_eq d (by rw [hU]; exact hu), rc_jGauss, jBare, ← jLiftNum_eq_jMean _ hα, jLiftNum]
  simp only [hk]
  rw [mul_assoc (∏ i, _), show jGauss d (jExtend α) = (jU α : ℂ) ^ (-d / 2) *
    (Real.exp (-(jF α / jU α)) : ℂ) by rw [jGauss, jU9_extend, jF9_extend]]

/-! ### The ten densities -/

/-- **The bare densities are continuous at `d = 4`** at fixed positive photon parameters. -/
theorem tendsto_bareRho (f : Fin 10) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    Tendsto (fun d => bareRho d f a) (𝓝 4) (𝓝 (bareRho 4 f a)) := by
  have hA := tendsto_eInt (q := 5) (by decide) (L := aLine) (e := aExt) (by decide)
    (fun i => aNu i - 1) aNum (f := aTerm .one) (fun d α hα => by
      have e : extT α = aPad α := by funext i; fin_cases i <;> rfl
      rw [aTerm_one d hα, aLiftNum_eq d hα, e]) ha
  have hB := tendsto_eInt (q := 4) (by decide) (L := bLine) (e := bExt) (by decide)
    (fun i => bNu i - 1) bNum (f := bTerm .one false) (fun d α hα => by
      have e : extT α = bPad α := by funext i; fin_cases i <;> rfl
      rw [bTerm_one d hα, bBare, bLiftNum_eq d hα, e]; rfl) ha
  have hC := tendsto_eInt (q := 5) (by decide) (L := cLine) (e := cExt) (by decide)
    (fun i => cNu i - 1) cNum (f := cBare) (fun d α hα => by
      have e : extT α = cExtend α := by funext i; fin_cases i <;> rfl
      rw [e, gGauss_cExtend, gPt_cExtend, cBare, cMean, mul_assoc (∏ i, _)]) ha
  have hD := tendsto_eInt (q := 5) (by decide) (L := dLine) (e := dExt) (by decide)
    (fun i => dNu i - 1) dNum (f := dTerm .one) (fun d α hα => by
      have e : extT α = dPad α := by funext i; fin_cases i <;> rfl
      rw [dTerm_one d hα, dLiftNum_eq d hα, e]) ha
  have hG := tendsto_eInt (q := 4) (by decide) (L := fgLine) (e := fgExt) (by decide)
    (fun i => fgNu i - 1) fgNum (f := fgTerm .one) (fun d α hα => by
      have e : extT α = fgPad α := by funext i; fin_cases i <;> rfl
      rw [fgTerm_one d hα, fgLiftNum_eq d hα, e]) ha
  have hH := tendsto_eInt (q := 3) (by decide) (L := fhLine) (e := fhExt) (by decide)
    (fun i => fhNu i - 1) fhNum (f := fhBare) (fun d α hα => by
      have e : extT α = fhPad α := by funext i; fin_cases i <;> rfl
      rw [fhBare_eq d hα, fhLiftNum_eq d hα, e]) ha
  have hI := tendsto_eInt (q := 4) (by decide) (L := iLine) (e := iExt) (by decide)
    (fun i => iNu i - 1) iNum (f := iTerm .one false) (fun d α hα => by
      have e : extT α = iPad α := by funext i; fin_cases i <;> rfl
      rw [iTerm_one d hα, iLiftNum_eq d hα, e]) ha
  have hJ := tendsto_eInt (q := 3) (by decide) (L := jLineZ) (e := jExtZ) (by decide)
    (fun i => jNu i - 1) _ (f := jBare) (fun d α hα => by
      have e : extT α = jExtend α := by funext i; fin_cases i <;> rfl
      rw [rc_jBare d hα, e]) ha
  fin_cases f
  exacts [hA, hB.const_mul _, hC, hD, hB.const_mul _, hD, hG.const_mul _, hH.const_mul _,
    hI.const_mul _, hJ.const_mul _]

private theorem rc_dim_tendsto : Tendsto (fun ε : ℂ => 4 - 2 * ε) irrNearNeg (𝓝 4) := by
  have h : Tendsto (fun ε : ℂ => 4 - 2 * ε) (𝓝 0) (𝓝 (4 - 2 * 0)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
  rw [mul_zero, sub_zero] at h
  exact h.mono_left (irrNearNeg_le.trans nhdsWithin_le_nhds)

/-- **The bare densities tend to their values at `d = 4`** for `d = 4 - 2 ε` along `irrNearNeg`. -/
theorem tendsto_bareRho_irrNearNeg (f : Fin 10) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    Tendsto (fun ε : ℂ => bareRho (4 - 2 * ε) f a) irrNearNeg (𝓝 (bareRho 4 f a)) :=
  (tendsto_bareRho f ha).comp rc_dim_tendsto

/-- **The field `cont` of `CrossDominated`, conditional on the counterterm density**: `hct` is the
same limit for `ct`. -/
theorem tendsto_crossB {ct : ℂ → (Fin 3 → ℝ) → ℂ} (hct : ∀ a ∈ orth (Fin 3),
      Tendsto (fun ε : ℂ => ct (4 - 2 * ε) a) irrNearNeg (𝓝 (ct 4 a))) :
    ∀ a ∈ orth (Fin 3), Tendsto (fun ε : ℂ => crossB ct (4 - 2 * ε) a) irrNearNeg
      (𝓝 (crossB ct 4 a)) := fun a ha => by
  have hs : ∀ s : Equiv.Perm (Fin 3), a ∘ s ∈ orth (Fin 3) := fun s =>
    mem_orth.2 fun i => mem_orth.1 ha (s i)
  exact (tendsto_finsetSum _ fun s _ => (tendsto_finsetSum _ fun f _ =>
    tendsto_bareRho_irrNearNeg f (hs s)).add (hct _ (hs s))).const_mul _

end QED.ChainProof.SetECrossDom

end
