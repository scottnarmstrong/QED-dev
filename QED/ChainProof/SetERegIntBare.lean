/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
import QED.ChainProof.SetERegInt
import Mathlib.Tactic.FinCases

/-!
# The bare densities of set (e) are integrable against the regulator

`bareRegInt`: the hypothesis `BareRegInt` of `SetECrossDom.lean` holds for all parameters. At
`d = 4` the regulator times the unsubtracted density of each of the eight families f3a, f3b, f3c,
f3d, f3g, f3h, f3i and f3j is integrable jointly in the photon and electron parameters, for all
`0 < mγ < Λ` with `mγ < 2 m`.
-/

public section

open QED.WickModel (Params)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetEFixed QED.ChainProof.SetEThree

namespace QED.ChainProof.SetECrossDom

theorem famTable_f3c : FamTable 2 cNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3c : (labelsThree 2).all (labelOkT cNu) = true := by decide +kernel

/-- The density of the link of f3c in the parametrization common to all families. -/
theorem densThree_f3c_ext {α : Fin 8 → ℝ} (hα : α ∈ posT 8) :
    densThree 2 extT (wT cNu) (fun t => (sgT t : ℂ)) (kkT cNu)
      (gGauss (lineCo 2) (extCo 2) 4) α = 1 * cBare 4 α := by
  have e : extT α = cExtend α := by funext i; fin_cases i <;> rfl
  have ek : kkT cNu = cLiftPow := by funext t i; fin_cases i <;> rfl
  have ew : wT cNu α = cW α := by simp [wT, cW, facT, cNu, Fin.prod_univ_succ]
  rw [one_mul, ← densThree_f3c hα, densThree, densThree, e, ek, ew]
  rfl

variable (P₀ : Params)

theorem regInt_f3a : RegInt P₀ (aTerm .one 4) := fun _ _ h1 h2 h3 =>
  famTable_f3a.integrableOn_bare labelOk_f3a one_ne_zero (fun _ => densThree_f3a) P₀ h1 h2 h3

theorem regInt_f3b : RegInt P₀ (bTerm .one false 4) := fun _ _ h1 h2 h3 =>
  famTable_f3b.integrableOn_bare labelOk_f3b (r := 1 / 2) (by norm_num)
    (fun _ => densThree_f3b) P₀ h1 h2 h3

theorem regInt_f3c : RegInt P₀ (cBare 4) := fun _ _ h1 h2 h3 =>
  famTable_f3c.integrableOn_bare labelOk_f3c one_ne_zero (fun _ => densThree_f3c_ext) P₀ h1 h2 h3

theorem regInt_f3d : RegInt P₀ (dTerm .one 4) := fun _ _ h1 h2 h3 =>
  famTable_f3d.integrableOn_bare labelOk_f3d (r := 1) one_ne_zero
    (fun _ hα => by simpa using densThree_f3d hα) P₀ h1 h2 h3

theorem regInt_f3g : RegInt P₀ (fgTerm .one 4) := fun _ _ h1 h2 h3 =>
  famTable_f3g.integrableOn_bare labelOk_f3g (r := 1 / 2) (by norm_num)
    (fun _ => densThree_f3g) P₀ h1 h2 h3

theorem regInt_f3h : RegInt P₀ (fhBare 4) := fun _ _ h1 h2 h3 =>
  famTable_f3h.integrableOn_bare labelOk_f3h (r := 1 / 6) (by norm_num)
    (fun _ => densThree_f3h) P₀ h1 h2 h3

theorem regInt_f3i : RegInt P₀ (iTerm .one false 4) := fun _ _ h1 h2 h3 =>
  famTable_f3i.integrableOn_bare labelOk_f3i (r := 1 / 2) (by norm_num)
    (fun _ => densThree_f3i) P₀ h1 h2 h3

theorem regInt_f3j : RegInt P₀ (jBare 4) := fun _ _ h1 h2 h3 =>
  famTable_f3j.integrableOn_bare labelOk_f3j (r := 1 / 4) (by norm_num)
    (fun _ => densThree_f3j) P₀ h1 h2 h3

/-- **The bare densities at `d = 4` are integrable against the regulator**, jointly in the photon
and electron parameters. -/
theorem bareRegInt : BareRegInt P₀ where
  a := regInt_f3a P₀
  b := regInt_f3b P₀
  c := regInt_f3c P₀
  d := regInt_f3d P₀
  g := regInt_f3g P₀
  h := regInt_f3h P₀
  i := regInt_f3i P₀
  j := regInt_f3j P₀

end QED.ChainProof.SetECrossDom

end
