/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtLineTwoCov
public import QED.ChainProof.SetECtLineOneCov

/-!
# The vertex of a family is a covariant family if its five diagrams are

`covFamily_famVertex_of_diagrams`: for each of the ten families, at fixed `m_γ, Λ > 0`. All
counterterm graphs are covariant families without further input: `covFamily_famVertex_of_parts`
with `covFamily_seTwoF` and `covFamily_seOneFF`.
-/

public section

open QED.WickModel (Params)

namespace QED.ChainProof.SetEFixed

open QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli QED.ChainProof.SetESplit
open QED.ChainProof.SetECtLine

/-- **The vertex of a family is a covariant family** if its five diagrams are (conditional on the
five diagrams only). -/
theorem covFamily_famVertex_of_diagrams (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine)
    (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (x : InnerSplit) (f : Fin 10)
    (hD : ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seDiag f j) 0)) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => famVertex { P with ε := ε } Φ D x f) :=
  covFamily_famVertex_of_parts P Φ D hM hmγ hΛ x f hD
    (fun s j l _ => covFamily_seTwoF P Φ D hM hmγ hΛ s j l)
    fun m _ => covFamily_seOneFF P Φ D hM hmγ hΛ m

end QED.ChainProof.SetEFixed

end
