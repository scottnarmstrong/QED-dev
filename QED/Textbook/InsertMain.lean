/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLineDensity
public import QED.Textbook.InsertOrdinary
public import QED.Textbook.InsertContactSum
public import QED.Textbook.InsertBookkeeping
public import QED.Textbook.InsertPartition
public import QED.Textbook.InsertDerivative
public import QED.Textbook.InsertPathRouting

/-!
# Insertion of a zero-momentum photon in proper graphs
-/

@[expose] public section

open QED.WickModel QED.Graded QED.LeptonFamilies

namespace QED.Textbook.Insertion

variable {nf na : ℕ} {F : Type} [Fintype F] [DecidableEq F]

/-- The ordinary mark corresponds to its specified labelled subdivision and the
transported imaginary-energy contour, at arbitrary charge order. -/
theorem ordinary_density :
    OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na) := by
  intro N κ
  exact ordinary_density_correspondence

end QED.Textbook.Insertion

end
