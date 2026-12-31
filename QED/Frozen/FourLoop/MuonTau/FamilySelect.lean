/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.FourLoop.IsSetIb
public import QED.Frozen.FourLoop.IsSetIIa
public import QED.Frozen.FourLoop.IsSetIIc
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.MuonTau.Family

@[expose] public section

open QED.WickModel (Contraction IsOnePI)

namespace QED.FourLoop.MuonTau

/-- The frozen selections, including the five open-line insertions in each group II
sum. Their level-two triples are fixed in `IsGroupLimit`. -/
def Family.select (G : Family) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  IsOnePI C ∧
    match G with
    | .Ia  => VPChain.IsVPChain 3 C
    | .Ib  => IsSetIb C g
    | .IIa => IsSetIIa C g ∨ IsLevelTwoInsertion C g
    | .IIc => IsSetIIc C g ∨ IsLevelTwoInsertion C g

end QED.FourLoop.MuonTau

end
