/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetALinkIntVTerm
public import QED.ChainProof.SetDLinkReps

/-!
# Set (d) line classes and minimal exponents

A script enumerated the routing in `QED/GradedProof/X0LoopCoeff.lean` for the six photon
pairings in `QED/ChainProof/SetDLinkReps.lean`. It grouped rows up to sign, enumerated
the numerator subsets and denominator bumps of `PatOK3` in
`QED/ChainProof/SetALinkIntVTerm.lean`, and retained the componentwise minimal merged
exponents. All six pairings give the same minimal vectors in this class order.
-/

@[expose] public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.ChainProof.SetALinkV

/-- The six line-class rows, up to sign, for each representative. -/
def rowsSD : Fin 6 → Fin 6 → Fin 3 → ℤ :=
  ![![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![-1, 0, 1], ![0, -1, 1], ![-1, 1, 0]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![-1, 0, 1], ![-1, 1, 1], ![-1, 1, 0]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![-1, 1, -1], ![0, -1, 1], ![-1, 1, 0]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![0, -1, -1], ![-1, 1, 1], ![-1, 1, 0]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![-1, 1, -1], ![-1, 0, -1], ![-1, 1, 0]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
      ![0, -1, -1], ![-1, 0, -1], ![-1, 1, 0]]]

/-- The class of a line of a set (d) representative. -/
def clsSD (i : Fin 6) (l : Line (repSD i)) : Fin 6 :=
  match l.label with
  | 1 | 11 => 1
  | 3 | 6 => 2
  | 4 => 3
  | 5 => 4
  | 9 => 5
  | _ => 0

/-- The common minimal merged exponent vectors. -/
def esSD : List (Fin 6 → ℕ) :=
  [![5, 5, 2, 1, 5, 4],
    ![5, 5, 2, 2, 4, 4],
    ![5, 5, 2, 3, 3, 4],
    ![5, 5, 2, 4, 2, 4],
    ![5, 5, 2, 5, 1, 4],
    ![5, 5, 3, 1, 4, 4],
    ![5, 5, 3, 2, 3, 4],
    ![5, 5, 3, 3, 2, 4],
    ![5, 5, 3, 4, 1, 4],
    ![5, 5, 4, 1, 3, 4],
    ![5, 5, 4, 2, 2, 4],
    ![5, 5, 4, 3, 1, 4],
    ![5, 5, 5, 1, 2, 4],
    ![5, 5, 5, 2, 1, 4],
    ![5, 5, 6, 1, 1, 4]]

end QED.ChainProof.SetDLink

end
