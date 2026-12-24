/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCls

/-!
# Gate powers for the subtraction of the other block

The tables are generated; each entry gives the powers of the gates which are used for a monomial.
The checks are evaluated by the kernel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

/-- Gate powers at the corner `0`, shifted form (generated). -/
@[expose] def cTCS0 : Bool → Bool → List (List ℕ)
  | true, true =>
    [[12, 0, 0, 0, 21, 0, 21, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 0, 12, 0, 8], [28, 0, 0, 0, 20, 0, 36, 0, 8],
      [28, 0, 0, 0, 20, 0, 20, 16, 8]]
  | true, false =>
    [[12, 0, 0, 0, 21, 0, 21, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 0, 12, 0, 8], [28, 0, 0, 0, 20, 0, 36, 0, 8],
      [28, 0, 0, 0, 20, 0, 20, 16, 8]]
  | false, true =>
    [[12, 0, 0, 0, 21, 0, 21, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 0, 12, 0, 8], [28, 0, 0, 0, 20, 0, 36, 0, 8],
      [28, 0, 0, 0, 20, 0, 20, 16, 8]]
  | false, false =>
    [[12, 0, 0, 0, 21, 0, 21, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 0, 12, 0, 8], [28, 0, 0, 0, 20, 0, 36, 0, 8],
      [28, 0, 0, 0, 20, 0, 20, 16, 8]]

set_option maxRecDepth 4000 in
theorem cTCS0_ok : ∀ yl zl : Bool, ovChkS (ovGates ⟨0, yl, zl⟩ ([ovGateWT]))
    (cTCS0 yl zl) (ovProbs 0 (ovAdd ovBase ovWy) (cLead 0) [ovZ]) = true := by
  decide +kernel

/-- Gate powers at the corner `1`, shifted form (generated). -/
@[expose] def cTCS1 : Bool → Bool → List (List ℕ)
  | true, true =>
    [[12, 0, 0, 0, 21, 12, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 4, 8, 0, 8], [28, 0, 0, 0, 20, 28, 8, 0, 8],
      [28, 0, 0, 0, 44, 4, 8, 0, 8]]
  | true, false =>
    [[12, 0, 0, 0, 21, 12, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 4, 8, 0, 8], [28, 0, 0, 0, 20, 28, 8, 0, 8],
      [28, 0, 0, 0, 44, 4, 8, 0, 8]]
  | false, true =>
    [[12, 0, 0, 0, 21, 12, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 4, 8, 0, 8], [28, 0, 0, 0, 20, 28, 8, 0, 8],
      [28, 0, 0, 0, 44, 4, 8, 0, 8]]
  | false, false =>
    [[12, 0, 0, 0, 21, 12, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 4, 8, 0, 8], [28, 0, 0, 0, 20, 28, 8, 0, 8],
      [28, 0, 0, 0, 44, 4, 8, 0, 8]]

set_option maxRecDepth 4000 in
theorem cTCS1_ok : ∀ yl zl : Bool, ovChkS (ovGates ⟨1, yl, zl⟩ ([ovGateWT]))
    (cTCS1 yl zl) (ovProbs 1 (ovAdd ovBase ovWy) (cLead 1) [ovZ]) = true := by
  decide +kernel

/-- Gate powers at the corner `2`, shifted form (generated). -/
@[expose] def cTCS2 : Bool → Bool → List (List ℕ)
  | true, true =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 24, 12, 8, 0, 8], [16, 0, 0, 0, 36, 12, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 20, 12, 8], [16, 0, 0, 0, 12, 0, 20, 24, 8]]
  | true, false =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 24, 12, 8, 0, 8], [16, 0, 0, 0, 36, 12, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 20, 12, 8], [16, 0, 0, 0, 12, 0, 20, 24, 8]]
  | false, true =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 24, 12, 8, 0, 8], [16, 0, 0, 0, 36, 12, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 20, 12, 8], [16, 0, 0, 0, 12, 0, 20, 24, 8]]
  | false, false =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 24, 12, 8, 0, 8], [16, 0, 0, 0, 36, 12, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 20, 12, 8], [16, 0, 0, 0, 12, 0, 20, 24, 8]]

set_option maxRecDepth 4000 in
theorem cTCS2_ok : ∀ yl zl : Bool, ovChkS (ovGates ⟨2, yl, zl⟩ ([ovGateWT]))
    (cTCS2 yl zl) (ovProbs 2 (ovAdd ovBase ovWy) (cLead 2) [ovZ]) = true := by
  decide +kernel

/-- Gate powers at the corner `3`, shifted form (generated). -/
@[expose] def cTCS3 : Bool → Bool → List (List ℕ)
  | true, true =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 16, 8, 0, 8], [16, 0, 0, 0, 20, 28, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 24, 8, 8], [16, 0, 0, 0, 12, 0, 36, 8, 8]]
  | true, false =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 16, 8, 0, 8], [16, 0, 0, 0, 20, 28, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 24, 8, 8], [16, 0, 0, 0, 12, 0, 36, 8, 8]]
  | false, true =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 16, 8, 0, 8], [16, 0, 0, 0, 20, 28, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 24, 8, 8], [16, 0, 0, 0, 12, 0, 36, 8, 8]]
  | false, false =>
    [[0, 0, 0, 0, 21, 0, 9, 0, 9], [0, 0, 0, 0, 0, 0, 8, 0, 8], [0, 0, 0, 0, 12, 0, 8, 0, 8],
      [4, 0, 0, 0, 20, 16, 8, 0, 8], [16, 0, 0, 0, 20, 28, 8, 0, 8],
      [4, 0, 0, 0, 12, 0, 24, 8, 8], [16, 0, 0, 0, 12, 0, 36, 8, 8]]

set_option maxRecDepth 4000 in
theorem cTCS3_ok : ∀ yl zl : Bool, ovChkS (ovGates ⟨3, yl, zl⟩ ([ovGateWT]))
    (cTCS3 yl zl) (ovProbs 3 (ovAdd ovBase ovWy) (cLead 3) [ovZ]) = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
