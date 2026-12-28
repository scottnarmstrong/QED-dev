/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelConv
public import QED.FourLoop.LoopB.NumberJoin

/-!
# Certificates in pieces whose labels converge at `d = 4`

* `Pieces.GoodConv`: the checks of a certificate in pieces, if all labels that are left converge at
  `d = 4`. The order condition is only `ρ < E`, so `E = 1` is possible;
* `Pieces.GoodConv.ok`: they give the conditions `Cert.OkConv`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (convLab sys labsOk)

/-- **The checks of a certificate in pieces whose labels converge.** -/
structure Pieces.GoodConv {N : ℕ} (C : Pieces N) (S : Fin N → Side) : Prop where
  reduces : ReducesIn C.P (sys C.tab) (fun L => convLab L = true) (C.cert S).blocks C.m
  home : ∀ j, C.home j < C.m
  labs : ∀ i < C.m, labsOk ((C.cert S).blocks i) = true
  low : C.P.low C.ρ C.g₀ = true
  order : C.ρ < C.P.E

/-- The certificate satisfies `Cert.OkConv` for the combination `b` of all pieces. -/
theorem Pieces.GoodConv.ok {N : ℕ} {C : Pieces N} {S : Fin N → Side} (h : C.GoodConv S) {b : Side}
    (hb : ((List.range C.m).flatMap C.bp).Perm b) : (C.cert S).OkConv S b 0 where
  checks := h.reduces
  splitB := hb
  splitS j := .of_eq (flatMap_ite _ _ _ (h.home j))
  labs := h.labs
  low := h.low
  order := h.order

end QED.FourLoop.LoopB.NumberB
