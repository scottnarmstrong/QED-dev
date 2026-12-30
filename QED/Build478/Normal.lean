/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastBridge

/-! # Normalize shared grid arguments before traversing the column -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three

noncomputable section

def normOut (t : Table) (K : Den) (xs : Strip) (o : Out) : Bool :=
  let f := field t o.col
  let d := o.dest t K
  let g := short f.g o.q
  Nat.blt 0 o.col && Nat.ble o.q f.g.q && safe d.key && d.den.good bank &&
    Nat.ble (5 + d.den.pole) o.q && o.ps.agree xs o.col f &&
    g.equal ⟨Grid.rec (fun w n q => o.ps.dot xs ⟨w, n, q⟩) f.g,
      o.ps.count * magnitude o.q f, span f, true⟩ (d.num.read g)

def normList (t : Table) (K : Den) (xs : Strip) (os : List Out) : Bool :=
  List.rec true (fun o _ b => normOut t K xs o && b) os

theorem normOut_eq (t : Table) (K : Den) (xs : Strip) (o : Out) :
    normOut t K xs o = o.test bank t K xs := by
  unfold normOut Out.test
  cases (field t o.col).g
  rfl

theorem normalized (t : Table) (K : Den) (xs : Strip) (os : List Out)
    (h : normList t K xs os = true) : validCols t K xs os := by
  unfold validCols allOK
  simpa only [normList, normOut_eq] using h

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
