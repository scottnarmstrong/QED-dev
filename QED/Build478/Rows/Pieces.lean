/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Bridge
public import QED.Build478.Reorder

/-!
# Projections of stored cells and tile composition
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

noncomputable section

def getY (cs : List Cell) (i : ℕ) := (cs[i]?.map fun c => c.out).getD .one

def getTerm (ds : List Dot) (i : ℕ) (d : Term) := (ds[i]?.map Dot.dst).getD d

def dotSum (key : ℕ) (d : Den) (g : Grid) (xs : List (Num × Num)) : Dot :=
  let t : Dot := ⟨⟨key, .one, d⟩, g, xs⟩
  ⟨⟨key, repack g t.code, d⟩, g, xs⟩

def appendDots (a b : List Dot) := a ++ b
def appendMerges (a b : List Merge) := a ++ b

theorem combineParts (a b : List Part) (ha : doneParts a) (hb : doneParts b) :
    doneParts (a ++ b) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

def appendParts (a b : List Part) := a ++ b

end

end QED.FourLoop.GroupV.Path.FormC.Trace

end
