/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.RowEngine
public import QED.Build478.Reorder

/-! # Reuse a sector's exact known values at all its lane occurrences -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open Trace (Index)
open Trace.FastC (Lane Slot Strip)

noncomputable section

/-- The index contains exactly the key and lower slots required by each stored value. -/
structure NeedBank (A : Bank) where
  index : Index (Nat × List Slot)
  known : ∀ t ∈ index.flat, Known A t.1 (t.2.map Slot.src)

/-- Store one checked lower value. -/
def NeedBank.one {A : Bank} (k : Nat) (ss : List Slot) (h : Known A k (ss.map Slot.src)) :
    NeedBank A where
  index := .leaf [(k, ss)]
  known t ht := by
    rcases List.mem_singleton.mp ht with rfl
    exact h

/-- Join checked lower values while preserving their index order. -/
def NeedBank.join {A : Bank} (a b : NeedBank A) : NeedBank A where
  index := .join a.index b.index
  known t ht := by
    rcases List.mem_append.mp ht with hl | hr
    · exact a.known t hl
    · exact b.known t hr

/-- Read the key and original lower slots of a lane. -/
def laneNeed (l : Lane) : Nat × List Slot := (l.a.src.key, l.slots)

/-- Checked positions supplying every lane's key and slots discharge the strip requirements. -/
theorem NeedBank.requires {A : Bank} (b : NeedBank A) (xs : Strip) (indices : List Nat)
    (check : indices.map b.index.atPos = xs.map fun l => some (laneNeed l)) :
    Trace.RowGen.requires A xs := by
  intro lane mem
  have h : some (laneNeed lane) ∈ indices.map b.index.atPos := by
    rw [check]
    exact List.mem_map_of_mem (f := fun l => some (laneNeed l)) mem
  obtain ⟨i, _, hi⟩ := List.mem_map.mp h
  rw [Index.position] at hi
  exact b.known (laneNeed lane) (List.mem_of_getElem? hi)

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
