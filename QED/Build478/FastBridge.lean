/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Bridge
public import QED.Build478.Rows.Pieces
public import QED.Build478.Lower
public import QED.Build478.Sound

/-! # Complete indexed parts for the stored rows of set three -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RatCert.Replay
open Three

noncomputable section

def headers (hs : Heads) := hs.all (Head.ok bank localIndex) = true

def deck (hs : Heads) := table localIndex hs

def inOrder (v : StoredValue) (es : List Entry) := slots localIndex v es 0

def certifiedLower (t : Table) (r k : Nat) (ss : List Slot) := Ready bank t r k ss

def identitySlots (key col r : Nat) : List Slot :=
  [⟨col, 1, .one, ⟨key, .one, unit⟩, unit, 5 + r⟩]

theorem identityOK (t : Table) (key col r : Nat)
    (h : (identitySlots key col r).all
      (fun s => (s.cell t).ok bank r && s.cache t) = true) :
    certifiedLower t r key (identitySlots key col r) :=
  ⟨known_unit bank key, fun s hs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h s hs)⟩

def validLines (t : Table) (K : Den) (xs : Strip) (n : Nat) := Valid bank t K xs 0 n

def validCols (t : Table) (K : Den) (xs : Strip) (os : List Out) :=
  allOK bank t K xs os = true

theorem verified (t : Table) (K : Den) (xs : Strip) (os : List Out)
    (h : allOK bank t K xs os = true) : validCols t K xs os := h

theorem more (A : Bank) (t : Table) (K : Den) (xs : Strip) (a b : List Out) :
    allOK A t K xs (a ++ b) = (allOK A t K xs a && allOK A t K xs b) := by
  induction a with
  | nil => rfl
  | cons o a ih =>
    change (o.test A t K xs && allOK A t K xs (a ++ b)) = _
    rw [ih, ← Bool.and_assoc]
    rfl

def joinOut (a b : List Out) := a ++ b

theorem joinCheck (t : Table) (K : Den) (xs : Strip) (a b : List Out)
    (ha : validCols t K xs a) (hb : validCols t K xs b) :
    validCols t K xs (joinOut a b) := by
  unfold validCols joinOut
  rw [more]
  exact Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem closePart (t : Table) (K : Den) (xs : Strip) (os : List Out) (n : Nat)
    (hx : validLines t K xs n) (ho : validCols t K xs os)
    (hc : complete xs os n = true) : isPart (witness t K xs os) :=
  sound bank t K xs os n hx ho hc

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
