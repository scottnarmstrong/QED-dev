/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixAmplitude
public import QED.FourLoop.SetOne.MixRoute

/-!
# An open fermion line with any list of marked photon insertions
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The open sites run from input to output. At a gauge or charge
vertex, `none` is the probe and `some j` is the j-th other photon port. -/
inductive Rule (b : ℕ) where
  | gauge (p : Option (Fin b))
  | current (p : Option (Fin b))
  | kinetic
  deriving DecidableEq

/-- External ends of photon propagators. A right-hand end is one of
the two ports of a polarization, numbered 0 and 1. -/
abbrev Tip (b r : ℕ) := Fin b ⊕ Fin r × Fin 2

/-- Bare, locally subtracted and multiply decorated hosts use the same
tensor formula. `l` counts all loops, `s` counts the independent host
loops. The last two columns of each linear form are the two external legs. -/
structure Host where
  m : ℕ
  b : ℕ
  w : ℕ
  r : ℕ
  s : ℕ
  l : ℕ
  A : Fin r → Piece
  rule : Fin (m+1) → Rule b
  probe : Fin (m+1)
  start : Fin w → Tip b r
  stop : Fin w → Tip b r
  electron : Fin m → Mixed.Linear l
  light : Fin w → Mixed.Linear l
  feed : Fin r → Mixed.Linear l
  mainLoop : Fin s → Fin l
  localLoop : (i : Fin r) → Fin (A i).d → Fin l

abbrev Leg (H : Host) := (i : Fin H.r) × Fin (H.A i).r
abbrev Site (H : Host) := Fin (H.m+1) ⊕ Leg H
abbrev Blank (H : Host) := (i : Fin H.r) × Fin (H.A i).c
abbrev Port (H : Host) := Option (Fin H.b) ⊕ (i : Fin H.r) × (H.A i).Photon
abbrev ELine (H : Host) := Fin H.m ⊕ Leg H
abbrev PLine (H : Host) := Fin H.w ⊕ (i : Fin H.r) × Fin (H.A i).h
abbrev Loops (H : Host) := (i : Fin H.r) × Fin (H.A i).n
abbrev Local (H : Host) := (i : Fin H.r) × Fin (H.A i).d

variable {H : Host}

def outerPort : Tip H.b H.r → Port H
  | .inl j => .inl (some j)
  | .inr (i,j) => .inr ⟨i,.inl j⟩

def start : PLine H → Port H
  | .inl i => outerPort (H.start i)
  | .inr ⟨i,j⟩ => .inr ⟨i,.inr (j,false)⟩

def stop : PLine H → Port H
  | .inl i => outerPort (H.stop i)
  | .inr ⟨i,j⟩ => .inr ⟨i,.inr (j,true)⟩

def head : ELine H → Site H
  | .inl i => .inl i.succ
  | .inr j => .inr j

def tail : ELine H → Site H
  | .inl i => .inl i.castSucc
  | .inr ⟨i,j⟩ => .inr ⟨i,(H.A i).next j⟩

def pick (j : Blank H) (a : Fin 2) : Port H := .inr ⟨j.1,(H.A j.1).ctSlot a⟩

def src (i : PLine H) (b : Bool) := if b then stop i else start i
def dst (i : PLine H) (b : Bool) := if b then start i else stop i

def branches (H : Host) (k : Fin H.s ⊕ Local H) : Fin H.l :=
  match k with
  | .inl i => H.mainLoop i
  | .inr ⟨i,j⟩ => H.localLoop i j

end QED.ChainPilot.Marked
end
