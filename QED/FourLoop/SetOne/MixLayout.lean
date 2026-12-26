/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixPieces
public import QED.ChainProof.SetANestLRoute

/-!
# Incidence data for inserting two polarizations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

abbrev Site (A B : Piece) := Fin 3 ⊕ Fin A.r ⊕ Fin B.r
abbrev Blank (A B : Piece) := Fin A.c ⊕ Fin B.c
abbrev Port (A B : Piece) := Fin 3 ⊕ A.Photon ⊕ B.Photon
abbrev ELine (A B : Piece) := Fin 2 ⊕ Fin A.r ⊕ Fin B.r
abbrev PLine (A B : Piece) := Fin 3 ⊕ Fin A.h ⊕ Fin B.h
abbrev L (A B : Piece) := (A.d+B.d)+1

variable {A B : Piece}

def pA (a : A.Photon) : Port A B := .inr (.inl a)
def pB (b : B.Photon) : Port A B := .inr (.inr b)

def start : PLine A B → Port A B
  | .inl i => ![.inl 0,pA (.inl 1),pB (.inl 1)] i
  | .inr (.inl i) => pA (.inr (i,false))
  | .inr (.inr i) => pB (.inr (i,false))

def stop : PLine A B → Port A B
  | .inl i => ![pA (.inl 0),pB (.inl 0),.inl 2] i
  | .inr (.inl i) => pA (.inr (i,true))
  | .inr (.inr i) => pB (.inr (i,true))

def head : ELine A B → Site A B
  | .inl i => .inl i.succ
  | .inr i => .inr i

def tail : ELine A B → Site A B
  | .inl i => .inl i.castSucc
  | .inr (.inl i) => .inr (.inl (A.next i))
  | .inr (.inr i) => .inr (.inr (B.next i))

def on (g : Graded.Grading κ) (t : Fin N) :=
  if h : κ t = .gauge then 0 else g ⟨t,h⟩

def Match (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ)
    (rule : A.Rule) : Prop := match rule with
  | .gauge u => κ v.1 = .gauge ∧ (a u).1 = v.1
  | .current u => κ v.1 = .gaugeCt ∧ (a u).1 = v.1
  | .kinetic => κ v.1 = .fermionCt

instance (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ)
    (rule : A.Rule) : Decidable (Match v a rule) := by
  cases rule <;> unfold Match <;> infer_instance

def pickSlot (A B : Piece) (i : Blank A B) (j : Fin 2) : Port A B :=
  Sum.elim (fun _ => pA (A.ctSlot j)) (fun _ => pB (B.ctSlot j)) i

def level : Blank A B → ℕ := Sum.elim (fun _ => A.grade) (fun _ => B.grade)

structure Data (C : Contraction 1 1 κ) (A B : Piece) where
  v : Site A B → Wick.FermionVertex κ
  z : Blank A B → Fin N
  a : Port A B → Wick.PhotonSlot κ
  e : ELine A B → FermionLine C
  g : PLine A B → PhotonLine C
  rev : PLine A B → Bool
  labels : Fin (L A B) → ELine A B

variable {X : Data C A B} {gr : Graded.Grading κ}

def Data.chord (X : Data C A B) (i : Fin (L A B)) : Line C := .inl (X.e (X.labels i))

structure Valid (X : Data C A B) (gr : Graded.Grading κ) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  slots : Function.Bijective X.a
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.g
  basic : ∀ i, κ (X.v (.inl i)).1 = .gauge ∧ (X.a (.inl i)).1 = (X.v (.inl i)).1
  level0 : ∀ i, on gr (X.v i).1 = 0
  legA : ∀ i, Match (X.v (.inr (.inl i))) (X.a ∘ pA) (A.rule i)
  legB : ∀ i, Match (X.v (.inr (.inr i))) (X.a ∘ pB) (B.rule i)
  kind : ∀ i, κ (X.z i) = .photonCt
  grade : ∀ i, on gr (X.z i) = level i
  ct : ∀ i j, (X.a (pickSlot A B i j)).1 = X.z i ∧ (X.a (pickSlot A B i j)).2.val = j.val
  src : ∀ j, (X.g j).1 = X.a (if X.rev j then stop j else start j)
  dst : ∀ j, (X.g j).head = X.a (if X.rev j then start j else stop j)
  heads : ∀ j, (X.e j).1 = X.v (head j)
  tails : ∀ j, (X.e j).tail = X.v (tail j)
  output : C.1.1 (.inl 0) = .inr (X.v (.inl 2))
  input : C.1.1 (.inr (X.v (.inl 0))) = .inl 0
  internal : ∀ j, C.1.1 (.inr (X.v (head j))) = .inr (X.v (tail j))
  probe : C.1.2 (.inl 0) = .inr (X.a (.inl 1))
  cycle : ∀ f : Line C, IsChord f ↔ ∃ i, f = X.chord i
  ordered : ∀ i j, (X.chord i).label < (X.chord j).label ↔ i < j
  sign : fermionSign C = (-1:ℤˣ)^A.n * (-1:ℤˣ)^B.n

end QED.ChainPilot.Mixed
end
