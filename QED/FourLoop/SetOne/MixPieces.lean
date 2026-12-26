/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMap

/-!
# Local electron sites, photon fields and the two momentum assignments

The external momenta of each polarization are −k and k. The ordering of the
fermion sites follows the spinor trace starting at the first photon field.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

inductive Piece where
  | tree (grade : ℕ) (first : Fin 2)
  | bubble | G0 | G1 | F0 | F1 | VA | VB | VC
  deriving DecidableEq

def first : Fin 3 → Piece := ![.bubble,.tree 0 0,.tree 0 1]
def second : Fin 9 → Piece :=
  ![.VA,.VB,.VC,.G0,.G1,.F0,.F1,.tree 1 0,.tree 1 1]
def left (j : Label) := if j.1 then second j.2.2 else first j.2.1
def right (j : Label) := if j.1 then first j.2.1 else second j.2.2

namespace Piece

abbrev r : Piece → ℕ
  | .tree _ _ => 0
  | .bubble | .G0 | .G1 => 2
  | .F0 | .F1 => 3
  | .VA | .VB | .VC => 4

abbrev h : Piece → ℕ
  | .VA | .VB | .VC => 1
  | _ => 0

abbrev c : Piece → ℕ
  | .tree _ _ => 1
  | _ => 0

abbrev n : Piece → ℕ
  | .tree _ _ => 0
  | _ => 1

abbrev d (A : Piece) := A.n + A.h

def grade : Piece → ℕ
  | .tree g _ => g
  | _ => 0

abbrev Photon (A : Piece) := Fin 2 ⊕ Fin A.h × Bool

inductive Rule (A : Piece) where
  | gauge (u : A.Photon)
  | current (u : A.Photon)
  | kinetic
  deriving DecidableEq

def rule : (A : Piece) → Fin A.r → Rule A
  | .tree _ _ => ![]
  | .bubble => ![.gauge (.inl 0),.gauge (.inl 1)]
  | .G0 => ![.gauge (.inl 0),.current (.inl 1)]
  | .G1 => ![.current (.inl 0),.gauge (.inl 1)]
  | .F0 => ![.gauge (.inl 0),.kinetic,.gauge (.inl 1)]
  | .F1 => ![.gauge (.inl 0),.gauge (.inl 1),.kinetic]
  | .VA => ![.gauge (.inl 0),.gauge (.inr (0,true)),.gauge (.inr (0,false)),.gauge (.inl 1)]
  | .VB => ![.gauge (.inl 0),.gauge (.inr (0,true)),.gauge (.inl 1),.gauge (.inr (0,false))]
  | .VC => ![.gauge (.inl 0),.gauge (.inl 1),.gauge (.inr (0,true)),.gauge (.inr (0,false))]

def next (A : Piece) (i : Fin A.r) := @Fin.ofNat A.r ⟨i.pos.ne'⟩ (i.val+1)

def cycle (A : Piece) (i : Fin A.r) : Fin A.n := by
  refine ⟨0,?_⟩
  cases A <;> first | exact i.elim0 | decide

def ctSlot (A : Piece) (i : Fin 2) : Photon A :=
  match A with
  | .tree _ w => .inl (if i = w then 0 else 1)
  | _ => .inl i

def electron {X : Type} [AddCommGroup X] :
    (A : Piece) → X → (Fin A.d → X) → Fin A.r → X
  | .tree _ _,_,_ => ![]
  | .bubble,k,q => ![q 0,q 0-k]
  | .G0,k,q => ![q 0,q 0-k]
  | .G1,k,q => ![q 0,q 0-k]
  | .F0,k,q => ![q 0,q 0,q 0-k]
  | .F1,k,q => ![q 0+k,q 0,q 0]
  | .VA,k,q => ![q 0,q 1,q 0,q 0-k]
  | .VB,k,q => ![q 0,q 1+k,q 1,q 0-k]
  | .VC,k,q => ![q 0,q 0-k,q 1,q 0-k]

def photon {X : Type} [AddCommGroup X] :
    (A : Piece) → X → (Fin A.d → X) → Fin A.h → X
  | .VA,_,q => ![q 0-q 1]
  | .VB,k,q => ![q 0-q 1-k]
  | .VC,k,q => ![q 0-q 1-k]
  | .bubble,_,_ | .G0,_,_ | .G1,_,_ | .F0,_,_ | .F1,_,_ | .tree _ _,_,_ => ![]

end Piece

end QED.ChainPilot.Mixed
end
