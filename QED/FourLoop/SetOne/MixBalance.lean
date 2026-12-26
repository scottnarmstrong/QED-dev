/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixEquiv

/-!
# Local conservation at every polarization, including the two photon counterterm orientations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open OrderNine

def Piece.position : (A : Piece) → A.Photon → Fin A.r ⊕ Fin A.c
  | .tree _ _,_ => .inr 0
  | .bubble,.inl i | .G0,.inl i | .G1,.inl i => .inl i
  | .F0,.inl i => .inl (![0,2] i)
  | .F1,.inl i => .inl (![0,1] i)
  | .VA,.inl i => .inl (![0,3] i)
  | .VB,.inl i => .inl (![0,2] i)
  | .VC,.inl i => .inl (![0,1] i)
  | .VA,.inr (_,b) => .inl (if b then 1 else 2)
  | .VB,.inr (_,b) => .inl (if b then 1 else 3)
  | .VC,.inr (_,b) => .inl (if b then 2 else 3)
  | .bubble,.inr (i,_) | .G0,.inr (i,_) | .G1,.inr (i,_) | .F0,.inr (i,_) | .F1,.inr (i,_) =>
    i.elim0

def atV (v u : Fin N) (p : Momentum) := if u = v then p else 0

theorem atV_add (v u : Fin N) (p q : Momentum) : atV v u (p+q) = atV v u p + atV v u q := by
  unfold atV
  split <;> simp

theorem atV_sub (v u : Fin N) (p q : Momentum) : atV v u (p-q) = atV v u p - atV v u q := by
  unfold atV
  split <;> simp

theorem atV_neg (v u : Fin N) (p : Momentum) : atV v u (-p) = -atV v u p := by
  unfold atV
  split <;> simp

theorem Piece.balance (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (x : Fin N)
    (v : Fin A.r → Fin N) (z : Fin A.c → Fin N) (a : A.Photon → Fin N)
    (ha : ∀ w, a w = Sum.elim v z (A.position w)) :
    (∑ i, (atV x (v i) (A.electron k q i) - atV x (v (A.next i)) (A.electron k q i))) +
    (∑ j, (atV x (a (.inr (j,true))) (A.photon k q j) -
      atV x (a (.inr (j,false))) (A.photon k q j))) =
    atV x (a (.inl 0)) k - atV x (a (.inl 1)) k := by
  simp only [ha]
  cases A <;> simp [r,h,position,electron,photon,next,Fin.sum_univ_succ,atV_add,atV_sub,
    Fin.ofNat] <;> abel

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

def locA (X : Data C A B) (u : A.Photon) :=
  Sum.elim (fun i => (X.v (.inr (.inl i))).1) (fun i => X.z (.inl i)) (A.position u)

def locB (X : Data C A B) (u : B.Photon) :=
  Sum.elim (fun i => (X.v (.inr (.inr i))).1) (fun i => X.z (.inr i)) (B.position u)

structure Aligned (X : Data C A B) : Prop where
  a : ∀ w, (X.a (pA w)).1 = locA X w
  b : ∀ w, (X.a (pB w)).1 = locB X w

end QED.ChainPilot.Mixed
end
