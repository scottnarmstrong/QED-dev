/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedHost

/-!
# Finite witness for each marked-line contraction, including the ordered basis
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {H : Host}

def OpenRule (v : Wick.FermionVertex κ) (a : Option (Fin H.b) → Wick.PhotonSlot κ)
    (r : Rule H.b) : Prop :=
  match r with
  | .gauge u => κ v.1 = .gauge ∧ (a u).1 = v.1
  | .current u => κ v.1 = .gaugeCt ∧ (a u).1 = v.1
  | .kinetic => κ v.1 = .fermionCt

instance (v : Wick.FermionVertex κ) (a : Option (Fin H.b) → Wick.PhotonSlot κ)
    (r : Rule H.b) : Decidable (OpenRule (H:=H) v a r) := by
  cases r <;> unfold OpenRule <;> infer_instance

structure Data (C : Contraction 1 1 κ) (H : Host) where
  v : Site H → Wick.FermionVertex κ
  z : Blank H → Fin N
  a : Port H → Wick.PhotonSlot κ
  e : ELine H → FermionLine C
  g : PLine H → PhotonLine C
  rev : PLine H → Bool
  labels : Fin H.l → ELine H

def Data.chord (X : Data C H) (i : Fin H.l) : Line C := .inl (X.e (X.labels i))
def Data.side (X : Data C H) (i : Fin H.r) (j : (H.A i).Photon) := X.a (.inr ⟨i,j⟩)

structure Valid (X : Data C H) (gr : Graded.Grading κ) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  slots : Function.Bijective X.a
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.g
  basic : ∀ i, OpenRule (H:=H) (X.v (.inl i)) (X.a ∘ Sum.inl) (H.rule i)
  level0 : ∀ i, on gr (X.v i).1 = 0
  legs : ∀ i j, Match (X.v (.inr ⟨i,j⟩)) (X.side i) ((H.A i).rule j)
  kind : ∀ i, κ (X.z i) = .photonCt
  grade : ∀ i, on gr (X.z i) = (H.A i.1).grade
  ct : ∀ i j, (X.a (pick i j)).1 = X.z i ∧ (X.a (pick i j)).2.val = j.val
  fromPort : ∀ j, (X.g j).1 = X.a (src j (X.rev j))
  toPort : ∀ j, (X.g j).head = X.a (dst j (X.rev j))
  heads : ∀ j, (X.e j).1 = X.v (head j)
  tails : ∀ j, (X.e j).tail = X.v (tail j)
  output : C.1.1 (.inl 0) = .inr (X.v (.inl (Fin.last _)))
  input : C.1.1 (.inr (X.v (.inl 0))) = .inl 0
  internal : ∀ j, C.1.1 (.inr (X.v (head j))) = .inr (X.v (tail j))
  probe : C.1.2 (.inl 0) = .inr (X.a (.inl none))
  probe_site : (X.a (.inl none)).1 = (X.v (.inl H.probe)).1
  cycle : ∀ f : Line C, IsChord f ↔ ∃ i, f = X.chord i
  ordered : ∀ i j, (X.chord i).label < (X.chord j).label ↔ i < j
  sign : fermionSign C = ∏ i, (-1:ℤˣ)^(H.A i).n
  split : Function.Bijective (branches H)
  count : H.l = H.s + ∑ i, (H.A i).d

end QED.ChainPilot.Marked
end
