/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedEntry
public import QED.FourLoop.Shares.LineValue
public import QED.FourLoop.Roster.SourceAll

/-!
# The four hosts of the shares

One open electron line with one photon: a self-energy, or a vertex with the probe on the inner
electron. The photon carries one polarization piece `A`, or two pieces `A` and `B` in a row. The
loop momentum `ℓ` runs along the electron and back through the photon. A row of a source table is
`Served` by a host if its signed value is the integral of that host.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked
open Mixed (Piece basis Ends)
open QED.Graded OrderNine OrderNine.Campaign.Source

/-- One-loop self-energy, one piece on the photon. -/
abbrev selfOne (A : Piece) : Host where
  m := 1
  b := 2
  w := 2
  r := 1
  s := 1
  l := 1+A.d
  A := ![A]
  rule := ![.gauge (some 0),.gauge (some 1)]
  probe := 1
  start := ![.inl 0,.inr (0,1)]
  stop := ![.inr (0,0),.inl 1]
  electron := ![basis (.inr false) + basis (.inl (Fin.castAdd _ 0))]
  light := ![-basis (.inl (Fin.castAdd _ 0)),-basis (.inl (Fin.castAdd _ 0))]
  feed := ![basis (.inl (Fin.castAdd _ 0))]
  mainLoop := ![Fin.castAdd _ 0]
  localLoop := @one (fun i => Fin ((![A] : Fin 1 → Piece) i).d → Fin (1+A.d)) (Fin.natAdd 1)

/-- One-loop vertex, one piece on the photon. -/
abbrev vertexOne (A : Piece) : Host where
  m := 2
  b := 2
  w := 2
  r := 1
  s := 1
  l := 1+A.d
  A := ![A]
  rule := ![.gauge (some 0),.gauge none,.gauge (some 1)]
  probe := 1
  start := ![.inl 0,.inr (0,1)]
  stop := ![.inr (0,0),.inl 1]
  electron := ![basis (.inr false) + basis (.inl (Fin.castAdd _ 0)),
    basis (.inr true) + basis (.inl (Fin.castAdd _ 0))]
  light := ![-basis (.inl (Fin.castAdd _ 0)),-basis (.inl (Fin.castAdd _ 0))]
  feed := ![basis (.inl (Fin.castAdd _ 0))]
  mainLoop := ![Fin.castAdd _ 0]
  localLoop := @one (fun i => Fin ((![A] : Fin 1 → Piece) i).d → Fin (1+A.d)) (Fin.natAdd 1)

/-- One-loop self-energy, two pieces in a row on the photon. -/
abbrev selfTwo (A B : Piece) : Host where
  m := 1
  b := 2
  w := 3
  r := 2
  s := 1
  l := 1+(A.d+B.d)
  A := ![A,B]
  rule := ![.gauge (some 0),.gauge (some 1)]
  probe := 1
  start := ![.inl 0,.inr (0,1),.inr (1,1)]
  stop := ![.inr (0,0),.inr (1,0),.inl 1]
  electron := ![basis (.inr false) + basis (.inl (Fin.castAdd _ 0))]
  light := ![-basis (.inl (Fin.castAdd _ 0)),-basis (.inl (Fin.castAdd _ 0)),
    -basis (.inl (Fin.castAdd _ 0))]
  feed := ![basis (.inl (Fin.castAdd _ 0)),basis (.inl (Fin.castAdd _ 0))]
  mainLoop := ![Fin.castAdd _ 0]
  localLoop := @two (fun i => Fin ((![A,B] : Fin 2 → Piece) i).d → Fin (1+(A.d+B.d)))
    (fun j => Fin.natAdd 1 (Fin.castAdd _ j)) (fun j => Fin.natAdd 1 (Fin.natAdd _ j))

/-- One-loop vertex, two pieces in a row on the photon. -/
abbrev vertexTwo (A B : Piece) : Host where
  m := 2
  b := 2
  w := 3
  r := 2
  s := 1
  l := 1+(A.d+B.d)
  A := ![A,B]
  rule := ![.gauge (some 0),.gauge none,.gauge (some 1)]
  probe := 1
  start := ![.inl 0,.inr (0,1),.inr (1,1)]
  stop := ![.inr (0,0),.inr (1,0),.inl 1]
  electron := ![basis (.inr false) + basis (.inl (Fin.castAdd _ 0)),
    basis (.inr true) + basis (.inl (Fin.castAdd _ 0))]
  light := ![-basis (.inl (Fin.castAdd _ 0)),-basis (.inl (Fin.castAdd _ 0)),
    -basis (.inl (Fin.castAdd _ 0))]
  feed := ![basis (.inl (Fin.castAdd _ 0)),basis (.inl (Fin.castAdd _ 0))]
  mainLoop := ![Fin.castAdd _ 0]
  localLoop := @two (fun i => Fin ((![A,B] : Fin 2 → Piece) i).d → Fin (1+(A.d+B.d)))
    (fun j => Fin.natAdd 1 (Fin.castAdd _ j)) (fun j => Fin.natAdd 1 (Fin.natAdd _ j))

variable {N : ℕ}

/-- A row of the self-energy table and its host. -/
def SelfServed (e : Entry 1 0 6 N) (H : Host) :=
  ∃ X : Line.Data e.rep H, Line.Valid X e.grad ∧ Wired H ∧ Line.Conserved X ∧ Line.Invertible X

/-- A row of the vertex table and its host. -/
def VertexServed (e : Entry 1 1 7 N) (H : Host) :=
  ∃ X : Data e.rep H, Valid X e.grad ∧ Wired H ∧ Conserved X ∧ Invertible X

theorem SelfServed.value {e : Entry 1 0 6 N} {H : Host} (h : SelfServed e H) (P : Params) (D : Ct)
    (p : Momentum) (t : Ends) :
    (fermionSign e.rep:ℂ) * Graded.contractionValue P (flavors P) D e.rep e.grad ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![] =
      QED.TwoLoop.jointEnergyFirstIntegral H.l (raw P D H p p t) := by
  obtain ⟨X,h,hw,hc,hi⟩ := h
  exact h.value hw hc hi P D p t

theorem VertexServed.value {e : Entry 1 1 7 N} {H : Host} (h : VertexServed e H) (P : Params)
    (D : Ct) (p' p : Momentum) (t : Ends) :
    (fermionSign e.rep:ℂ) * Graded.contractionValue P (flavors P) D e.rep e.grad
        (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      QED.TwoLoop.jointEnergyFirstIntegral H.l (raw P D H p' p t) := by
  obtain ⟨X,h,hw,hc,hi⟩ := h
  exact h.value hw hc hi P D p' p t

end QED.FourLoop.Shares
end
