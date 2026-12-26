/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedAmplitude
public import QED.FourLoop.Roster.CampaignIndex

/-!
# Finite-order ledger rows with an independently checked momentum assignment
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open OrderNine.Campaign QED.TwoLoop Complex QED.Dirac

def Routed (e : Entry N) (H : Host) :=
  ∃ X : Data e.row.rep H, Valid X e.row.grad ∧ Wired H ∧ Conserved X ∧ Invertible X

theorem Routed.value {e : Entry N} {H : Host} (h : Routed e H) (P : Params) (D : Ct)
    (p' p : Momentum) (t : Ends) :
    (e.sign:ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (raw P D H p' p t) := by
  obtain ⟨X,h,hw,hc,hi⟩ := h
  rw [← e.actual]
  exact h.value hw hc hi P D p' p t

def one {F : Fin 1 → Type} (a : F 0) : ∀ i, F i :=
  Fin.cases a (fun j => j.elim0)

def two {F : Fin 2 → Type} (a : F 0) (b : F 1) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (fun j => j.elim0))

def applyAt {r : ℕ} {S : Fin r → Type} {Y : Type} (f : ∀ i, S i → Y) :
    ((i : Fin r) × S i) → Y := fun x => f x.1 x.2

def atProbe {r : ℕ} {Y : Type} (x : Y) (f : Fin r → Y) :
    Option (Fin r) → Y
  | none => x
  | some i => f i

end QED.ChainPilot.Marked
end
