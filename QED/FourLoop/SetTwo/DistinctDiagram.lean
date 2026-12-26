/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two spanning tests when both photons carry transverse insertions
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

open Drive

variable (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (l : Fin r → Id) (x : Drive.Paint n)
    (A : Factor (s+1))

def whole : Slot n s → Factor (s+1) :=
  Sum.elim (Drive.segment C P D t l x) <| Sum.elim
    (fun i => marked P (C.other i).1 (l (C.other i).2.1) (l (C.other i).2.2))
    (Sum.elim (fun _ => marked P C.j (l C.a) (l C.b)) (fun _ => A))

def onSpin : Slot n s → Bool := Sum.elim (fun i => decide (C.rule i.succ ≠ .kinetic)) (fun _ => false)
def onLight : Slot n s → Bool :=
  Sum.elim (fun _ => false) <| Sum.elim (fun _ => true)
    (Sum.elim (fun _ => true) (fun _ => false))

variable {C P}

theorem pay (h : Sound C) :
    Pays (fun i => Drive.part (whole C P D t l x A i).u)
      (Factor.power ∘ whole C P D t l x A) (onSpin C) onLight := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    refine h.spin y fun i hi => ?_
    simpa [select,onSpin,whole,Drive.segment,hi] using hy (.inl i)
  · intro y hy
    funext j
    rcases h.gauge j with rfl|⟨i,rfl⟩
    · simpa [select,onLight,whole,marked,see] using hy (.inr (.inr (.inl ())))
    · simpa [select,onLight,whole,marked,see] using hy (.inr (.inl i))
  · rintro (i|i|i|i)
    · simp only [onSpin,onLight,whole,Sum.elim_inl,Function.comp_apply,Factor.power,Drive.segment]
      have hf (R : Rule r) : (if decide (R ≠ .kinetic) then 1 else 0) + 0 ≤
          2 - (Growth.fee R + 1) := by
        cases R <;> simp [Growth.fee]
      exact hf _
    · exact (by decide : 0 + 4 ≤ 6)
    · exact (by decide : 0 + 4 ≤ 6)
    · exact Nat.zero_le _

theorem valid (h : Sound C) (hp : Regulated P) (ha : Factor.Valid P A) :
    ∀ i, Factor.Valid P (whole C P D t l x A i) := by
  rintro (i|i|i|i)
  · exact segment_ok C D t l x hp i (h.rows i)
  · exact marked_ok _ _ _ hp
  · exact marked_ok _ _ _ hp
  exact ha
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
