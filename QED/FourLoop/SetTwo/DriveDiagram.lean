/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveElectron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Apply the two spanning tests to a complete singly marked host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

def Separates (C : Plate n r s) :=
  ∀ x : Times (s+1), (∀ i, C.rule i.succ ≠ .kinetic → reading (part (C.row i)) x = 0) → x = 0

def Covers (C : Plate n r s) := ∀ j, j = C.j ∨ ∃ i, j = (C.other i).1

structure Sound (C : Plate n r s) : Prop where
  first : C.rule 0 ≠ .kinetic
  rows : ∀ i, supported (s+1) (C.row i)
  gauge : Covers C
  spin : Separates C

abbrev Slot (n s : ℕ) := Fin n ⊕ Fin s ⊕ Unit ⊕ Unit

variable (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (l : Fin r → Id) (x : Paint n)
    (A : Factor (s+1))

def whole : Slot n s → Factor (s+1) :=
  Sum.elim (segment C P D t l x) <| Sum.elim
    (fun i => ordinary P (C.other i).1 (l (C.other i).2.1) (l (C.other i).2.2))
    (Sum.elim (fun _ => marked P C.j (l C.a) (l C.b)) (fun _ => A))

def onSpin : Slot n s → Bool := Sum.elim (fun i => decide (C.rule i.succ ≠ .kinetic)) (fun _ => false)
def onLight : Slot n s → Bool :=
  Sum.elim (fun _ => false) <| Sum.elim (fun _ => true)
    (Sum.elim (fun _ => true) (fun _ => false))

theorem see (i : Fin L) (y : Times L) :
    reading (part (basis (.inl i))) y = y i := by
  simp [reading,part,basis]

variable {C P}

theorem Sound.pay (h : Sound C) :
    Pays (fun i => part (whole C P D t l x A i).u)
      (Factor.power ∘ whole C P D t l x A) (onSpin C) onLight := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    refine h.spin y fun i hi => ?_
    simpa [select,onSpin,whole,segment,hi] using hy (.inl i)
  · intro y hy
    funext j
    rcases h.gauge j with rfl|⟨i,rfl⟩
    · simpa [select,onLight,whole,marked,see] using hy (.inr (.inr (.inl ())))
    · simpa [select,onLight,whole,ordinary,see] using hy (.inr (.inl i))
  · rintro (i|i|i|i)
    · simp only [onSpin,onLight,whole,Sum.elim_inl,Function.comp_apply,Factor.power,segment]
      have hf (R : Rule r) : (if decide (R ≠ .kinetic) then 1 else 0) + 0 ≤
          2 - (Growth.fee R + 1) := by
        cases R <;> simp [Growth.fee]
      exact hf _
    · exact (by decide : 0 + 4 ≤ 4)
    · exact (by decide : 0 + 4 ≤ 6)
    · exact Nat.zero_le _

theorem Sound.valid (h : Sound C) (hp : Regulated P) (ha : Factor.Valid P A) :
    ∀ i, Factor.Valid P (whole C P D t l x A i) := by
  rintro (i|i|i|i)
  · exact segment_ok C D t l x hp i (h.rows i)
  · exact ordinary_ok _ _ _ hp
  · exact marked_ok _ _ _ hp
  exact ha
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
