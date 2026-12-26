/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpReading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing a second photon insertion around a distinguished fermion loop
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)

abbrev Port (G : ℕ) := Fin 2 ⊕ Fin G ⊕ Fin G
abbrev Slot (l s : ℕ) := Fin l ⊕ Fin s × Fin 2
abbrev Arc (l G s : ℕ) := Slot l s ⊕ Fin G

def send (i : Fin G) : Port G := .inr (.inl i)
def take (i : Fin G) : Port G := .inr (.inr i)

structure Step (t G : ℕ) where
  port : Option (Port G)
  offset : Row t

abbrev Word (t G : ℕ) := List (Step t G)

def Step.probe (a : Step t G) : Step t G := ⟨some (.inl 1),a.offset⟩

/-- Insert on a line after its vertex. Keep its momentum on both new lines. -/
def cuts : Word t G → List (Word t G)
  | [] => []
  | a :: w => (a :: a.probe :: w) :: (cuts w).map (List.cons a)

/-- Replacing a kinetic insertion contributes a local current. -/
def contacts : Word t G → List (Word t G)
  | [] => []
  | a :: w =>
    let r := (contacts w).map (List.cons a)
    if a.port.isSome then r else (a.probe :: w) :: r

structure Env (t G d s : ℕ) where
  wire : Fin G → Row t
  tree : Fin d → Fin 2 → Port G
  transfer : Fin d → Row t
  bubble : Fin s × Fin 2 → Port G
  second : Fin s × Fin 2 → Row t

def advance (i : Fin l) : Fin l :=
  if h : i.val+1 < l then ⟨i.val+1,h⟩ else ⟨0,i.pos⟩

def nextSlot : Slot l s → Slot l s :=
  Sum.map advance (fun i => (i.1,advance i.2))

variable (B : Env t G d s) (w : Word t G)

def rule : Slot w.length s → Option (Port G) :=
  Sum.elim (fun i => (w.get i).port) (some ∘ B.bubble)

def routed : Slot w.length s → Row (t+1) :=
  Sum.elim (fun i => Fin.cons 1 (w.get i).offset) (fun j => Fin.cons 0 (B.second j))

def sense (r : Bool) {E : Type} [Neg E] (v : E) := if r then -v else v

def routedLight (r : Fin G → Bool) (i : Fin G) : Row (t+1) :=
  Fin.cons 0 (sense (r i) (B.wire i))

def flow (r : Fin G → Bool) : Arc w.length G s → Row (t+1) :=
  Sum.elim (routed B w) (routedLight B r)

/-- For each coordinate display one line carrying that coordinate, up to sign. -/
def Pivots {ι : Type} (R : ι → Row L) :=
  ∀ j, ∃ i, ∃ u : Bool, ∀ k : Fin L, sense u (R i k) = if j = k then (1:ℤ) else 0

def Conserved {ι : Type} [Fintype ι] (endpts : ι → Fin N × Fin N) (R : ι → Row L) :=
  ∀ v j, ∑ i, ((if (endpts i).2 = v then R i j else 0) -
    (if (endpts i).1 = v then R i j else 0)) = 0

end
end QED.PowerCounting.Polarization
end
