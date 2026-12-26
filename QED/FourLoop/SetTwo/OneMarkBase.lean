/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumPanel
public import QED.FourLoop.SetTwo.PortsPull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One marked photon on the existing two-loop plates
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}

def pathIn (C : Plate n r s) : Fin s ⊕ Fin 2 → Tip r 1 :=
  Sum.elim (fun i => .inl (C.other i).2.1) ![.inl C.a,.inr (0,1)]

def pathOut (C : Plate n r s) : Fin s ⊕ Fin 2 → Tip r 1 :=
  Sum.elim (fun i => .inl (C.other i).2.2) ![.inr (0,0),.inl C.b]

def pathLabel (C : Plate n r s) : Fin s ⊕ Fin 2 → Fin (s+1) :=
  Sum.elim (fun i => (C.other i).1) (fun _ => C.j)

def expand (C : Plate n r s) (o : Fin s ⊕ Fin 2 ≃ Fin (s+2)) : Outer 1 where
  m := n
  b := r
  w := s+2
  s := s+1
  rule := C.rule
  probe := C.probe
  start := pathIn C ∘ o.symm
  stop := pathOut C ∘ o.symm
  electron := C.row
  light := fun i => -basis (.inl (pathLabel C (o.symm i)))
  feed := fun _ => basis (.inl C.j)

def order (i : Fin 12) : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
  if startK i = 1 then finSumFinEquiv else (Equiv.sumComm _ _).trans finSumFinEquiv

def showAll (S : Outer 1) : Outer 1 := {S with
  rule := tab S.rule
  start := tab S.start
  stop := tab S.stop
  electron := tab (fun i => literal (S.electron i))
  light := tab (fun i => literal (S.light i))
  feed := tab (fun i => literal (S.feed i))}

theorem certify {m : ℕ} {S U : Fin m → Outer 1} (h : ∀ i, showAll (S i) = showAll (U i)) :
    ∀ i, S i = U i := by simpa only [showAll,tab_eq,literal_eq] using h

theorem bare_eq : ∀ i, shapesIIa (rawIndex i) = expand (bare i) (order i) := by
  apply certify
  decide +kernel

theorem rows3 : ∀ i, shapesIIa (currentIndex i) = expand (current i) finSumFinEquiv := by
  apply certify
  decide +kernel

theorem rows2 : ∀ i, shapesIIa (kineticIndex i) = expand (kinetic i) finSumFinEquiv := by
  apply certify
  decide +kernel
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
