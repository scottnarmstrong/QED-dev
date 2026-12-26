/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsJoin
public import QED.ChainProof.SetCUnitMRepB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Rebuild the seventeen II(c) exterior tensors in the set (c) index order
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM

def rawIndex : Fin 12 → Fin 17 := ![11,12,10,9,14,13,15,16,6,5,7,8]
def currentIndex : Fin 3 → Fin 17 := ![0,1,2]
def kineticIndex : Fin 2 → Fin 17 := ![3,4]

def place : (Fin 12 ⊕ Fin 3 ⊕ Fin 2) ≃ Fin 17 :=
  Equiv.ofBijective (Sum.elim rawIndex (Sum.elim currentIndex kineticIndex)) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_,by decide⟩
    unfold Function.Injective
    decide +kernel)

def hole (i : Fin 12) := (skE i).rev

def label (i : Fin 12) (j : Fin 5) : Option (Fin 4) :=
  if h : j = hole i then none else some (if h' : j < hole i
    then j.castPred (by intro e; rw [e] at h'; exact not_lt.mpr (Fin.le_last _) h')
    else j.pred (by intro e; rw [e] at h h'; exact h (le_antisymm (Fin.zero_le _) (not_lt.mp h'))))

def startK (i : Fin 12) : Fin 2 := if repBSlot i = 4 then 0 else 1

def stopK (i : Fin 12) (j : Fin 2) : Fin 4 :=
  if (j = 0) = ((skQ i).rev = 0 ∧ (skP i).rev = 4 ∨ (skT i).rev = 0 ∧ (skR i).rev = 4)
    then 3 else 2

def edge (i : Fin 12) (j : Fin 2) (t : Fin 4) : Linear 2 :=
  if (hole i).succAbove (Fin.castLE (by decide) j) ≤ t.castSucc ∧
      t.castSucc < (hole i).succAbove (stopK i j)
    then basis (.inl j) else 0

def row (i : Fin 12) (t : Fin 4) : Linear 2 :=
  basis (.inr (decide (hole i ≤ t.castSucc))) + edge i 0 t + edge i 1 t

def bare (i : Fin 12) : Plate 4 4 1 where
  rule := fun j => .gauge (label i j)
  probe := hole i
  row := row i
  j := startK i
  a := Fin.castLE (by decide) (startK i)
  b := stopK i (startK i)
  other := fun _ => ((startK i).rev, Fin.castLE (by decide) (startK i).rev, stopK i (startK i).rev)
  ord := if startK i = 1 then finSumFinEquiv else
    (Equiv.sumComm _ _).trans finSumFinEquiv

def current (i : Fin 3) : Plate 2 2 0 where
  rule := fun t =>
    let k := (![some 0,none,some 1] : Fin 3 → Option (Fin 2)) t
    if t = i.rev then .current k else .gauge k
  probe := 1
  row := fun t => basis (.inr (decide (t = 1))) + basis (.inl 0)
  j := 0
  a := 0
  b := 1
  other := Fin.elim0
  ord := finSumFinEquiv

def kinetic (i : Fin 2) : Plate 3 2 0 where
  rule := ![.gauge (some 0),if i = 0 then .gauge none else .kinetic,
    if i = 0 then .kinetic else .gauge none,.gauge (some 1)]
  probe := if i = 0 then 1 else 2
  row := fun t => basis (.inr (decide (i.val < t.val))) + basis (.inl 0)
  j := 0
  a := 0
  b := 1
  other := Fin.elim0
  ord := finSumFinEquiv

def ready (S : Outer 2) : Outer 2 := {S with
  rule := tab S.rule
  start := tab S.start
  stop := tab S.stop
  electron := tab (fun i => literal (S.electron i))
  light := tab (fun i => literal (S.light i))
  feed := tab (fun i => literal (S.feed i))}

theorem certified {m : ℕ} {S U : Fin m → Outer 2} (h : ∀ i, ready (S i) = ready (U i)) :
    ∀ i, S i = U i := by simpa only [ready,tab_eq,literal_eq] using h

theorem raw_eq : ∀ i, shapesIIc (rawIndex i) = (bare i).expand := by
  apply certified
  decide +kernel

theorem current_eq : ∀ i, shapesIIc (currentIndex i) = (current i).expand := by
  apply certified
  decide +kernel

theorem kinetic_eq : ∀ i, shapesIIc (kineticIndex i) = (kinetic i).expand := by
  apply certified
  decide +kernel
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
