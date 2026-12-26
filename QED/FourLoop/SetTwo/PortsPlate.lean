/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsChain
public import QED.FourLoop.SetTwo.PortsSockets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A double insertion carried on one photon, with arbitrarily many spectator photons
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

structure Plate (n r s : ℕ) where
  rule : Fin (n+1) → Rule r
  probe : Fin (n+1)
  row : Fin n → Linear (s+1)
  j : Fin (s+1)
  a : Fin r
  b : Fin r
  other : Fin s → Fin (s+1) × Fin r × Fin r
  ord : (Fin s ⊕ Fin 3) ≃ Fin (s+3)

namespace Plate
variable (C : Plate n r s)

def pathIn : Fin s ⊕ Fin 3 → Tip r 2 :=
  Sum.elim (fun i => .inl (C.other i).2.1) ![.inl C.a,.inr (0,1),.inr (1,1)]

def pathOut : Fin s ⊕ Fin 3 → Tip r 2 :=
  Sum.elim (fun i => .inl (C.other i).2.2) ![.inr (0,0),.inr (1,0),.inl C.b]

def pathLabel : Fin s ⊕ Fin 3 → Fin (s+1) :=
  Sum.elim (fun i => (C.other i).1) (fun _ => C.j)

def expand : Outer 2 where
  m := n
  b := r
  w := s+3
  s := s+1
  rule := C.rule
  probe := C.probe
  start := C.pathIn ∘ C.ord.symm
  stop := C.pathOut ∘ C.ord.symm
  electron := C.row
  light := fun i => -basis (.inl (C.pathLabel (C.ord.symm i)))
  feed := fun _ => basis (.inl C.j)

def spectators (P : Params) (ε : ℝ) (w : CLoops (s+1)) (l : Fin r → Id) :=
  ∏ i, light P ε (w (C.other i).1) (l (C.other i).2.1) (l (C.other i).2.2)

theorem photon_row (p' p : Vec) (w : CLoops (s+1)) (i : Fin (s+1)) :
    applyRow p' p w (-basis (.inl i)) = -w i := by
  rw [map_neg]
  simp only [applyRow,basis,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Sum.inl.injEq,
    reduceCtorEq,ite_false,ite_smul,one_smul,zero_smul,add_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem joined (P : Params) (p' p : Vec) (x : E (s+1)) (l : Fin r → Id)
    (d : Fin 2 → Duo) :
    let w := mainLine P (s+1) x
    let X := light P 0 (w C.j)
    linkVal P p' p C.expand x (l,d) = C.spectators P 0 w l *
      (X (l C.a) (d 0).1 * X (d 0).2 (d 1).1 * X (d 1).2 (l C.b)) := by
  intro w X
  unfold linkVal expand
  rw [← C.ord.prod_comp,Fintype.prod_sum_type,Fin.prod_univ_three]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,photon_row,connect]
  rfl
end Plate
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
