/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsPlate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Factor the doubly dressed Wick density through the singly dressed host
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

namespace Plate
variable (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)

def spin (ε : ℝ) (w : CLoops (s+1)) (l : Fin r → Id) :=
  let k := applyRow p' p w ∘ C.row
  lineProd n (fun i => node P D l t ((Fin.cons (cv p) k : Fin (n+1) → CVec) i) (C.rule i))
    (fun i => Matrix.of fun a b => (1/I) * epC P.m ε (k i) a b) t.1 t.2.1

def first (ε : ℝ) (w : CLoops (s+1)) :=
  QED.ChainPilot.Mixed.norm (s+1) * ∑ l,
    C.spin P D p' p t ε w l * (C.spectators P ε w l * singly P ε (w C.j) (l C.a) (l C.b))

theorem join (x : E (s+1)) (l : Fin r → Id) :
    let w := mainLine P (s+1) x
    (∑ d, linkVal P p' p C.expand x (l,d) *
      ∏ i, Photon.plain P (mark P C.expand.plain p' p x i) (d i)) =
      C.spectators P 0 w l * doubly P (w C.j) (l C.a) (l C.b) := by
  intro w
  have he (i : Fin 2) : mark P C.expand.plain p' p x i = w C.j :=
    Photon.feed_eq (S:=C.expand) (j:=C.j) P p' p x i rfl
  rw [← twice_eq,twice,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [joined,Fin.prod_univ_two,he,he,mul_assoc]

theorem compress (x : E (s+1)) :
    let w := mainLine P (s+1) x
    let k := w C.j
    body P D p' p t C.expand (Photon.plain P) x =
      C.first P D p' p t 0 w * (Photon.alpha P * dotC k k * diff P 0 k) := by
  intro w k
  rw [separate_body P D p' p t C.expand (Photon.plain P) x,first,mul_assoc,Finset.sum_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [C.join P p' p x l,doubly]
  simp only [mul_assoc]
  rfl
end Plate
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
