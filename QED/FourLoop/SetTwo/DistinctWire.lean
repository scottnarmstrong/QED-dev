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
# A transverse insertion on each of two independent photons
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

variable (C : Plate n a 1) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)

theorem joined (x : E 2) (l : Fin a → Id) (d : Fin 2 → Duo) :
    let w := mainLine P 2 x
    let X := light P 0 (w C.j)
    let Y := light P 0 (w (C.other 0).1)
    linkVal P p' p (expand C) x (l,d) =
      X (l C.a) (d 0).1 * X (d 0).2 (l C.b) *
      Y (l (C.other 0).2.1) (d 1).1 * Y (d 1).2 (l (C.other 0).2.2) := by
  intro w X Y
  unfold linkVal expand
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,
    Plate.photon_row,connect]
  rfl

theorem join (x : E 2) (l : Fin a → Id) :
    let w := mainLine P 2 x
    (∑ d, linkVal P p' p (expand C) x (l,d) *
      ∏ i, Photon.plain P (mark P (expand C).plain p' p x i) (d i)) =
    singly P 0 (w C.j) (l C.a) (l C.b) *
      singly P 0 (w (C.other 0).1) (l (C.other 0).2.1) (l (C.other 0).2.2) := by
  intro w
  have h₀ : mark P (expand C).plain p' p x 0 = w C.j :=
    Photon.feed_eq (S:=expand C) (j:=C.j) P p' p x 0 rfl
  have h₁ : mark P (expand C).plain p' p x 1 = w (C.other 0).1 :=
    Photon.feed_eq (S:=expand C) (j:=(C.other 0).1) P p' p x 1 rfl
  rw [← once_eq,← once_eq,once,once,← Ports.pair.sum_comp,Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [joined,Fin.prod_univ_two,h₀,h₁]
  have p₀ : Ports.pair (d,e) 0 = d := rfl
  have p₁ : Ports.pair (d,e) 1 = e := rfl
  rw [p₀,p₁]
  dsimp only [w]
  ring
def first (ε : ℝ) (w : CLoops 2) :=
  QED.ChainPilot.Mixed.norm 2 * ∑ l,
    C.spin P D p' p t ε w l * (singly P ε (w C.j) (l C.a) (l C.b) *
      singly P ε (w (C.other 0).1) (l (C.other 0).2.1) (l (C.other 0).2.2))

theorem compress (x : E 2) :
    body P D p' p t (expand C) (Photon.plain P) x =
      first C P D p' p t 0 (mainLine P 2 x) := by
  rw [separate_body P D p' p t (expand C) (Photon.plain P) x,first]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (C.spin P D p' p t 0 (mainLine P 2 x) l * ·) (join C P p' p x l)

end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
