/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraJoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Move the spectral integration outside with the full signed II(c) integrand
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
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

open QED.OrderNine.Campaign.Ledger

def outsideAt (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer 2) (v : ℝ × ℝ) :=
  zeta^S.s * ∫ x, integrand P D p' p t S x v

def total (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (v : ℝ × ℝ) :=
  (1/I) * ∑ i, outsideAt P D p' p t (shapesIIc i) v

def assembled (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => ∫ v, total P D p' p (i,j,μ) v ∂square

theorem shift (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) (t : Ends) (i : Fin 17) :
    Integrable (outsideAt P D p' p t (shapesIIc i)) square ∧
    (∫ v, outsideAt P D p' p t (shapesIIc i) v ∂square) =
      zeta^(shapesIIc i).s * ∫ x, host P D p' p t (shapesIIc i) x := by
  have hi := joint hp hd hb t i
  refine ⟨hi.integral_prod_right.const_mul _,?_⟩
  unfold outsideAt
  rw [integral_const_mul]
  exact congrArg (_ * ·) ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi))

theorem exchange (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) :
    (∀ t, Integrable (total P D p' p t) square) ∧
    Approaches (Campaign.raw (lookup roster) .IIc P D p' p) (assembled P D p' p) := by
  have hh := shift hp hd hb
  refine ⟨fun t => (integrable_finsetSum _ fun i _ => (hh t i).1).const_mul _,?_⟩
  have he : assembled P D p' p = vertex P D p' p := by
    funext μ
    ext i j
    simp only [assembled,vertex,total,Matrix.of_apply,integral_const_mul,
      integral_finsetSum _ (fun k _ => (hh (i,j,μ) k).1),fun k => (hh (i,j,μ) k).2]
  rw [he]
  exact (formula hp hd hb).2.2
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
