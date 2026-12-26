/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Insert the signed spectral square at the actual regulated II(c) photon momentum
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

def plain (P : Params) : Link := fun k a => I * alpha P * tensor k a

def momentum (P : Params) (p' p : Vec) (S : Outer 2) (x : E S.s) :=
  mark P S.plain p' p x 0

def integrand (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer 2) (x : E S.s) (u : ℝ × ℝ) :=
  body P D p' p t S (plain P) x *
    sample (profileAt P) (scale P (momentum P p' p S x)) u

theorem square_eq (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (i : Fin 17)
    (x : E (shapesIIc i).s) :
    body P D p' p t (shapesIIc i) (vp P) x =
    body P D p' p t (shapesIIc i) (plain P) x *
      scalar P (momentum P p' p (shapesIIc i) x) ^ 2 := by
  obtain ⟨j,hj⟩ := common i
  have he (k : Fin 2) := feed_eq (S:=shapesIIc i) P p' p x k (hj k)
  unfold body momentum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_two,he,vp,plain]
  ring

theorem at_point (hp : Physical P) (hd : QED.OrderNine.lower P D) (p' p : Vec)
    (t : Ends) (i : Fin 17) (x : E (shapesIIc i).s) :
    Integrable (integrand P D p' p t (shapesIIc i) x) square ∧
    (∫ u, integrand P D p' p t (shapesIIc i) x u ∂square) =
      body P D p' p t (shapesIIc i) (vp P) x := by
  have hv : scale P (momentum P p' p (shapesIIc i) x) ∈ region := by
    obtain ⟨j,hj⟩ := common i
    rw [momentum,feed_eq P p' p x 0 (hj 0)]
    exact (routed hp hd (0,0) _).2
  obtain ⟨hi,he⟩ := spectral (suitable hp.toRegulated) hv
  refine ⟨hi.const_mul _,?_⟩
  simp only [integrand,integral_const_mul,he,square_eq,scalar]
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
