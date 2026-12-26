/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraFold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact spectral formula for all 153 signed II(c) contributions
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

def host (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer 2) (x : E S.s) :=
  ∫ u, integrand P D p' p t S x u ∂square

def vertex (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => (1/I) *
    ∑ k, zeta^(shapesIIc k).s * ∫ x, host P D p' p (i,j,μ) (shapesIIc k) x

/-- At fixed positive masses the spectral integration is inside the outer loop
integration. This statement keeps their order explicit. -/
theorem formula (hp : Physical P) (hd : QED.OrderNine.lower P D) (hb : band P p' p) :
    (∀ t i x, Integrable (integrand P D p' p t (shapesIIc i) x) square) ∧
    (∀ t i, Integrable (host P D p' p t (shapesIIc i))) ∧
    Approaches (Campaign.raw (lookup roster) .IIc P D p' p) (vertex P D p' p) := by
  have h := (physical hp hd hb).1
  have he (t i) : host P D p' p t (shapesIIc i) =
      body P D p' p t (shapesIIc i) (vp P) :=
    funext fun x => (at_point hp hd p' p t i x).2
  refine ⟨fun t i x => (at_point hp hd p' p t i x).1, fun t i => by rw [he]; exact h.1 t i,?_⟩
  have hv : vertex P D p' p = assembledBody shapesIIc P D p' p (vp P) := by
    funext μ
    ext i j
    simp only [vertex,assembledBody,Matrix.of_apply,he]
  rw [hv]
  exact h.2
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
