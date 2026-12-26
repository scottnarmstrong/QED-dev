/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctJoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two spectral integrations can precede the two host integrations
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

def outside (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (i : Fin 6) (v : ℝ × ℝ) :=
  zeta^(pair i).s * ∫ x, integrand P D p' p t i x v

def total (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (v : ℝ × ℝ) :=
  (1/I) * ∑ i, outside P D p' p t i v

def assembled (P : Params) (D : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => ∫ v, total P D p' p (i,j,μ) v ∂square

theorem shift (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) (t : Ends) (i : Fin 6) :
    Integrable (outside P D p' p t i) square ∧
    (∫ v, outside P D p' p t i v ∂square) =
      zeta^(pair i).s * ∫ x, body P D p' p t (pair i) (vp P) x := by
  have hi := joint hp hd hb t i
  refine ⟨hi.integral_prod_right.const_mul _,?_⟩
  unfold outside
  rw [integral_const_mul]
  refine congrArg (_ * ·) ((integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_))
  exact integral_congr_ae (.of_forall fun x => (point hp hd p' p t i x).2)

theorem exchange (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) :
    (∀ t, Integrable (total P D p' p t) square) ∧
    Approaches (Campaign.raw (lookup roster) .IIb P D p' p) (assembled P D p' p) := by
  have hh := shift hp hd hb
  refine ⟨fun t => (integrable_finsetSum _ fun i _ => (hh t i).1).const_mul _,?_⟩
  have he : assembled P D p' p = assembledBody shapesIIb P D p' p (vp P) := by
    funext μ
    ext i j
    simp only [assembled,assembledBody,total,Matrix.of_apply,integral_const_mul,
      integral_finsetSum _ (fun k _ => (hh (i,j,μ) k).1),fun k => (hh (i,j,μ) k).2]
  rw [he]
  exact (Photon.physical hp hd hb).2.2
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
