/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctDiagram
public import QED.FourLoop.SetTwo.DistinctWire
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control on the complex contour with two insertions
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
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

open Drive

variable {C : Plate n r 1} (D : Ct) (t : Ends) {A : Factor 2}

theorem group (h : Sound C) (hp : Regulated P) (ha : Factor.Valid P A) :
    Controlled P (fun p' p ε w => first C P D p' p t ε w * A.eval p' p ε w) := by
  have he (l x) := Factor.product (valid D t l x A h hp ha)
    (pay D t l x A h) (Drive.start C P D t l x)
  have hh := (Controlled.sum (F:=fun l p' p ε w =>
    ∑ x, Drive.start C P D t l x * ∏ i, (whole C P D t l x A i).eval p' p ε w)
    (fun l => Controlled.sum (F:=fun x p' p ε w =>
      Drive.start C P D t l x * ∏ i, (whole C P D t l x A i).eval p' p ε w) (he l))).scalar
        (QED.ChainPilot.Mixed.norm 2)
  refine hh.congr hp fun p' p ε w hw => ?_
  simp only [first,Drive.spin C P D t _ h.first,whole,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,marked_apply _ _ _ hw,
    mul_assoc,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show (default : Fin 1) = 0 from rfl]
  ring

theorem control (h : Sound C) (hp : Regulated P) :
    Controlled P (fun p' p ε w => first C P D p' p t ε w) := by
  have ha : Factor.Valid P (unitFactor P C.j) :=
    ⟨one_pos,by simp [unitFactor],fun _ => photon_at hp _ _ _ (photon_bounds hp).1,le_rfl,
      Growth.const 1⟩
  refine (group D t h hp ha).congr hp fun p' p ε w _ => ?_
  simp [Factor.eval,unitFactor,dProdC]
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
