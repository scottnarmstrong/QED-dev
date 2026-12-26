/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact one-mass superposition at the actual vertex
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

theorem at_one_mass (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer 2) {v : ℝ × ℝ} (hv : v.1 ∈ J) :
    outsideAt P D p' p t S v = (adjusted P v:ℂ) * lineValue P D p' p t S (mass v.1) := by
  have he (x : E S.s) : integrand P D p' p t S x v =
      (adjusted P v:ℂ) * density P D p' p t S (mass v.1) x := by
    rw [integrand,density,ratio,at_mass _ _ v hv,mul_left_comm]
  unfold outsideAt lineValue
  simp only [he,integral_const_mul]
  exact mul_left_comm _ _ _

def weighted (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (v : ℝ × ℝ) :=
  (adjusted P v:ℂ) * sampled P D p' p (mass v.1) t.2.2 t.1 t.2.1

theorem weighted_eq (P : Params) (D : Ct) (p' p : Vec) (t : Ends) :
    total P D p' p t =ᵐ[square] weighted P D p' p t := by
  filter_upwards [QFT.Corner.both] with v hv
  simp only [total,weighted,sampled,Matrix.of_apply,fun S => at_one_mass P D p' p t S hv.1]
  rw [← Finset.mul_sum,mul_left_comm]

theorem resolved (hp : Physical P) (hd : QED.OrderNine.lower P D) (hb : band P p' p) :
    (∀ t, Integrable (weighted P D p' p t) square) ∧
    Approaches (Campaign.raw (lookup roster) .IIc P D p' p)
      (fun μ => Matrix.of fun i j => ∫ v, weighted P D p' p (i,j,μ) v ∂square) := by
  obtain ⟨hi,h⟩ := exchange hp hd hb
  refine ⟨fun t => (hi t).congr (weighted_eq ..),fun μ i j => ?_⟩
  change Tendsto _ _ (𝓝 (∫ v, weighted P D p' p (i,j,μ) v ∂square))
  rw [← integral_congr_ae (weighted_eq P D p' p (i,j,μ))]
  exact h μ i j
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
