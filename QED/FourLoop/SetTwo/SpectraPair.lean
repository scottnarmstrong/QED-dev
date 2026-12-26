/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraRoutes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The actual two signed selections are given by complete renormalized spectral vertices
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

theorem subst {ι : Type} [Fintype ι] {j : Job} {T : ι → Outer r}
    (hp : Physical P) (hd : QED.OrderNine.lower P D) (h : ∀ i, Fed (T i))
    (h₀ : Result j T P D p' p (low (oneLoop P D))) : Result j T P D p' p (vp P) := by
  have he : assembledBody T P D p' p (low (oneLoop P D)) = assembledBody T P D p' p (vp P) := by
    funext μ
    ext a b
    simp only [assembledBody,Matrix.of_apply]
    refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [replace hp hd p' p _ (h i)]
  refine ⟨fun t i => ?_,he ▸ h₀.2⟩
  rw [← replace hp hd p' p t (h i)]
  exact h₀.1 t i

theorem physical (hp : Physical P) (hd : QED.OrderNine.lower P D) (hb : band P p' p) :
    Result .IIc shapesIIc P D p' p (vp P) ∧ Result .IIb shapesIIb P D p' p (vp P) := by
  obtain ⟨hc,hs⟩ := pair hp.toRegulated hd hb
  exact ⟨subst hp hd fed_c hc, subst hp hd fed_b hs⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
