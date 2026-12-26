/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraAux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extract the common open factor by using two local test insertions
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
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest
open QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}

theorem test_link (P : Params) (D : Ct) (k : CVec) (a : Duo) :
    localCT P (aux D) 0 k a = plain P k a := by
  change -(I/2) * (((P.e^2 * (-2/(4*Real.pi^2)):ℝ):ℂ) * tensor k a) = _
  rw [plain,alpha]
  push_cast
  ring

theorem test_core (P : Params) (D : Ct) (H : Host) (p' p : Vec) (t : Ends) (x : E H.s)
    (d : Keys H) : core P (aux D) H p' p t x d = core P D H p' p t x d := by
  have he {b : ℕ} (l : Option (Fin b) → Id) (k : CVec) (i j : Id) (u : Rule b) :
      event P (aux D) (.inl 0) l k i j u = event P D (.inl 0) l k i j u := by
    cases u <;> rfl
  simp only [core,he]

theorem test_eq (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer 2) :
    draw P (aux D) p' p t (oneLoop P (aux D)) S (both (1,1)) =
    body P D p' p t S (plain P) := by
  funext x
  simp only [draw,body,test_core]
  refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  fin_cases i <;> exact test_link P D _ _

theorem plain_int (hp : Regulated P) (hd : QED.OrderNine.lower P D) (hb : band P p' p)
    (t : Ends) (i : Fin 17) :
    Integrable (body P D p' p t (shapesIIc i) (plain P)) := by
  rw [← test_eq]
  exact checkedIIc.integrable (extra_integrable hp hd hb) t i (1,1)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
