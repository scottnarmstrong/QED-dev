/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Substitute both inner loops in Set II(b) and Set II(c) near rest
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.PowerCounting.Detour QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {H : Host} {p' p : Vec}

def Reduced (j : Job) (f : ℕ → List Host) (P : Params) (D : Ct) (p' p : Vec) :=
  (∀ n, ∀ H ∈ f n, ∀ t, Integrable (placed P D H p' p t (oneLoop P D))) ∧
    Approaches (Campaign.raw (lookup roster) j P D p' p)
      (substituted (oneLoop P D) f P D p' p)

theorem insertions (hp : Regulated P) (hd : QED.OrderNine.lower P D) (hb : band P p' p) :
    Reduced .IIc hostsIIc P D p' p ∧ Reduced .IIb hostsIIb P D p' p := by
  obtain ⟨hc,_,hb'⟩ := nested_setII hp hd hb
  constructor
  · exact reduce routedIIc hc (fun n _ hh =>
      many (of_decide_eq_true (List.all_eq_true.mp (checkIIc n) _ hh)) hp D p' p)
  · exact reduce routedIIb hb' (fun n _ hh =>
      many (of_decide_eq_true (List.all_eq_true.mp (checkIIb n) _ hh)) hp D p' p)
end
end QED.ChainPilot.Marked.Coil.Tube
end
