/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraExact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence with arbitrary local photon constants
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

/-- The substitution below is used solely as an integrability test. The
physical photon coefficient is left in place in the amplitude. -/
def aux (D : Ct) : Ct := {D with d₃ := fun _ => -2/(4*Real.pi^2)}

theorem extra_works (hp : Regulated P) (hd : QED.OrderNine.lower P D) (hb : band P p' p)
    {e : Entry N} (h : Routed e H) (hh : Tidy H) : Works P (aux D) p' p H := by
  intro t
  have hs := hh.fits hp hb
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) :=
    hv.integrand hw {P with ε} (aux D) p' p t x
  have hu : Shared (flavors P) (aux D) e.row.grad e.row.rep :=
    ninth hd e.irreducible (by decide) e.degree.le _
  have hL := custom hp (.of_one e.irreducible (by decide))
    hu hv.loops (tags t) hi.unit (hv.mom p' p) (hv.conserved hc p' p)
    (r:=offset X p' p) (hv.map p' p) (hs.on_graph hv) he (full_test hs hp (aux D) t)
  refine ⟨hL.1,hL.2.congr' (Eventually.of_forall fun ε => ?_)⟩
  exact hv.value hw hc hi {P with ε} (aux D) p' p t

theorem extra_integrable (hp : Regulated P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) :
    ∀ n, ∀ H ∈ hostsIIc n, ∀ t, Integrable (placed P (aux D) H p' p t (oneLoop P (aux D))) := by
  intro n H hH t
  have ht : Tidy H := of_decide_eq_true (List.all_eq_true.mp (tidyIIc n) H hH)
  have hf : Tube.First H := of_decide_eq_true (List.all_eq_true.mp (Tube.checkIIc n) H hH)
  obtain ⟨e,he⟩ := packed (routedIIc n) hH
  have hw := extra_works hp hd hb he ht
  obtain ⟨X,hx,_⟩ := he
  exact (Coil.replace (Tube.many hf hp (aux D) p' p) hx.count (decompose hx.split ht hw t)).1
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
