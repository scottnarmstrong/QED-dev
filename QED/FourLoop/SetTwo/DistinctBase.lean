/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraWeighted
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Each II(b) host carries two distinct loop momenta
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

abbrev pair (i : Fin 6) := shapesIIb i

theorem separate : ∀ i, (pair i).s = 2 ∧ (pair i).feed 0 ≠ (pair i).feed 1 := by
  decide +kernel

theorem extra_integrable (hp : Regulated P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) :
    ∀ n, ∀ H ∈ hostsIIb n, ∀ t, Integrable (placed P (aux D) H p' p t (oneLoop P (aux D))) := by
  intro n H hH t
  have ht : Tidy H := of_decide_eq_true (List.all_eq_true.mp (tidyIIb n) H hH)
  have hf : Tube.First H := of_decide_eq_true (List.all_eq_true.mp (Tube.checkIIb n) H hH)
  obtain ⟨e,he⟩ := packed (routedIIb n) hH
  have hw := extra_works hp hd hb he ht
  obtain ⟨X,hx,_⟩ := he
  exact (Coil.replace (Tube.many hf hp (aux D) p' p) hx.count (decompose hx.split ht hw t)).1

theorem base_int (hp : Regulated P) (hd : QED.OrderNine.lower P D) (hb : band P p' p)
    (t : Ends) (i : Fin 6) :
    Integrable (body P D p' p t (pair i) (plain P)) := by
  rw [← test_eq]
  exact checkedIIb.integrable (extra_integrable hp hd hb) t i (1,1)

def argument (P : Params) (p' p : Vec) (i : Fin 6) (a : Fin 2) (x : E (pair i).s) :=
  scale P (mark P (pair i).plain p' p x a)

theorem cont (P : Params) (p' p : Vec) (i : Fin 6) (a : Fin 2) :
    Continuous (argument P p' p i a) := by
  obtain ⟨j,hj⟩ := fed_b i a
  unfold argument
  simp only [fun x => feed_eq (S:=pair i) P p' p x a hj,scale]
  exact (differentiable_dotC.continuous.comp ((Tube.turn_cont _).comp (continuous_apply j))).div_const _

theorem location (hp : Physical P) (hd : QED.OrderNine.lower P D) (p' p : Vec)
    (i : Fin 6) (a : Fin 2) (x : E (pair i).s) : argument P p' p i a x ∈ region := by
  obtain ⟨j,hj⟩ := fed_b i a
  rw [argument,feed_eq (S:=pair i) P p' p x a hj]
  exact (routed hp hd (0,0) _).2
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
