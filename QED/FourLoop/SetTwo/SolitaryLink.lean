/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryReduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The lowered host uses the physical photon counterterm and arbitrary electron coefficients
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)

theorem fed : ∀ i, Photon.Fed (shapes i) := by decide +kernel

theorem plain_int (hp : Regulated P) (hd : Uniform (flavors P) D 2) (hb : band P p' p)
    (t : Ends) (i : Fin 5) :
    Integrable (body P D p' p t (shapes i) (plain P)) := by
  have hr : Uniform (flavors P) (Photon.aux D) 2 := hd
  have he (S : Outer 1) :
      draw P (Photon.aux D) p' p t (oneLoop P (Photon.aux D)) S (single 1) =
      body P D p' p t S (plain P) := by
    funext x
    simp only [draw,body,Photon.test_core]
    refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    fin_cases j
    exact Photon.test_link P D _ _
  rw [← he]
  exact panels.integrable (fun n H h t => (leaf hp hr hb n H h t).1) t i 1

structure Compatible (P : Params) (D : Ct) : Prop where
  shared : Uniform (flavors P) D 2
  photon : ∃ G, OrderNine.lower P G ∧ D.d₃ = G.d₃

theorem compatible (hd : OrderNine.lower P D) : Compatible P D :=
  ⟨uniform hd _,D,hd,rfl⟩

theorem physical (hp : Physical P) (hd : Compatible P D) (hb : band P p' p) :
    Approaches (Spectator.borrowed P D p' p)
      (assembledBody shapes P (Spectator.offset P D) p' p (vp P)) := by
  obtain ⟨G,hg,hd₃⟩ := hd.photon
  let E := Spectator.offset P D
  have he (t : Ends) (i : Fin 5) :
      body P E p' p t (shapes i) (low (oneLoop P E)) =
      body P E p' p t (shapes i) (vp P) := by
    funext x
    refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    obtain ⟨u,hu⟩ := fed i j
    rw [feed_eq P p' p x j hu]
    apply Eq.trans _ (Photon.routed hp hg _ _).1
    rw [low,low,Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [Mixed.first,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,oneLoop,localCT,E,Spectator.offset,hd₃]
  have hx : assembledBody shapes P E p' p (low (oneLoop P E)) =
      assembledBody shapes P E p' p (vp P) := by
    funext μ
    ext i j
    simp only [assembledBody,Matrix.of_apply,he]
  rw [← hx]
  exact (formula hp.toRegulated hd.shared hb).2
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
