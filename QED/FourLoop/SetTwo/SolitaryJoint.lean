/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A joint integrability certificate for the single marked photon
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
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}

def argument (P : Params) (p' p : Vec) (S : Outer 1) (x : E S.s) :=
  Photon.scale P (mark P S.plain p' p x 0)

theorem cont (P : Params) (p' p : Vec) (i : Fin 5) :
    Continuous (argument P p' p (shapes i)) := by
  obtain ⟨j,hj⟩ := fed i 0
  unfold argument
  simp only [fun x => feed_eq (S:=shapes i) P p' p x 0 hj,Photon.scale]
  exact (differentiable_dotC.continuous.comp ((Tube.turn_cont _).comp (continuous_apply j))).div_const _

theorem location (hp : Physical P) (hd : OrderNine.lower P D) (p' p : Vec)
    (i : Fin 5) (x : E (shapes i).s) : argument P p' p (shapes i) x ∈ region := by
  obtain ⟨j,hj⟩ := fed i 0
  rw [argument,feed_eq (S:=shapes i) P p' p x 0 hj]
  exact (Photon.routed hp hd (0,0) _).2

def integrand (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (S : Outer 1) (x : E S.s) (u : ℝ) :=
  body P D p' p t S (plain P) x * Photon.Distinct.part P (argument P p' p S x) u

theorem point (hp : Physical P) (hd : OrderNine.lower P D) (G : Ct) (p' p : Vec)
    (t : Ends) (i : Fin 5) (x : E (shapes i).s) :
    (∫ u, integrand P G p' p t (shapes i) x u ∂μ) =
      body P G p' p t (shapes i) (vp P) x := by
  have hu := Photon.Distinct.integrate hp.toRegulated (location hp hd p' p i x)
  unfold integrand
  rw [integral_const_mul,hu.2]
  unfold body
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fintype.prod_unique,show (default : Fin 1) = 0 from rfl,argument,vp,plain,Photon.scalar]
  ring

theorem joint (hp : Physical P) (hd : OrderNine.lower P D) {G : Ct}
    (hg : Uniform (flavors P) G 2) (hb : band P p' p) (t : Ends) (i : Fin 5) :
    Integrable (Function.uncurry (integrand P G p' p t (shapes i))) (volume.prod μ) := by
  have hv := hp.toRegulated
  have hi := plain_int hv hg hb t i
  have ha : Measurable (fun v : E (shapes i).s × ℝ => Photon.Distinct.part P (argument P p' p (shapes i) v.1) v.2) := by
    have hq := (cont P p' p i).measurable
    have hw := simple_meas (Photon.suitable hv)
    unfold Photon.Distinct.part frac
    fun_prop
  refine (hi.norm.mul_prod ((weight_int hv).abs.const_mul 5)).mono'
    (hi.aestronglyMeasurable.comp_fst.mul ha.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae inside] with v h
  rw [Function.uncurry_apply_pair,integrand,norm_mul]
  exact mul_le_mul_of_nonneg_left (Photon.Distinct.bound _ (location hp hd p' p i v.1) h) (norm_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
